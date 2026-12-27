import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s31355 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 3422904355) (lf 837755300114546716) (lf 3422904355) (lf 3422904355)) (node (lf 44535388872717) (lf 8559919828922833928200) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906463915) (lf 7231871356900223533078) (lf 15906463915) (lf 15906463915))) (node (node (lf 106507) (lf 12483387450) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 116561118134336) (lf 16040468655) (lf 16040468655)) (node (lf 15034097870) (lf 8191147077034557440008) (lf 15034097870) (lf 15034097870)) (node (lf 2040055) (lf 8560172040397571784730) (lf 2040055) (lf 2040055))) (node (node (lf 14161191059) (lf 112155286896651) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 1026915279751938092) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867210) (lf 7453178237092054122508) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195157) (lf 909834881834975268) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663781805736280084) (lf 12885426200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15235375299) (lf 1035940071326974024) (lf 15235375299) (lf 15235375299)) (node (lf 1892579) (lf 720657306655916052) (lf 1892579) (lf 1892579)) (node (lf 3178821) (lf 8191264192615101841456) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 7822338307344378200092) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323533) (lf 675614713312362504) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941733) (lf 909831588400414742) (lf 1941733) (lf 1941733))) (node (node (lf 112711552966797) (lf 1106032) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879694508) (lf 119860458373196) (lf 11879694508) (lf 11879694508)) (node (lf 1744981) (lf 1071961174046523400) (lf 1744981) (lf 1744981)) (node (lf 1153058410315186360) (lf 7453250305681208459296) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14295408787) (lf 1026932874555457612) (lf 14295408787) (lf 14295408787)) (node (lf 4094124077) (lf 864791191529979958) (lf 4094124077) (lf 4094124077)) (node (lf 15101305051) (lf 828753600296828940) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 104465954029606) (lf 3391773) (lf 3391773))) (node (node (lf 990879889489035404) (lf 1026926274868150296) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1026937276964839618) (lf 123152819290184) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 129757943210180) (lf 828753600833699860) (lf 129757943210180) (lf 129757943210180)) (node (lf 3457357) (lf 999907981276201030) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 94567328481304) (lf 2483134469) (lf 2483134469)) (node (lf 12550758563) (lf 105564659515436) (lf 12550758563) (lf 12550758563)) (node (lf 7449731147) (lf 8559982879317617229832) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913489) (lf 8560226081394077073430) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647215) (lf 1008900883591462956) (lf 647215) (lf 647215)) (node (lf 1507506) (lf 136354072559706) (lf 1507506) (lf 1507506)) (node (lf 1728711) (lf 8560226073697495678984) (lf 1728711) (lf 1728711)) (node (lf 3187075) (lf 1071961175657136160) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 1026940568519524363) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223011872) (lf 8265006138411358617658) (lf 175926223011872) (lf 175926223011872)) (node (lf 12913153249393756454942) (lf 891813890684928012) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 8191246172719034187814) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 10469572636) (lf 14966579351) (lf 14966579351)) (node (lf 15503777987) (lf 1117004865827897420) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526567) (lf 7305793440084505690132) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277151) (lf 936859785918808138) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 774704900767711243) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 123157516910646) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434569) (lf 1044909887320260616) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023603) (lf 7453250302382673575962) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 100063074762763) (lf 2214731785) (lf 2214731785)) (node (lf 135802505339063) (lf 7822257251347178405932) (lf 135802505339063) (lf 135802505339063)) (node (lf 16644833492) (lf 8191020978444014092300) (lf 16644833492) (lf 16644833492)) (node (lf 3260681) (lf 8560289137286418513952) (lf 3260681) (lf 3260681))) (node (node (lf 120409073885339) (lf 1117018061242564708) (lf 120409073885339) (lf 120409073885339)) (node (lf 1153027620231053472) (lf 918839882200711232) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025113761) (lf 8781559983183671934988) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522871) (lf 104465954111536) (lf 3522871) (lf 3522871))) (node (node (lf 87046201075363972785569808) (lf 8264916049926136627228) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 99739700883462732043010058) (lf 909820591069544490) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755017) (lf 7305604289999667413014) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309935) (lf 8560289158177139441734) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 8043645193033766928412) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114897932) (lf 6124985639985762959368) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130857723248842) (lf 7453250300183650320406) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1155211) (lf 13691314252) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 126456722931776) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 891813890416492552) (lf 5704933443) (lf 5704933443)) (node (lf 2023607) (lf 8560226083593100328986) (lf 2023607) (lf 2023607))) (node (node (lf 12013756563) (lf 123154362794056) (lf 12013756563) (lf 12013756563)) (node (lf 1414163272303001642) (lf 8043699245025388494892) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 999919527894007962) (lf 8781343810401557757964) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 936857579513495588) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397517) (lf 14630469656) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 1008922871206674504) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859747) (lf 828750302298767380) (lf 1859747) (lf 1859747)) (node (lf 3211591) (lf 111063426596938) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 1105931) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 918820093407363100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8117504253868195217548) (lf 7231799291609604079624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 7453367393773962166294) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828892453707914) (lf 16643981323) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466419) (lf 13691125836) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 8191237149027105013768) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105581) (lf 8560081971703559094304) (lf 2105581) (lf 2105581))) (node (node (lf 954848892909928580) (lf 981901276328181844) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094009373) (lf 1008906378532159542) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 7305676342096147333132) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 936849888703545382) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 123151745351704) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172895966150788) (lf 1117018059967332424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 8191102047635353419796) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 1071967774337515594) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 9060286488) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350187) (lf 119858310889516) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448523) (lf 828750301493461000) (lf 14027448523) (lf 14027448523)) (node (lf 13577312605488510992464) (lf 855771900465643546) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1695883) (lf 1026915282369413164) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 5682263784414951669772) (lf 1826967) (lf 1826967)) (node (lf 3260675) (lf 8560172043696106668064) (lf 3260675) (lf 3260675))) (node (node (lf 1261025489527668744) (lf 119854284357643) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115691389105) (lf 954865381221662778) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708908190) (lf 891817189219811340) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260715) (lf 8781650069469870669862) (lf 3260715) (lf 3260715))) (node (node (lf 35736342749213) (lf 123155772080156) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729259987013) (lf 909801899371872264) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 8560172037099036901396) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 1071984267414585448) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1630343) (lf 954848892238331932) (lf 1630343) (lf 1630343)) (node (lf 129753983303820) (lf 105565599039546) (lf 129753983303820) (lf 129753983303820)) (node (lf 62128917192781) (lf 7453232278088559411208) (lf 62128917192781) (lf 62128917192781)) (node (lf 135255098540210) (lf 7305703371390492999706) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436088337) (lf 981886979388424203) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841255) (lf 9150422824656682041388) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 7231799293808627335180) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195149) (lf 104465013489700) (lf 3195149) (lf 3195149))) (node (node (lf 8043492070650799079562) (lf 136348502524016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 1035933474257174592) (lf 5033730115) (lf 5033730115)) (node (lf 17248821457) (lf 7305586274501646270484) (lf 17248821457) (lf 17248821457)) (node (lf 3473723) (lf 891817191635730480) (lf 3473723) (lf 3473723))) (node (node (lf 123708011454621) (lf 819740898920677404) (lf 123708011454621) (lf 123708011454621)) (node (lf 120410416455883) (lf 111063023394890) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 855771900197208086) (lf 66528037642313) (lf 66528037642313)) (node (lf 3482023) (lf 8560289163674697580624) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (node (lf 10773348923200854310916) (lf 918820090991411228) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121509793849541) (lf 7231790284410349322248) (lf 121509793849541) (lf 121509793849541)) (node (lf 130857051963562) (lf 7674638250666331865110) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1155085) (lf 14228217940) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 14227767368) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698586323) (lf 1044936277747367944) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161204) (lf 936836688792289312) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46731190509587) (lf 954875280248963148) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015911276699) (lf 8486484153190006341676) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869901) (lf 855771899526119436) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 999913472794427428) (lf 3326231) (lf 3326231))) (node (node (lf 88521223348365) (lf 917528) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 1117009263874179144) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304034852) (lf 7674566191972782178324) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342663) (lf 130854635896942) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 123154362793995) (lf 1597603) (lf 1597603)) (node (lf 10994466657705893576714) (lf 954848890426392604) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898083468) (lf 8191029983444245594120) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856897103) (lf 7453376400973216923670) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 385041) (lf 837764092583575563) (lf 385041) (lf 385041)) (node (lf 1466531) (lf 125358553464916) (lf 1466531) (lf 1466531)) (node (lf 14295916693) (lf 8191246156226359771144) (lf 14295916693) (lf 14295916693)) (node (lf 210014640652382) (lf 891813892027105312) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 84022336846697872777953286) (lf 1026937272601968724) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864796144299327662) (lf 1116992771199664182) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832803997) (lf 855780695619272716) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 891817190964641830) (lf 3195173) (lf 3195173))) (node (node (lf 10805829787) (lf 112157702848536) (lf 10805829787) (lf 10805829787)) (node (lf 56629748359235) (lf 8043735291414593568844) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798918) (lf 7674638249566820237332) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473749) (lf 891820491110137924) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 123154362794008) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 11543642156) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 7453205256490795139080) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 792718200034066458) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 100064886849590) (lf 1433759) (lf 1433759)) (node (lf 1396180759362289702) (lf 15435956326) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14967005383) (lf 6272559594774731063308) (lf 14967005383) (lf 14967005383)) (node (lf 3449251) (lf 8560181050895361425440) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 1026943869403299936) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197744817) (lf 1035930175722291258) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457348688) (lf 7305793435686459179020) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506477) (lf 8560081977201117233194) (lf 3506477) (lf 3506477))) (node (node (lf 35736342732817) (lf 136349911810076) (lf 35736342732817) (lf 35736342732817)) (node (lf 57729259986953) (lf 909808496441638932) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076843046387410583718) (lf 8560181044298291658772) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391845) (lf 7674755369545411149892) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9739988966106397196292) (lf 1035913685262712860) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 828755799051681800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023543) (lf 891813891624452122) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 918839886160166976) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 8043645201829859950636) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287955625000986) (lf 5903651734897633214476) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326221) (lf 882802288551657508) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 85766739034136) (lf 1286173) (lf 1286173)) (node (lf 97322144410151951708749891) (lf 8043735284817523802176) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9445746397716005126304) (lf 8559964871516177481748) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375425) (lf 7453367408067613327408) (lf 3375425) (lf 3375425))) (node (node (lf 123158188531870) (lf 819740901605031964) (lf 123158188531870) (lf 123158188531870)) (node (lf 14698537163) (lf 5534653800828964536328) (lf 14698537163) (lf 14698537163)) (node (lf 15638249700) (lf 7674566193072293806102) (lf 15638249700) (lf 15638249700)) (lf 3506547)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 1026906483658915868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301381) (lf 8191020976244990836744) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194605) (lf 909828289865531414) (lf 7584194605) (lf 7584194605))) (node (node (lf 81000834017446539126980612) (lf 15033524320) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 15435874376) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728707) (lf 909831587460890632) (lf 1728707) (lf 1728707)) (node (lf 17249018089) (lf 7305658338692754096160) (lf 17249018089) (lf 17249018089))) (node (node (lf 83418980732527781374738436) (lf 1008918475777507404) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104466155454618) (lf 837769591081353270) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510321693) (lf 8781370831999322030092) (lf 6510321693) (lf 6510321693)) (node (lf 3195163) (lf 7453250308979743342630) (lf 3195163) (lf 3195163))) (node (node (lf 720662262378037388) (lf 100060390408216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377247941) (lf 119854284357704) (lf 125908377247941) (lf 125908377247941)) (node (lf 1062977070778040516) (lf 891794094777729044) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244363) (lf 999906881764573252) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 1105944) (lf 1409359877) (lf 1409359877)) (node (lf 11611234467) (lf 9150593952646429409308) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 7231817306008113594376) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 7674755344256643710998) (lf 16040911055) (lf 16040911055))) (node (node (lf 385035) (lf 918828891312324652) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 123159932829786) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 8191264170624869285896) (lf 14295802005) (lf 14295802005)) (node (lf 17249018049) (lf 891817190561988640) (lf 17249018049) (lf 17249018049))) (node (node (lf 12282159251) (lf 1117009264881107028) (lf 12282159251) (lf 12282159251)) (node (lf 860289795624386718) (lf 864793387868880954) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338139) (lf 7674638245168773726220) (lf 6510338139) (lf 6510338139)) (node (lf 3211559) (lf 8191237165519779430438) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 94568469331996) (lf 10671579287) (lf 10671579287)) (node (lf 12027736542807803314182) (lf 981896876469731404) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777095) (lf 936849887495585812) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391835) (lf 1044942878441013316) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 7516389387) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 12214403126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714439) (lf 8781370829800298774536) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 7453232287984164061210) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 981884783653765174) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 819749695013699628) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843413) (lf 7231790286609372577804) (lf 1843413) (lf 1843413)) (node (lf 3383707) (lf 8781559994178788212768) (lf 3383707) (lf 3383707))) (node (node (lf 102815008792731) (lf 123152819290123) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197695649) (lf 954865383100809274) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321437) (lf 7674737324360576057356) (lf 15101321437) (lf 15101321437)) (node (lf 3309873) (lf 7305793452179133595690) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293657) (lf 774704902646890524) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874249) (lf 909811794976522266) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 8191291198819703324692) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408231) (lf 8560289157077627813956) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9195012228) (lf 11543085067) (lf 9195012228) (lf 9195012228)) (node (lf 7449468967) (lf 12483166266) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 7231916385199915925512) (lf 123709085573325) (lf 123709085573325)) (node (lf 974951) (lf 909831588668850202) (lf 974951) (lf 974951))) (node (node (lf 5570224147) (lf 1008911876090232843) (lf 5570224147) (lf 5570224147)) (node (lf 12953526455) (lf 918828887084433452) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 6493947545257412608012) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 108863999754276) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 1116978477548142616) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 954875276826345544) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 7305604288900155785236) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 7453376415266868084784) (lf 3506497) (lf 3506497))) (node (node (lf 2885984291) (lf 7822257242551085383708) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 855760904141242376) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960227) (lf 909809593067274262) (lf 16040960227) (lf 16040960227)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 864776895194464284) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947140) (lf 5534689829625983565832) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040878251) (lf 7305658333195195957270) (lf 16040878251) (lf 16040878251))) (node (node (lf 221195) (lf 12885426187) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 119859653066816) (lf 11745452199) (lf 11745452199)) (node (lf 15034097868) (lf 8560081958509419560968) (lf 15034097868) (lf 15034097868)) (node (lf 16712130743) (lf 7453376403172240179226) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 112159514787912) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1035922479140896812) (lf 1531963) (lf 1531963)) (node (lf 999920078253867162) (lf 7674539165976971395084) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227925) (lf 936856480001851428) (lf 3227925) (lf 3227925))) (node (node (lf 85837127663781805736280076) (lf 589848) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8338874188302428700867) (lf 112157702848584) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 6125039689778361270292) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 8781560002974881234992) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 8043699236229295472668) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 6124994647185017716744) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941709) (lf 936853186164686870) (lf 1941709) (lf 1941709))) (node (node (lf 774704907278172292) (lf 917515) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105564995961004) (lf 123158993305676) (lf 105564995961004) (lf 105564995961004)) (node (lf 46734814781461) (lf 7305793433487435923464) (lf 46734814781461) (lf 46734814781461)) (node (lf 892989) (lf 7231916398394055458848) (lf 892989) (lf 892989))) (node (node (lf 10537312389) (lf 112159246647372) (lf 10537312389) (lf 10537312389)) (node (lf 4094124061) (lf 918834384642572342) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 7305658327697637818380) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 882806693175001126) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 1116998268757737496) (lf 1302559) (lf 1302559)) (node (lf 954875284410613892) (lf 1117015860944044104) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 7305658332095684329492) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 1044943977549987910) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630618117) (lf 100064618266648) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 11543314476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 720650709586149384) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913457) (lf 8560289131788860375062) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81605370723245044590002182) (lf 1008900880973791243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349489300) (lf 125359358771296) (lf 12349489300) (lf 12349489300)) (node (lf 1728663) (lf 8781587002582412951560) (lf 1728663) (lf 1728663)) (node (lf 3195139) (lf 7305793446681575456800) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768329) (lf 1026940571136852058) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187618913386528) (lf 8412580091001303466042) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101321435) (lf 909828289194442764) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 8560181054193896308774) (lf 3162411) (lf 3162411))) (node (node (lf 14966841503) (lf 112160655638556) (lf 14966841503) (lf 14966841503)) (node (lf 15503843527) (lf 981901274516242516) (lf 15503843527) (lf 15503843527)) (node (lf 127008828350631) (lf 7453367392674450538516) (lf 127008828350631) (lf 127008828350631)) (node (lf 3318163) (lf 999910180702109770) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 774704907143184412) (lf 1122439) (lf 1122439)) (node (lf 96768634470540) (lf 125356540198966) (lf 96768634470540) (lf 96768634470540)) (node (lf 62128917192783) (lf 828753600028393480) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 7674611231267590848538) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 864793387331960843) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 8043618180232095678508) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 8559955859918876213260) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 8781695102167609573408) (lf 3293449) (lf 3293449))) (node (node (lf 120409073901723) (lf 126453166243942) (lf 120409073901723) (lf 120409073901723)) (node (lf 1153027619828400288) (lf 954868679756546112) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101305041) (lf 8560226075896518934540) (lf 15101305041) (lf 15101305041)) (node (lf 3359035) (lf 891813893100847152) (lf 3359035) (lf 3359035))) (node (node (lf 106113677910173) (lf 8412490002516081475612) (lf 106113677910173) (lf 106113677910173)) (node (lf 12175202411205714526218) (lf 104465416757296) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66528037642341) (lf 7453178242589612261398) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342703) (lf 8781650087062056714310) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286731) (lf 3391869) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 8265006121918684200988) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 6493920521460625080328) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857723248810) (lf 7231916392896497319958) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1269899) (lf 13691347020) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 12885819456) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 909828288926007304) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 8781587012478017601562) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 125353386082376) (lf 14161240211) (lf 14161240211)) (node (lf 1414163272303001626) (lf 8412634126500250615852) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1810525) (lf 6272613637970259607564) (lf 1810525) (lf 1810525)) (node (lf 3227927) (lf 999907975236206628) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682651) (lf 15033171992) (lf 121506840682651) (lf 121506840682651)) (node (lf 55530505183301) (lf 1026937269984591944) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 855771900062990356) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 114361961480272) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 100064886702087) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 8043735265026314502172) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 7305586267904576503816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 7674728322658879438870) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 16644137080) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 136353133035596) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726246480931749908) (lf 8560172030501967134728) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105565) (lf 8781442900588476366880) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 1008922874092453972) (lf 1237015) (lf 1237015)) (node (lf 105015911309487) (lf 1026920777310076982) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305037) (lf 7453250294686092181516) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 999900283486847014) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 125351037042712) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964839556) (lf 126451354222664) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 56631493189671) (lf 7453250299084138692628) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375445) (lf 999913478834339920) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 112159246352408) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 855771899257683976) (lf 14027448519) (lf 14027448519)) (node (lf 13577312605488510992432) (lf 7305631313796454940698) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1302663) (lf 94565516541963) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 126459138850916) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023623) (lf 5903624713299868942348) (lf 2023623) (lf 2023623)) (node (lf 3318163) (lf 7453376406470775062560) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 119856096477274) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 981886979388538938) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 909831587729326092) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 855780697632538666) (lf 3309867) (lf 3309867))) (node (node (lf 35736342749209) (lf 125354795368476) (lf 35736342749209) (lf 35736342749209)) (node (lf 40136939708425) (lf 936823497136144392) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805189808295) (lf 7453376399873705295892) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 7674737355146901635140) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 981870490002604060) (lf 1122313) (lf 1122313)) (node (lf 129754184654988) (lf 12482838586) (lf 129754184654988) (lf 129754184654988)) (node (lf 62128917192777) (lf 7674593206973476683784) (lf 62128917192777) (lf 62128917192777)) (node (lf 991349) (lf 7453277323980437848090) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 1026922976333217803) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841239) (lf 864785691287486508) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 7305586270103599759372) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 909820588183601188) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539944263818) (lf 136348770959472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033746499) (lf 105560633049152) (lf 5033746499) (lf 5033746499)) (node (lf 15101206689) (lf 7453160227091591118868) (lf 15101206689) (lf 15101206689)) (node (lf 3506491) (lf 909831590145245232) (lf 3506491) (lf 3506491))) (node (node (lf 105563922088092) (lf 8043600157037493141532) (lf 105563922088092) (lf 105563922088092)) (node (lf 13893214411) (lf 111063426048074) (lf 13893214411) (lf 13893214411)) (node (lf 136904835916005) (lf 7231844335302459260950) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359091) (lf 8781695136252470034526) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 3506557) (lf 548899) (lf 548899)) (node (lf 1315106069256880132) (lf 954848888547246108) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130305886871749) (lf 7305577260705321746440) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 104465953898518) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 14630871130) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 14630469704) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 1071957875511640072) (lf 14295916739) (lf 14295916739)) (node (lf 17249018103) (lf 1044923081459793952) (lf 17249018103) (lf 17249018103))) (node (node (lf 46731190542357) (lf 954875280517398604) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 981879284283686956) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869853) (lf 7305631306099873546252) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 1044949469739221028) (lf 3424537) (lf 3424537))) (node (node (lf 121506840682645) (lf 16643981336) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747289283) (lf 1008926169741606984) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132963) (lf 8191075026037589147668) (lf 130307766132963) (lf 130307766132963)) (node (lf 3457353) (lf 891820490707484740) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7158066364012550996100) (lf 126452897726475) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 8486484144393913319452) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695823) (lf 8559964864919107715080) (lf 1695823) (lf 1695823)) (node (lf 62129856897071) (lf 7674737329858134196246) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647185) (lf 864785690750451723) (lf 647185) (lf 647185)) (node (lf 1466515) (lf 126458065109076) (lf 1466515) (lf 1466515)) (node (lf 117112149942421) (lf 8560181037701221892104) (lf 117112149942421) (lf 117112149942421)) (node (lf 25636552814) (lf 909828290536620064) (lf 25636552814) (lf 25636552814))) (node (node (lf 10256524826167014998022) (lf 1035944471588290644) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 864796144299327646) (lf 8265123229802647207990) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832738461) (lf 7231916387398939181068) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 909831589474156582) (lf 3227941) (lf 3227941))) (node (node (lf 10805829783) (lf 1026943867054456856) (lf 10805829783) (lf 10805829783)) (node (lf 56630151028807) (lf 8265096220299510841420) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777123) (lf 104465953882132) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490133) (lf 909834889619652676) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221601413) (lf 125353386082328) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 136350985551916) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972619) (lf 7674566185375712411656) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 909811792090529818) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 918834388870463542) (lf 1695903) (lf 1695903)) (node (lf 1396180759362289686) (lf 136354877866086) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14161600663) (lf 6493920523659648335884) (lf 14161600663) (lf 14161600663)) (node (lf 3482023) (lf 7674755349754201849888) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 1026943869671735392) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744801) (lf 102262098165818) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457348640) (lf 7453367388276404027404) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178801) (lf 909828291207708714) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293661) (lf 6715389547731715719196) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 936830094205911060) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 7674755343157132083220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 8560199085085080240196) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760533807327459983364) (lf 85770967580700) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 123157785346106) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 7305676339897124077576) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 991351) (lf 909828290133966874) (lf 991351) (lf 991351))) (node (node (lf 3422724115) (lf 918839882200645643) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 8265006130714777223212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955624935450) (lf 693631310845132812) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162383) (lf 909823886718533668) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 918820090991050776) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 8486484164185122619456) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 6272586620770541846548) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 7674728336952530599984) (lf 3408193) (lf 3408193))) (node (node (lf 123158188531868) (lf 7084387479601361141788) (lf 123158188531868) (lf 123158188531868)) (node (lf 14698504387) (lf 5682227753418909384712) (lf 14698504387) (lf 14698504387)) (node (lf 136355080093924) (lf 8191075027137100775446) (lf 136355080093924) (lf 136355080093924)) (lf 3539315)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 1035913683047874588) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130306155323589) (lf 8559955857719852957704) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 936849887629803542) (lf 7315693645) (lf 7315693645))) (node (node (lf 95118293049477) (lf 15301959780) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124835161333661712) (lf 917576) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728659) (lf 936853185225162760) (lf 1728659) (lf 1728659)) (node (lf 141303956185273) (lf 7453232291282698944544) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981044251920580612) (lf 1008918473160097803) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 104466155389082) (lf 864791188845625398) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241820749) (lf 104463000174604) (lf 6241820749) (lf 6241820749)) (node (lf 3244315) (lf 828759099599880230) (lf 3244315) (lf 3244315))) (node (node (lf 990879889489084564) (lf 100063074762776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289221) (lf 1117012562409111624) (lf 117111747289221) (lf 117111747289221)) (node (lf 129757943210210) (lf 909808493555646484) (lf 129757943210210) (lf 129757943210210)) (node (lf 3342667) (lf 1044942878038360132) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 196619) (lf 2483101701) (lf 2483101701)) (node (lf 12550774955) (lf 8486529180390187106332) (lf 12550774955) (lf 12550774955)) (node (lf 7449747535) (lf 7305604282303086018568) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 8191264178321450680342) (lf 16040911023) (lf 16040911023))) (node (node (lf 647179) (lf 954857688331354156) (lf 647179) (lf 647179)) (node (lf 12550824099) (lf 125358956118106) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 8560199052099731406856) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248821441) (lf 909831589071503392) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282224791) (lf 1117009265149542484) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 7527136375461634375738) (lf 1581121) (lf 1581121)) (node (lf 6510338127) (lf 8560081960708442816524) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 8560172046994641551398) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 100066027552796) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106405347334) (lf 8412724216084984234060) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407277777063) (lf 891817189756682260) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440987) (lf 909835989131280454) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 136348502523928) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 112162400469046) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 909801896485879816) (lf 16040845519) (lf 16040845519)) (node (lf 13651122103079349665842) (lf 6494019610548032061466) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214731789) (lf 1008906378532012043) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 819749697698054188) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040021) (lf 7305577262904345001996) (lf 2040021) (lf 2040021)) (node (lf 3178761) (lf 8191291205416773091360) (lf 3178761) (lf 3178761))) (node (node (lf 120407194837147) (lf 1117015861950873696) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197630113) (lf 8265123232001670463546) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321425) (lf 8560181039900245147660) (lf 15101321425) (lf 15101321425)) (node (lf 3359031) (lf 8560172049193664806954) (lf 3359031) (lf 3359031))) (node (node (lf 87045020344130017658339344) (lf 7527046286976412385308) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12101532530700077006856) (lf 101165808132128) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 57731273498697) (lf 8560226080294565445652) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457383) (lf 8191264204709729747014) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9195012228) (lf 11543863340) (lf 9195012228) (lf 9195012228)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (node (lf 123159329751244) (lf 7305703361494888349704) (lf 123159329751244) (lf 123159329751244)) (node (lf 974903) (lf 936853186433122330) (lf 974903) (lf 974903))) (node (node (lf 10134659219) (lf 105560632983563) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 954857684640268332) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 828747003226963980) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 111063023042596) (lf 3293455) (lf 3293455))) (node (node (lf 33537051025421) (lf 11543085080) (lf 33537051025421) (lf 33537051025421)) (node (lf 13624729795) (lf 981896874993221704) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 7453178241490100633620) (lf 1876195) (lf 1876195)) (node (lf 3522881) (lf 7674737344151785357360) (lf 3522881) (lf 3522881))) (node (node (lf 2886000675) (lf 8043618171436002656284) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 7305541231908302716936) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960171) (lf 936831191234150422) (lf 16040960171) (lf 16040960171)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 7527136358968959959068) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947084) (lf 5903624711100845686792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040681643) (lf 7453232285785140805654) (lf 16040681643) (lf 16040681643))) (node (node (lf 352267) (lf 1105992) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 123158187999296) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 104465953783816) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 7674737332057157451802) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 116557292929096) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 94565516771372) (lf 33539064422427) (lf 33539064422427)) (node (lf 999920078253801626) (lf 8191048000041778364428) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277077) (lf 1044942872669356068) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663780156267462668) (lf 13690830872) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 1117004865827602504) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 6272613642368306118676) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 107764891713604) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 9059893259) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 8265060165114212745244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 6493929528659879837704) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941677) (lf 1044939577221775382) (lf 1941677) (lf 1941677))) (node (node (lf 918820095354028164) (lf 1138800) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12886352046) (lf 125358016593996) (lf 12886352046) (lf 12886352046)) (node (lf 12544308438262509879364) (lf 7453367386077380771848) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 761917) (lf 7453277327278972731424) (lf 761917) (lf 761917))) (node (node (lf 14295474325) (lf 1117004867103031372) (lf 14295474325) (lf 14295474325)) (node (lf 4362575917) (lf 954863182198407222) (lf 4362575917) (lf 4362575917)) (node (lf 14832853197) (lf 7453232280287582666764) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 891813892429758502) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 112155286896664) (lf 2214846491) (lf 2214846491)) (node (lf 1026932878448541828) (lf 1035953265466703944) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029942616135) (lf 7453232284685629177876) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 936859785516154954) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 100064886702104) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 112161729380396) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 6125039683181291503624) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 6272613645666841002010) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302667) (lf 1008900883859898412) (lf 1302667) (lf 1302667)) (node (lf 1458324) (lf 126458870415456) (lf 1458324) (lf 1458324)) (node (lf 1827015) (lf 8560289124092278980616) (lf 1827015) (lf 1827015)) (node (lf 3227907) (lf 7674728328156437577760) (lf 3227907) (lf 3227907))) (node (node (lf 18143619751945) (lf 1035947770123173978) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926222913568) (lf 9150449853951027707962) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070927) (lf 936849886958714892) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 8560226090190170095654) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627843104918) (lf 116558702215196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035941177349128326) (lf 1117015860944175200) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 7674728321559367811092) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342687) (lf 1071967774740168778) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1237127) (lf 819740903416971292) (lf 1237127) (lf 1237127)) (node (lf 129754184655018) (lf 12214730806) (lf 129754184655018) (lf 129754184655018)) (node (lf 53331750395977) (lf 7231871349203642138632) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 8191120065332397817882) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 918836583665713163) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669479) (lf 8412553061706957799468) (lf 135802102669479) (lf 135802102669479)) (node (lf 52233044189211) (lf 8781316788803793485836) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326217) (lf 101166210138148) (lf 3326217) (lf 3326217))) (node (node (lf 120409073868947) (lf 1117019160485757030) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 981890277923422272) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 8781587004781436207116) (lf 15101304993) (lf 15101304993)) (node (lf 3391803) (lf 909828291610361904) (lf 3391803) (lf 3391803))) (node (node (lf 123705863954589) (lf 6863008536317934354460) (lf 123705863954589) (lf 123705863954589)) (node (lf 12175256455500821782538) (lf 1044931878425788464) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 62129454227529) (lf 7674539171474529533974) (lf 62129454227529) (lf 62129454227529)) (node (lf 3441009) (lf 8191291228506517274698) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 1017911383730471075) (lf 8412580074508629049372) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 121510062301387) (lf 828743704423596040) (lf 121510062301387) (lf 121510062301387)) (node (lf 130857723052202) (lf 7305703369191469744150) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1400971) (lf 14228185172) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 136352327729216) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 936849886690279432) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583272) (lf 8781650062872800903194) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7748434236364146507923) (lf 125353654517832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414163272302936090) (lf 918828889500385324) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6510321755) (lf 6493974566855176880140) (lf 6510321755) (lf 6510321755)) (node (lf 3277079) (lf 936859778536783908) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 15301640216) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 1035944469373550664) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520133) (lf 7305631310497920057364) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260743) (lf 122058542874718) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 116557292929035) (lf 1335443) (lf 1335443)) (node (lf 32438613270563) (lf 8265096193911231774748) (lf 32438613270563) (lf 32438613270563)) (node (lf 8707854109071898132620) (lf 7453160220494521352200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 8191237156723686408214) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 819749693805658123) (lf 139275) (lf 139275)) (node (lf 1499315) (lf 119860995244116) (lf 1499315) (lf 1499315)) (node (lf 12544308438262509764628) (lf 8781532959386884407304) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1941725) (lf 104465953980448) (lf 1941725) (lf 1941725))) (node (node (lf 30238247673875) (lf 1026937272333533268) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911309471) (lf 1035927976699035702) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101304989) (lf 8191120057635816423436) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 1044936279760633894) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 7516782616) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1117019159478976584) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 7305703368091958116372) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 1044949475108126800) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 116557292929048) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 125355869110316) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966989007) (lf 7231844327605877866504) (lf 14966989007) (lf 14966989007)) (node (lf 13577312604388730732592) (lf 7453205266386399789082) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1433735) (lf 1116987274916986924) (lf 1433735) (lf 1433735)) (node (lf 65424633159703) (lf 15301738596) (lf 65424633159703) (lf 65424633159703)) (node (lf 1630359) (lf 666609713080860684) (lf 1630359) (lf 1630359)) (node (lf 3326211) (lf 7674737335355692335136) (lf 3326211) (lf 3326211))) (node (node (lf 32437673631771) (lf 1117012563415990362) (lf 32437673631771) (lf 32437673631771)) (node (lf 141300197744825) (lf 1008908577555415098) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690051105) (lf 936853185493598220) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391789) (lf 7305703380186586021930) (lf 3391789) (lf 3391789))) (node (node (lf 35736342732825) (lf 126454307012636) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874311) (lf 891789699885613068) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394310) (lf 7674737328758622568468) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 8191246189211708604484) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852209157) (lf 1008892087766876188) (lf 40133852209157) (lf 40133852209157)) (node (lf 1433647) (lf 112162668904506) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 8191102041038283653128) (lf 53331750363153) (lf 53331750363153)) (node (lf 958565) (lf 7674638252865355120666) (lf 958565) (lf 958565))) (node (node (lf 1204243) (lf 102262098051083) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 7527136367765052981292) (lf 135802505322663) (lf 135802505322663)) (node (lf 50033349713947) (lf 7453160222693544607756) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260685) (lf 1044928579017981988) (lf 3260685) (lf 3260685))) (node (node (lf 8043618171440365453450) (lf 10469212184) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5570617411) (lf 1116998268757803072) (lf 5570617411) (lf 5570617411)) (node (lf 17248821409) (lf 7674521155976508391444) (lf 17248821409) (lf 17248821409)) (node (lf 3522875) (lf 1044939578966605872) (lf 3522875) (lf 3522875))) (node (node (lf 123156108132508) (lf 8264961085922410414108) (lf 123156108132508) (lf 123156108132508)) (node (lf 13758980291) (lf 936856482484977732) (lf 13758980291) (lf 13758980291)) (node (lf 136355080093924) (lf 7305631311597431685142) (lf 136355080093924) (lf 136355080093924)) (lf 3391859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 981870486714122268) (lf 56628540137507) (lf 56628540137507)) (node (lf 112713566560397) (lf 7453151213295266594824) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 882806692101259286) (lf 7584194661) (lf 7584194661))) (node (node (lf 80999653353768227677749252) (lf 15033491552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 15033172040) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 882809989696618504) (lf 14295916691) (lf 14295916691)) (node (lf 16712130793) (lf 828753601639006240) (lf 16712130793) (lf 16712130793))) (node (node (lf 46731190509573) (lf 981896874993221643) (lf 46731190509573) (lf 46731190509573)) (node (lf 102816351084699) (lf 1026915280557473836) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 7453205258689818394636) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 828755801064947750) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682637) (lf 864785690750451736) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311491) (lf 1026940568519524424) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425541) (lf 8560009907512451268628) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162443) (lf 909834889216999492) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 136348502523915) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 981870488190664732) (lf 11745468587) (lf 11745468587)) (node (lf 5436465227) (lf 5903651732698609958920) (lf 5436465227) (lf 5436465227)) (node (lf 7584210991) (lf 8191246163922941165590) (lf 7584210991) (lf 7584210991))) (node (node (lf 90119) (lf 918828891043889196) (lf 90119) (lf 90119)) (node (lf 12550856883) (lf 14227996756) (lf 12550856883) (lf 12550856883)) (node (lf 14832804037) (lf 8781541966586139164680) (lf 14832804037) (lf 14832804037)) (node (lf 25636552798) (lf 936849888300892192) (lf 25636552798) (lf 25636552798))) (node (node (lf 10256632912558071889926) (lf 116557293158484) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 864796144299262110) (lf 981884781841825846) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8265136760400524181660) (lf 7305703363693911605260) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260709) (lf 7305793449980110340134) (lf 3260709) (lf 3260709))) (node (node (lf 12819112095) (lf 123152819290136) (lf 12819112095) (lf 12819112095)) (node (lf 12027628456416746422278) (lf 8412670172889455689804) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 128108608643271) (lf 891813891221798932) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539285) (lf 936856487383924804) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221666949) (lf 126452897726488) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 102266795671606) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 8191075019440519381000) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 828753601236353050) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 954863185889493046) (lf 1695919) (lf 1695919)) (node (lf 1396180759362191382) (lf 16643981424) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 16577716423) (lf 828743704692031500) (lf 16577716423) (lf 16577716423)) (node (lf 3514795) (lf 8191264183819008819232) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 1035951068658057312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 1116994970222919738) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 7674728317161321299980) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211569) (lf 909831589742592042) (lf 3211569) (lf 3211569))) (node (node (lf 35736342700049) (lf 6862963500321660567580) (lf 35736342700049) (lf 35736342700049)) (node (lf 44535120437257) (lf 909809595953266710) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 8191264177221939052564) (lf 1908841) (lf 1908841)) (node (lf 3457381) (lf 8191291225207982391364) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740205138888510980100) (lf 85771236016156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 125356808634426) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 7453250292487068925960) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147495) (lf 936849887898239002) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 954868679756480523) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 8412580083304722071596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765561280206010400794) (lf 6125012663782550487052) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211535) (lf 1044931877552914468) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 1026906483658555416) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 8412724209487914467392) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 828747003763834900) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 8191237171017337569328) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 837755297430192156) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 5903588682303826657288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16644907238) (lf 8560009908611962896406) (lf 16644907238) (lf 16644907238)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 85769423749148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 8781316786604770230280) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 999900282413105174) (lf 7315693613) (lf 7315693613))) (node (node (lf 112710479093893) (lf 15435874315) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751783085) (lf 16643981384) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 999903580008464392) (lf 14698569923) (lf 14698569923)) (node (lf 17249018041) (lf 7674593220167616217120) (lf 17249018041) (lf 17249018041))) (node (node (lf 10182981046450943836164) (lf 1008918476045942860) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816283967642) (lf 8043645207327418089526) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241820701) (lf 909804095509135372) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 7305703377987562766374) (lf 3277083) (lf 3277083))) (node (node (lf 990879889489084556) (lf 102259413696536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311429) (lf 1026943867054456904) (lf 125907840311429) (lf 125907840311429)) (node (lf 127558718603460) (lf 936830091722522644) (lf 127558718603460) (lf 127558718603460)) (node (lf 3375437) (lf 909835988728627270) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 1138712) (lf 4630585349) (lf 4630585349)) (node (lf 11745452195) (lf 100067101294636) (lf 11745452195) (lf 11745452195)) (node (lf 5302214727) (lf 7453178234893030866952) (lf 5302214727) (lf 5302214727)) (node (lf 131407076245678) (lf 8560199059796312801302) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385055) (lf 981879282806915083) (lf 385055) (lf 385055)) (node (lf 12550824083) (lf 126458467762266) (lf 12550824083) (lf 12550824083)) (node (lf 990909030104334484) (lf 8781559980984648679432) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303889002688) (lf 999903581619077152) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 819742003734659206) (lf 1008926169741606923) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738221944865) (lf 7822284280641524072506) (lf 35738221944865) (lf 35738221944865)) (node (lf 6510338079) (lf 104465953816588) (lf 6510338079) (lf 6510338079)) (node (lf 3260711) (lf 7453376409769309945894) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 102265050841116) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 9150593979034708475980) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805324288199) (lf 909831588266197012) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 936857586895552582) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 10469212171) (lf 188423) (lf 188423)) (node (lf 130304007577771) (lf 116560447045686) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 936823494652755976) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 828755800259641370) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 1008906381418037302) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 7084387488397454164012) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040033) (lf 7453151215494289850380) (lf 2040033) (lf 2040033)) (node (lf 3211529) (lf 8560226086891635212320) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 1117015862219309152) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620231119024) (lf 981886980865081402) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821471) (lf 7674755338759085572108) (lf 17248821471) (lf 17248821471)) (node (lf 3408183) (lf 7453376411968333201450) (lf 3408183) (lf 3408183))) (node (node (lf 87046200935750735069642768) (lf 7822194192156302082076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 909815093511405600) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 8560289130689348747284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539303) (lf 8191291226307494019142) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1122438) (lf 12214951990) (lf 1122438) (lf 1122438)) (node (lf 11879702695) (lf 12885491776) (lf 11879702695) (lf 11879702695)) (node (lf 14027440332) (lf 7453277314084833198088) (lf 14027440332) (lf 14027440332)) (node (lf 7986798647) (lf 7305793443383040573466) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 1116998269764829248) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 981879282807144492) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 855768600991186956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 111063425695780) (lf 3326223) (lf 3326223))) (node (node (lf 51129237069837) (lf 12214255640) (lf 51129237069837) (lf 51129237069837)) (node (lf 14161600707) (lf 1008918473160097864) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 7674539170375017906196) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 8560181059691454447664) (lf 3547567) (lf 3547567))) (node (node (lf 3422871587) (lf 8264979100320919928860) (lf 3422871587) (lf 3422871587)) (node (lf 42336231399437) (lf 7453115184498247565320) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906660555) (lf 1044917583901655062) (lf 15906660555) (lf 15906660555)) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 7822284264148849655836) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939107644646129676) (lf 666607514057605128) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15235375275) (lf 7674593214670058078230) (lf 15235375275) (lf 15235375275))) (node (node (lf 614411) (lf 1138760) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 125357211287616) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 882806691161735176) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 8191291202118238208026) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 116557561364552) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 1116987273641525292) (lf 32439015923739) (lf 32439015923739)) (node (lf 990912328639266970) (lf 8559982881516640485388) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 909835981346619428) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397525) (lf 14227767320) (lf 88521223397525) (lf 88521223397525)) (node (lf 42336097181763) (lf 981901273039798344) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859779) (lf 6493974571253223391252) (lf 1859779) (lf 1859779)) (node (lf 3162439) (lf 108864403341382) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 85770966892555) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 8412634117704157593628) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898132676) (lf 855766401699463176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 7305793441184017317910) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891447050372) (lf 16644104312) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12886352044) (lf 126457528238156) (lf 12886352044) (lf 12886352044)) (node (lf 12544308438262509879316) (lf 7674728314962298044424) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1711431637323710524) (lf 7674638256163890004000) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14295408773) (lf 981901276059746388) (lf 14295408773) (lf 14295408773)) (node (lf 4362575901) (lf 981884780365283382) (lf 4362575901) (lf 4362575901)) (node (lf 14832853149) (lf 855777397084340236) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 909828290939273254) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 119852807815192) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276495052932) (lf 125351842578504) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616103) (lf 7674593213570546450452) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 999910180299456586) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 102263641554968) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 116559775957036) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 6493974564656153624584) (lf 7449862223) (lf 7449862223)) (node (lf 62129454063665) (lf 828750302701420570) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433739) (lf 1026915279751708683) (lf 1433739) (lf 1433739)) (node (lf 1507476) (lf 15033303136) (lf 1507476) (lf 1507476)) (node (lf 2023647) (lf 5534689831825006821388) (lf 2023647) (lf 2023647)) (node (lf 3252619) (lf 8191237162221244547104) (lf 3252619) (lf 3252619))) (node (node (lf 1261021641035644936) (lf 119855828041818) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1441187618913386528) (lf 918836583665827898) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14967070879) (lf 882809989965053964) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 8560289140584953397286) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 119857237147676) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 666607519493423112) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 8191237155624174780436) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408225) (lf 1044949475510779984) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1368199) (lf 918820095219302428) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 136351656640566) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418185) (lf 7305658325498614562824) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 8781415875692177211418) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 954865381221548043) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669463) (lf 837764096207568940) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909905995) (lf 5682272791614206427148) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178765) (lf 909818389160312868) (lf 3178765) (lf 3178765))) (node (node (lf 6862900449933387776138) (lf 1117019160754192486) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4765294659) (lf 1026926274868215872) (lf 4765294659) (lf 4765294659)) (node (lf 123709890896033) (lf 7231799298206673846292) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440955) (lf 1044936280431722544) (lf 3440955) (lf 3440955))) (node (node (lf 123708011454623) (lf 7084369465202851627036) (lf 123708011454623) (lf 123708011454623)) (node (lf 12175256455500754599946) (lf 12752191605) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500738633) (lf 828750302432985110) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457393) (lf 8560226109981379395658) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 1315075282931302404) (lf 9150449837458353291292) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 114912724082829) (lf 855765302187819016) (lf 114912724082829) (lf 114912724082829)) (node (lf 129757540335786) (lf 7453277321781414592534) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1663115) (lf 14227767307) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 13690830920) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 999900281473581064) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583272) (lf 909815090625413152) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1220629) (lf 126452897726536) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 8043735273822407524396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6241869909) (lf 828750301761896460) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 999910174259494948) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230797) (lf 15435874328) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 116555749425224) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 7453205263087864905748) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293511) (lf 127556101013608) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 119855827861515) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 8412670146501176623132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 7674521149379438624776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 8560172038198548529174) (lf 7584211047) (lf 7584211047))) (node (node (lf 253969) (lf 819749699509993516) (lf 253969) (lf 253969)) (node (lf 1532083) (lf 123159530176596) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 7674737322161552801800) (lf 14295916741) (lf 14295916741)) (node (lf 17181802716) (lf 882806692772347936) (lf 17181802716) (lf 17181802716))) (node (node (lf 30238650343447) (lf 1026937269984591883) (lf 30238650343447) (lf 30238650343447)) (node (lf 7084410014100092207262) (lf 100063074910262) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832804045) (lf 8560054939110678544396) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 1071957877524906022) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 1008918473160097816) (lf 6375596055) (lf 6375596055)) (node (lf 43435608825923) (lf 136347495825480) (lf 43435608825923) (lf 43435608825923)) (node (lf 65427854647335) (lf 7453277320681902964756) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424597) (lf 1071971072872398928) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 119855827861528) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898341) (lf 126455380754476) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040730831) (lf 7305631303900850290696) (lf 16040730831) (lf 16040730831)) (node (lf 958547) (lf 765696601867190298) (lf 958547) (lf 958547))) (node (node (lf 1695879) (lf 864791188308672523) (lf 1695879) (lf 1695879)) (node (lf 1396146124410372118) (lf 136354743648356) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 2023575) (lf 6124985642184786214924) (lf 2023575) (lf 2023575)) (node (lf 3350935) (lf 8191246169420499304480) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 1117012563684425818) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691323553) (lf 1026922976333332538) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332689952801) (lf 999903580276899852) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 7453277332776530870314) (lf 3457325) (lf 3457325))) (node (node (lf 53328528777241) (lf 10469900316) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453641) (lf 909804098395127820) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394278) (lf 8191246162823429537812) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375461) (lf 8560181070686570725444) (lf 3375461) (lf 3375461)))) (node (node (node (lf 40133852274697) (lf 1026906486276390940) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719403) (lf 116560715481146) (lf 3288719403) (lf 3288719403)) (node (lf 62127843385361) (lf 8560036922513145774088) (lf 62127843385361) (lf 62127843385361)) (node (lf 958549) (lf 8191147086930162090010) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 105562176553024) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 7822284272944942678060) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955625001034) (lf 7674521151578461880332) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293453) (lf 104465416192036) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539877081226) (lf 774704900767711256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6644359235) (lf 8043699256020504772672) (lf 6644359235) (lf 6644359235)) (node (lf 141302345375905) (lf 8191029990041315360788) (lf 141302345375905) (lf 141302345375905)) (node (lf 3350935) (lf 7305793455477668479024) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453079196) (lf 8412535038512355262492) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14698520779) (lf 5460866824533992112136) (lf 14698520779) (lf 14698520779)) (node (lf 136355080093924) (lf 7453205264187376533526) (lf 136355080093924) (lf 136355080093924)) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 1008892084880998428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793849485) (lf 7674512142180183867400) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194637) (lf 891813891356016662) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000833945388945089052676) (lf 15033171979) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795126800) (lf 15301640264) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794259) (lf 891817188951375880) (lf 1794259) (lf 1794259)) (node (lf 16712130745) (lf 7231871362397781671968) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182728842672787832836) (lf 981896878281670732) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 104466155454634) (lf 7084387493895012302902) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321741) (lf 7674566187574735667212) (lf 6510321741) (lf 6510321741)) (node (lf 3162395) (lf 7305676356389798494246) (lf 3162395) (lf 3162395))) (node (node (lf 121506572181645) (lf 1008900880973791256) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182403) (lf 1035947767908483144) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307766132933) (lf 792714901499183124) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195211) (lf 936856486981271620) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 85770966892568) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 8412724189696705167388) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 828747002958528520) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143398363182) (lf 8560181045397803286550) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 253963) (lf 918828887084204043) (lf 253963) (lf 253963)) (node (lf 12282388643) (lf 136353669906516) (lf 12282388643) (lf 12282388643)) (node (lf 14832803989) (lf 7674755336560062316552) (lf 14832803989) (lf 14832803989)) (node (lf 17249018081) (lf 999900283084193824) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256632915856606773254) (lf 116555749425163) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144030826654) (lf 1008906379606097974) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 7453277316283856453644) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 7674728331454972461094) (lf 3162407) (lf 3162407))) (node (node (lf 14966595743) (lf 1117015860944044056) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 8486484170782192386124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 909828289731313684) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359067) (lf 999906882167226436) (lf 3359067) (lf 3359067)))) (node (node (node (lf 882786900221427845) (lf 9060614168) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 59926672416781) (lf 105565330604086) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 8560009900915381501960) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 7305658335394219212826) (lf 811091) (lf 811091))) (node (node (lf 927837191354269830) (lf 981884780365135883) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 105015777091763) (lf 7084369473998944649260) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568218308758) (lf 855765302456254476) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3547567) (lf 8560199065293870940192) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 123154362925152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 8043735281518988918842) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401323032608) (lf 7453376395475658784780) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244337) (lf 999903582290165802) (lf 3244337) (lf 3244337))) (node (node (lf 53328528744465) (lf 7084324429206577840156) (lf 53328528744465) (lf 53328528744465)) (node (lf 57729259970569) (lf 765696606900404250) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243941) (lf 8781559987581718446100) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506533) (lf 8560226106682844512324) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9740205143287027277830) (lf 1116978478823964700) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449468971) (lf 126456320278586) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298454544) (lf 855780695350837256) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147447) (lf 999900282681540634) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422740499) (lf 981890277923356683) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 9150449846254446313516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 6272586616372495335436) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 12752191524) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521691) (lf 85769423388696) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161584323) (lf 9150593972437638709312) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 855768601528057876) (lf 6913024067) (lf 6913024067)) (node (lf 3473729) (lf 8560172052492199690288) (lf 3473729) (lf 3473729))) (node (node (lf 2617548835) (lf 7527109337371195686940) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 828739306377019400) (lf 1679437) (lf 1679437)) (node (lf 16644907236) (lf 891795194289356822) (lf 16644907236) (lf 16644907236)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 1116978477548503068) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301325) (lf 5903633718300100444168) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 891817189890899990) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552835717) (lf 917511) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995961004) (lf 116561923440716) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698569875) (lf 1044939576282251272) (lf 14698569875) (lf 14698569875)) (node (lf 16712016057) (lf 8560036935707285307424) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537312403) (lf 1026932874287022156) (lf 10537312403) (lf 10537312403)) (node (lf 4362575931) (lf 8412580088802280210486) (lf 4362575931) (lf 4362575931)) (node (lf 6241755165) (lf 1044912086343516172) (lf 6241755165) (lf 6241755165)) (node (lf 3326235) (lf 7453277330577507614758) (lf 3326235) (lf 3326235))) (node (node (lf 990878240020267148) (lf 105557948629016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 1035951066443415624) (lf 125908377182341) (lf 125908377182341)) (node (lf 129757741859012) (lf 999880487445233684) (lf 129757741859012) (lf 129757741859012)) (node (lf 3391821) (lf 936857586492899398) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 94560952975371) (lf 1409392645) (lf 1409392645)) (node (lf 12550791339) (lf 102266124582956) (lf 12550791339) (lf 12550791339)) (node (lf 6375989323) (lf 7674539163777948139528) (lf 6375989323) (lf 6375989323)) (node (lf 62129856946225) (lf 8191291199919214952470) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 647199) (lf 981879286095626284) (lf 647199) (lf 647199)) (node (lf 12416606357) (lf 14630649946) (lf 12416606357) (lf 12416606357)) (node (lf 1827027) (lf 8191291192222633558024) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 1044939577892864032) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768341) (lf 1008926172627337306) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223011888) (lf 8043645209526441345082) (lf 175926223011888) (lf 175926223011888)) (node (lf 6376087631) (lf 882806691430170636) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 7674737338654227218470) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 105563585773596) (lf 12819095703) (lf 12819095703)) (node (lf 13893165251) (lf 1026932872743518284) (lf 13893165251) (lf 13893165251)) (node (lf 131407143526599) (lf 1044939577087557652) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162463) (lf 1044943977952641094) (lf 3162463) (lf 3162463)))) (node (node (node (lf 319495) (lf 10470121500) (lf 319495) (lf 319495)) (node (lf 130303739125901) (lf 119858981978166) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 999873890375467016) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023635) (lf 855777398023864346) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 1026920779927552054) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 837764093523214380) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950549) (lf 7674512144379207122956) (lf 16711950549) (lf 16711950549)) (node (lf 3227913) (lf 8781587015776552484896) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 125351842578443) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620231119008) (lf 1026922977138868282) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101321377) (lf 8191264172823892541452) (lf 15101321377) (lf 15101321377)) (node (lf 3424567) (lf 7674737340853250474026) (lf 3424567) (lf 3424567))) (node (node (lf 87046201075363972919787536) (lf 8043555121041219354652) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 50032947060803) (lf 936836691275677728) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454243913) (lf 7231817313704694988822) (lf 62129454243913) (lf 62129454243913)) (node (lf 3285391) (lf 8560226107782356140102) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 12482723851) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 112163071557696) (lf 12819243183) (lf 12819243183)) (node (lf 123159329751244) (lf 7674638242969750470664) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130791) (lf 7674728324857902694426) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 112159246352456) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 1008900880974020652) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 7305604284502109274124) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 891820483057057828) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 12482723864) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 1026932871938015304) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 8191048004439824875540) (lf 15369789603) (lf 15369789603)) (node (lf 3391811) (lf 7674755358550294872112) (lf 3391811) (lf 3391811))) (node (node (lf 6644097059) (lf 8412553052910864777244) (lf 6644097059) (lf 6644097059)) (node (lf 59928820162629) (lf 7674476113383164837896) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906660523) (lf 828753600967917590) (lf 15906660523) (lf 15906660523)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p31355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eec80a8fc08a13125c28451838a92460624b8506a21f1894133471da21e1c728bfc6ab06b91e6e3b7879aa2fb201438b517b8102037412a8041012945e6077813f026145de04581bd22d545d617b8300a2e7030c32286f3100a1d4c14c517181d610e4061516f8ad607b237cc6f9018545b6025807aa2d7113406b50c5a18a02628b4c28105491c163ef8704a2cf191423951658f0e1b6a8b1c7190f1145860b881eaa2bf0fdc23e5111a222077a8aec36b07cd456e1aa81f0a15742ac061515984ea41fa8abc7890f2f201c3cb5155811a09ec06b50ad86aa07aa3c5c0c3215a04ca37bc0c30de61bdc40287f50db61e2c1da800700e9454e1ea8470a2a30354150514f806e02628a6d0e10e8d44de071843d226d452621a805b06d645228a5c05b22930f3c1db514781c6110c2d49136a28b030c37b90e100e9450e2b584808dfb1bf40615141848a0a8289fc4b909c144f602d8143026544ee06882a0a27343843d3513787a21b1e02d86c6a26b0e542cf51338de6030a840d0810431442609284bc8fdb20343f6865a8e7f442439f512d80b644b23abd0e10ead44c6070912f80b601da896c03b00e1424e0a180e104e2424a895c05b007a0f5c03951298a9e11da85cc33b0549424e02d90b90f861cfc10b800f000a424a85cc05b0dc61c3c85c50aba156086a893c0d105494496122829e8e3742bc38d509b802a030c84d86c2a2471f0c3a5512181f642123c8c76f0f21447e1a482a4a18b4314061511d8dea030a87ad0f5022d446e87181daa233016c06c809500e6445e87086ea845f021411750ff8cd643fa88ac31f067d444e40d8765901a1d92888d0af0e59443e3ef8748a21b08c404a910b8e9644263e186eea20f1fec3ba46cb8d961ea2882c27d04411a3e34791038d4e1fe4406880a8d2319ac34846d58daa1eca880d0490aa543fe339868e8f73206c3b8c80d0f711d8e87b876310321dc23fdc7fd0ff51bee37d80c2a1fb19ac33986918d22121c28787f9094e1eb640687aca0831d0c8208294a0c70cfc8318762a1f707a41b050f983760ce287bc2ab061543d638088070db943ce22780d6a10b01940df9084a1e30d2c0f550ef8462030c84d8744a1db20143a150eb8bee173a874c33b0661439e0fd85ad0439439606190ab20fd1cee3fa873aa1c71cb4870c7f50dbd435602f90d4a1bf017406190ad026d437640c8762a1b715ac0f850d981a60ce285ac745216a0a5a86bc04d00f5435601c80708dd3201c374507ba0f60a5a804c65b0d4e40243f550d3902e1ad2868c66b20d2205e3539009102d433e042805f03f642f41188739219b201c3a250aba1561cea865c1e906c5432602f90bca18f06940ba80c3012e431637988050dcd42a6044804b01451b3e025804d033d1b2e06186cf0df91b0639b873f0d821b2c36d878f2151430e37b80c28d8f030c37986f70d821b1c36d878b215342a403a50c18fea1e2a85fc73f0f861e3a85ec1fb043142ee1b583bca17301c40018130a16f025414a86e9216b201c3aa50b3809a01e2858c08f0892035a857c7f50e1542b638590ab8fea1bda3acc6cb0eb142a600383b6a0ef02240c89076a14f201438350a580e241e606190790db5428e3ef871ca1430b24198509f835604c284ec8050e6d1c6640387188f0f20143c3509b900e1bd284cc34f0669425e39481dc82d7022c0b5509581f604f2386c70d0fbe1cf2849c13100e2424638388050db5423e08b908d8e56422e4038700a1131b2c39f5087809601e2842c2df0279420e13f82a0a1031cfc06186cb0df505be045816ea0ff07ec10b416f820605ba83ec29520f7030c3a99079900a1bca83bc051014541d640f87e78c961b4e36987e6a0e719cc3598ff90d1941c6027807a8667022c0b7433186660344198476181a60cd236bc6d70ec1081e10282070cd11b5636a8800a0df14640e785528ee31dc41a0506d8cea1784346506b829e060236cc7f70db2205c834c6730d691b463fd86d10eea0cfa833c2ad058541963e586d50ef20d02831c6d90ee141863b886d9102e417e33d86b4a0bb1dc43adc8190eb5416e32c82d2a0b319ac34850578a4a1aba3f7c7ef0cb51c8e39187af8ffa1eba38ac6d50e2941563de87cd0ed51ede40c87b6a0a71b443af82d2a0a30a14121504f8a5e189c1cc8426a09b188c29283ef084d412e2a890498ff61ff43e45047803600bc1d1504583da06d41ae501b86f6406a821c737208320143a9503f81a607b281ec78d20771f7c386503980d2114481bc3c50b6a16f43345035855e0b02819c0c9019e00ca818c69f09c140be0d981eaa05b116c06b502b8a5610b2814c43508e91efe40287bea04f03ec09450258a5610c2811c62b0d5d40862b0901683df0a9406881eea03f0d54152501d850218f280dc08f08a20fd280cc56f0ace1aba80bc44d09014046047837520214056225901380d20dcc1e2407b80c601ea808c40b08920fd2807c66705814036353833f101620343b9500b8a661aba804c8191011401e10182428fa320343e850058c56400e29586aea00314342784fff8202042c0cd4ffd8cd619cc2e885d30baa18b43478ffb8d663fe63fb8ff79032205a7fac10b02d13fce3358ff18cee1a4224ac493092a00ca7f7c2ab063e0c227f6c6170a2e100a346c66b0d192ef6233846b1779) (ReplayFast.packedGroup 6 0x443c4bd5147808207e4885c095221608c2878c085048e07e436f50d5a1e2435289ec1eb226f07c4296819ea2670b2416f8e0502821d2a86acd2521aa3b9a894c61720114356125826f0082435288dc6a7221b1dec1a050f1a1e201dc8868f26a2330de41bb8668a21b0b240da82df216638146d2916d18d2038c0a08039220b01c4848874aa1e343c479350f5851a0cda878d16d18d2038c03b81b521e242cc6d250f1869606d40f5817121e23814879d085020a0c7419850f1807203c40a090e7a1ea01c286ac1f90462433e3a390c78e66083a849c27101ba010412a9092a18b1cf481d813680ef01dc7b550bd8e76085a03bc0771ea942ee34f85f4a16f12048cf847ca16701440c8919480ef3ccc1388077059207ec7fa8739219a464c11850ab8d120bca84fc0eb22e11c2e0d7870a8dbf09bc36f5093810242da840c081218941fe02f9080a0a3017c855504181b6431a81bc069206d40e604391369fdb09c48a346c180c21b0240cc37b207120560729152902710e48944811810e4572407c06121cd203621f90ba9013020488c4807834e45e2402c1a722791ff60d390928feb10dc8a547ef8102453a3f4c275219d01d602d807480e3016c038407380b601ca0a9c08302a5085e02f82168133020404c4231810a08c20aac08302a9055e0418156877301841dc43b780c20eda04ac08101290f8e04383e2876b01841da43bd80c20ef21ddc0610775087602f821c8433017c10c421b80be086a09bc05d026d04ce02e8132826b017409a413180ba04c21f0c08707c10f9604383e4812f020404b47e388d23fb2254c66f095112b633784ac895719bc25544a78cde129a119c08504650f9e04383e6894b19bc25245918cda16422c7c66d0b1d1f8603290b28fbf1ff43f7475f8ffa1d7a389c7fd0e251f4e3fe87d28f9b20344044371901a0dc23cfc80d0f3d1d36406874c8e43203439046c58fea1b12399c7f50e651c0e3fa87028f2b201489946bf900a1afa3bec8050f291dee3be877a8edb1df43b647278efa1c9a3e5c7cd0f951ef63e687bc8f671f343d947a38f9a1e8a392c7cd0e491f6e3f487da8f431fa43d047938fd21e4a3eac7e90fa91b3640c86cc8edf1dbc3f147c58ede1f123d4c76f0f511e163b787848f871f0c3f047c18fbe1f02397c7df0e5d1b0e40386c28f07201c3c14731900e1cc2353c8150d4d202e40986a69013202c35347f390121a9a3f8c8110d4d1fae40786a68cb71fcc32d477f8fe2196a366c7eb0cb50dc63bf8370802b1b3400a46c98d920052362c6c500291b0e36180148d7f1afc00a500781c2016c88d4ff580be45623a5c0f500ba427a3a2c1a523591d0e03391048e6f06d48784717811a41421fac08f07e902ae04480aa814f0224053422180ce0882114c0670451089603382248447019c111422780ce089a121c08d04851c060469006878b01a41e2413d80ca04f203ec06300f9029604480a48147022405140a9811202a237ac08b1fe905a6045816882cf022c0b3416d811605b2061c28d21e501de03b8f331ed639e47aa8271010607ec8868ebb01ce030c6a5824b02ea08c43a587c30dde025401a803700f63262061cf6b221a3aec73c81a51eaa020c5f58079193209340618dbc8dbf410411840c381f6039c032813d03823f0c8c981fb04e2017c1188745100e1bd4061848d888613347dd424d81ce06940fd808304e2017c078814502e6469c01c90d5067a1b6c36e86df100a201c3fa86bf0e2e1cdc3a187010e5a00548d68155217a41fc118811903ba15dc24683070cfa093428a9008a21b3d540fd8e7901063dac13891af1b7a46dc6a580dd049600fc0bc910ca36f46bc6de8e7900f232647b58f55236e06b42648fc2a36f00e407180f103f6020c138805f099a13247dd86f31f8546d631386aea367094477951b184aa3baa88dd11b00e1468e071803901e2468a379c4430186420437986f5100a201c36d86c300ea0ec400a51af836642560329094a35b020c078817302a546ae2c38032a353107423e51a781c605140b9911b21a9469607191a3a1ea43523a7c7e90e9d468607190d4a33f108480c51958112029405181ed232a07aa801c6bb200546763158264a337466c0ba817319b9466e68a81791b1d466611887450e96201c3e187550dde0a5404a833b22c1465e12582471a3901e6025806500f1465635d900480ef01dc7998f6b1cf23d548b68d4b1dfa09c404181fb049608c43a587c30dde0374020809502f2464686b8dbc870f18ac2134077870e3ccc7b58e791eaa3264710805f04e2020c0fd80e3035601dc0a181411d7646446de40778356038c0fd808304e2017c03b470781ea06ac36d88050e0e44f28c2c0e300be435436d88050e0e04ca03bd193219e08c42d187470e8a1fd440386df0dea1d54038807701860a5c01e83b32309464e1238efca2e345c421c854f0de6201439487a503be0a4c23a5191832241dc1d782451f8608c43a288070dea1d548b882951f820cec8c7c56b03e51c2e3a387f50e1604ca8c6c2471bf1462e0f991898aca461e2b686ae875f06dc2af81ec870f3ccc7b58e791eaa32647108d4b00be09c404181fb01c606ac07a8037049608c486787470e8a1d2c2d187f5100e1f0c36286df0dea1d54377801500ea030c14b8099070e0ebc8c2c4611f66)) (q (ReplayFast.packedGroup 6 0x1a7c8c691930fd14676890918d03f609bc11887e9216a1d1c2d185a90bbe43847188075202a00f47144f01a24201440d2919f23320914053841d1bf2467c0738f01007a1c1c038519981ce07ec02f826f010a08c43a390cd21c242bc88e80710866000c01e847d083a20147144dd7807a01c25e4c1a501ce07ec137808501122f240a281431ad601940df84c9099a37546e5844320fe16b40618dd6a327168c2fa4f0f80620e92786c1a501ce07ec02f826f0462366c3a38e39215e03d44024749a2da01dc8b887491e0f30f47868d7b2242378c0a18f069e1b0514783d19f1ca51d268b890e900ee1d143a4801b00a242145e48145028635aa3a4c1a501ce07ec02f874922423c1c0a18e391bf209bc0428247007608c485a8747219a438488e846100e93c1e0fd805f233e0694073826f010a3c346fc8d9b048a029c1fb8707213e44bc78783cf098a3c1a6cdc26f010a08c485a8747219a438488e8461225d1d260d280e700be09bc04280891b3605140a18dd31ad601943a484cd0f2a1bf46e586db0f220f3c03a80070769366e0d280e7038e07ec02f826f010a022441c8d9b12da466411882452325466602f8747219a438488e91a10e91366e0d28085011205c40b980a30e9209148774bc9a33e2f240b98d9aa2e343a48b6807702f630f472681b5069607ac85981711af643cc01c8de3028203bc8d246ffa14e1bfa874cc691cb13e0621c90e903863e02874c4330876035c1468f82997b1e5484b474580ee31a40bd874521d2039c0d281fb00be09bc042917118b610cc0fd82470fd242d42d18631197a4656146863ca2e31bec8918231048e316a874c05100f5423e84781dca1ab43a40ed47498866374c21c843b1baa375c0e190d48e8b07ec13787450e92022407381a500be09bc04290cd224644748b68c15027e30b403281bf0992470c65c844719791d160fd826f0e8a1d26118824722da316a3a2c0e7034a07ec13787470e921cec851872f042e0b248b68c1502e61d140ed830321d11bce16b831d06690dc6157831c82fb0914053417b98d207ec137808502fa038c1b886f317ba3454125803704621b7c85a91230dde1fbc04a86170a3e05ec88d515986060cd2878c071006e350a867c1fb213a43b482dc21704660b2474dc303065d1bce1b8817d18d201dc37981b501c607ec1378e9b1a8606d40fd805f010a0d2c89081f119da06ac2b5855f1aba357c21c86fb2112448c86746f398d207ec0be8077036a3a6c1b886f31a853a6e071826f010a092c01b91988de706d41a5913c86e30dc43798eb28fbb42248ac46f386e201dc042826f18d207ec0be80e30fba1bcc6c791211bde06ac07a905b01a6070c76a917100a2038c03b8e9b032e465405390f11da61084357834d0d3a0c02878c0e303f6017c137808508721bec89190f1046146560fd805f04de021412280a10462433488e843908fa3b4a82dd1211bde03d40d5905b22e30b248628ff4a0b744846f7808901c63a6c0b8905b21e3091c747505b81ea06ac0fd805f04de02143f482310dbe42d43a490cd0676428c88e8153232a0c0c066832e9d370144051919d01491bce02f80f1007205046f784cd09923b2c76a81ad0de51c760a9871d04651f761b8817d233e3a3a1b8c17d01c631a40fd808500ee06d48b88371234e36dc0a08e19036a453c17582c28fb3438403a4371869607ec13790f1036a0d2c0f5819103e215ac07191bb01e200e40a080751d360f541b883cf048e37e42668f0686e307ec02f826f010a1fa411890b50e8e177c39d86c5042e15dc1d8867d0c8a16c43ec87dd06e21b5c82d4e9b9d363c328ddc0e303f6366c6e9824700761fa485a80750b4619141ea83cf1bae370c6e591a388b2404a8a7d14f027945c68b88efb233f038c137824722a545c60da834b03d605c40c88bc8a1e31b6c84e90ed219f085c8b8823297932f2412391a31b352f2607181fb04de454c1188d9b0e8e43848d0417d98d207ec137808500ee467c0be8bdd1a2a092c06e91ba82fb05f406e8bfd20e2354c0fd826f232e34741188049219d05f60fd826f010a43c45fe8bc904961b7c85a817d18b543c68e281fb04de43c48cb90b517d2350c0be8efaa38b07ec1378737232e05c411891230dde01ec01a804d012a337474d8d1ca33f467c03b81b518d245b48598c151d36316a8e1c28d01ae10cc22d86fb035a32e2879c2df21e5470618180d5065d46fe21080a69f5343d47d451bd8c4a09928ddc6df216a05f474751b9837e42520bec2310e8e1ccc8a3804102f605f41088615223546de0da9136a35b06d40f550f1810a43c436f824b1a39469e83b8191048a1b7c19d81eaa33f45b462850b584de42d41185195886618c406b828d1db13a6e0fd826f048e3a6c1185193814e14cc0cd51798c461aba8b8c30321413a6e0fd87470e663a6a8acc4430df5453e08282c2a267189c805470d9fea1c343a550d5851a035a74dc045041d36963758703022d31a686a8e9b00ee453c6348da51e4d3b9e870912e9c0b06940b98039200d36968998da5224238148ac82471dcd45761b983a6a2b309bc07381431dce454e0fc803b04624534038513381ce06940b98145007201c480386db0676429c8be91330e8a0c0c198514fa1aa3a6c8b68d2502ea09bc74d80e71a4a092c8a38ee6a297) (ReplayFast.packedGroup 6 0x9d475d8e051b7a01448e080a302e2401c8c8803d0d721aec89f8fb2a38b0d547c451c38c46402a8c6ce21231a03d48c28efca38309148a98efca323014405180a702e2065c80386af007a10947d946ef9e3201dc8c886ef04fe0a941a48e7299db30b4645912119da305418180f10e391bbe37791b2a3770d2487951b39e1a322a8a0c349036a42d68b091b08e1746cc88e46ef8dde1c2a84bd14104611cde85390968ddf452c0fd82750dde1cdc6e1cbe11df5357e2bd85988e6f05d475946ef812209fc1a490d7053e466c122823122461bbc04a803f008641c46e1470b84ea07ec39b870b22da34540d287e123363374078871d0606350c676c1bf04fe0d2416f832e8e1709d40fd805f1f0245b46768d4301ea09fc1a4829f048a08c43a390af0e960b2486b919b0e3a1c2c18190b51abd1c2e07a870a9f0306940d58dee8e6f1cdc03c8f811a85416e13a81fb010a017c86186fb0e76448c82d47378e6e05c48d8916d19d946c60da834f04fe09d40fd81ab01ea1c74181832f059246ec3a54737836a09fc39b8e1904ea07ec02f81ab2362350a8ddc70923670a7c8668245046146c60318085011242a406b8245086643ba8c8d1911cf146b602f8807008a03bc37f51a79a022f8472951a586aa39ca8c8cf19232e464413a919f97c23bf28ccc281054146460bc91911931465e64c916d1a9546360d58e20a2e3069475d514b869e3bca8a3c2772185442e06a847a8adf0d540f580d1203d07be0f782a70acf15bc2b382610d5d0d463578351054542d60e1832ea13f14bc3574fa9836a3de61a78f7184fe3cca7b2c34f23593d3e16483369e3301dc78c8f269e670cd478fc337056a0c7278ccf331e1b0d24779c27f05493a9613f81c322d539ae0e186309baf04a407f82c09b3718f469bc5810c1d31f61b383b4809b01ec4b6804d0331095e312826880ef095c03b8f6498d31dbc3a040c3837e01940614bcf83ba025c374872a80ef095c03b8f528fbb44641d34745806e05d4803470d88b6465236fc2710b4e190c31b4631851a40b219ec57b0c1d09362c085d082f7422c08c407784ae39cc3a281fb04e201dc125825702f605d478c8bcf006a01ec645407784ae39cc12b8d4302f6069407380850e8a09c402f825700ee45b4645824d028a050c6db8e19037e03ec09e84c9059213347d38ff50fba3e72126c1a5049a0cf470c81bf00a2039c0fd808504e2017c3868fa50c62028c0538171083a3e5401e80710db61b843ca872f086607742a584808c6307ec042827100be091411886df216a1fa43a390cd06761cec88e8ff50c620b247d4470d80a2039c0428d9b048a029c1fb909f09923e9a383d0e303b90cf6095824d00a20694073833d23320914053841d0e0e375c7ca433d82560694073808504e2017c7d28f0d048a029c1fb8707213e44bc7d383cf098a3e72126cbe9049a36da12bc0770e1a095c78f8e6b1e9e34dc13a833d1d4a05d406d8ef317c309448a3433d9e9e07ec13a8d3706960cf463e91ad02e246cc5e746ff8dfe045a5e7c03701b2442a19ec34b036a1cdc0f8852d21ae067a12bc70d00ee1d14634825704e2398468081fb0496021407386df067a07348a38e52867b3984680824b2295095e7b88bcf1a56095c0a281431b5644847044257806e05d45f081a501ce401c038833d0db61b74370917d0dd2422c3978095012e077412b85170d4e1db468e8dab2242382407a87fd1fde054a68ec0f1022d2f3e13881fb179e00dc78c4bcf979e093466e912119da050c8cf8d1c9ee33dc463a8f7922e23e047045171827e435c6d54f838802025a7bccf711a5646c48a54f719ee23de407382711f062ff41258175228e316a7c1c03500f53de60fd82711e322ff47bc8ced1f0342147bfc01b00f53de613881fb1e3204fc86b8cdc9ee3098c8cb897a9e33039c0ba824b221531a63a282710e1a01dc6348e611a02393412580dd0e6e394c0b8914698d31d14386807702f634ac6348ea09cb31a7c1804e0f82f2045a634c0dd0e6e3bac0b881f704aa010404a90c70dd51d1672c8c691e311c3603b916d0e8a3c7c7358f4f18fa1c34752918d1f023dfc8c680e1034a020c13a81fb00be02247b880710db61b748be909d21da1e548458ff5219208cc21982ab0cfa3de470782d300ca06fc890875d01ae36bc3b8828d01e205cc08c8f830d7e055424484470a1e13ba7bcc0f522e13dc613a81fb00be00d401e8f71083a029c12282310fd21d1c86685a321c2447480a912f07663de28c6c145028636bc8908e0e9f0303840d28089231a383c0df91211b5e00e40d280831c0a0cec7c0518d81ea45c401d8ef2a2e33c1c038470d9cd63d3c71e91711c1e36bc0a080390e1942de81d86c88e1b020c0d5918d01ea09d40fd870d05920d2c0da81eb02e21c748e090b6a33b112c23d518d869606d40448f811efd43a634f85f69f03039413a805f00e21b6c8678795019a3e023a2d16d00ee1d1478c8e6118ea038c8748dab224238240d580f522e23a847758143230b3c1c8965171836a42ca874ce6101e200e48748ea102e605148d250e99cc203c471e8e09035605048c24f078db63c0685381329c7b0d2c8794bc9832e107c0524745a2da01dc8b887451e0d1d2686e87f28e8b1d248b880e721d201dc3a28bc922423c040a1919d1c7a))) (q (q (ReplayFast.packedGroup 6 0x38641a486f3066d0b6e62d827503f6017c042917105b6034465c81c11f823f0c21c880f8df6448c84b47e58b7e171433442dba2e209d40fd805f010a0a3c65c80fb027a0b2434484c91f823aec5f58fc30872153c7c486fb0f2a1be416d84c3099a422489187a50f8219a47dd821d046615042b983cf101e16bc2d4830709d21f7c23b84710fca185c3254d6b9da610dc2628eca99733aec0a18e2098b718c465c91bb18b533b676984391da932e66db81451d65316e6de81451d7518c63188def028a35aa318c1410286363a0f7c56f1e3209d4026807703de18c46bd91a51cf206d40f581710322469a318c1411ce6378c1aa90f31cf107be03b804d1e3215bc0f78fa9238a449c13a81eb02e20644882435b86aa41dc0c8805104c202946eb852f06b507be0f7824f03663de47c481ef83de0d54318835521b606cc5f0cdbd028238820f7cfa903dd093e1278e1883df07bc7c4424f828236da0f7c35503de093c6de81411d1e3882127c24f003600d40298fc11b7a3ecc0a083d51c4201d40d9813d0db60b2484e8ff4849f0d5413a805f17c236f40a08e210366093c0f881950ada1abc13082a2985b38e421c8e3a97c30214068828103d607c40ca854b1f823f1421d856d0abe1abc7e18261035a029c3ca83f7084a1e9440a8fb28adf01dc2b78be119162ff67868c98829b31440d28c15029a04fc6768c9897c33c6413a807717fa435c5f04bfda1ae09d45fe8063210e466c786910497c339346bd8e5322da34040bf8be097fb45b48cd8dc28adf3c6403b8bfd0ade32641a786308adf09d42b7817122da452c882456f8ade32e25fec0771e3209d461690d7226e3d940f5817103222ff45f08c5a9ecb0d3c64c4dc39b86350a616c0771e3230b464580771e3230b465c916d1f120d3c8db4cb99eca3e22616c275185a30f48b6856f1ca634040b88be0985b0d54878827503f6017c0429125226e07c464c827f237630b40d5855f197210e43855137836a3262892d16d229615bc0b89105a33e352a878d14b1f810df61bf837d0cd1439e0d990da8c6306d486d41ef84fe06d4799404d80ee01340f7863118ea038475090d5a2963d52318c1ef009a18c475080db22da34aa318c1ef22da01dc31883551ea5433e02881911db22f2480c835b03e51c762b5848283df013438e80d901c201dc0f78d152296352a85ac355203207ca0f7c04d0e3a01dc0f780e11f5242867868eb2a05f44641d141ef809a1c740708ebb009a1c7403b81ef1f110d6e1ad86ae83df03947e08355205e07bc04d82a6a05f3b640f79019054a0a9c06a80a108fd37e622583c48e3b1c7403e8c3c8e3b013478c80771bf21c7481790d717fa036c6288c8b22424504616502fa2da46ca76cc261237d1c7638e8f0d1db23baa7a7cf4f01b603a46ae4f4f9a2a037c7694eeb9a86036c7594ed99e1a0d3c0da8ed9226e40ba76cc1b5069e45848d88e188e3b45b460a8ed9029a322c05880af1db2314407881fb0e3a0c0c1a491bb185a316c85091ac9db3322c0da834f1c7a42d46164ea5a1ae322a730c3570d5d37e60268c991bf245b4707cd4b01b63aea6fccf8900ee0d5464c916d0c6318c412b829e829b30540b98c50809b3c6403b814d009a3a947a98e611bf236ac8908e0901ea06ac8c28eea9bf33984078803900e21b748458df91c1e34aa6fcc03900e21b748458e6101e2045c01c834904fe37e40b98e091d4244140da8f4e9d4b05347aa4e8f86aa06cc89e4df982e2093c7758ea103ee00ec89681730dba36ac39880510146091410746ef855a0b02026c14d00ee31d47a9804d054a18c6140860d0c4a0a9a026ce6121ae36ac8b68d2b02f20d54026414d9e3201dc377814d0c6239cc1a48e5304fe09d489291529aa70d3c15246319aa606940d1827f04ea07ec3188df91a2a00dc03886db213a43b47fa823305920c0c19c4df98c6237e46a981a304fe09d41a790d48c63354c7d48089035a069405f81a304fe09d47c08ed500ca46443188ea508ae3b647698ecb0b5a0f3c36090c89bf3354c0d581a5034609fc13a8349219e1b6c8968df91c7a3a3a77dd12322b208ca6a9cefb21ce354a856c6db08721e526a9c1fb04ea354c11890ad04660c1487886e10e5e1b74374828f1a863acc01b874504a605d40ee80970a2e2fa480650e79df642b413f8275069e06d486ad0cf0db643c2856c1fb04ea354c8564efb9f5209d477d86db03f643b4118824504660c0c370872f213a3fd4164918d1d6643548738db6a1ab0144051817121a9464603281bf01ad463677d86db04ea07ec87690ad8462091413f8349053d3bee13f912d054a0d2477d414d829a39e277ec03700e1381601b83d5080201cc32dd117012d093e0d990ac829b1bbc78c827503f64634095824f029a352c01b80710db643b411882511df905365f5917104ea07ec042805f238241dc6de80f1007201c436d86dd213a43b435f908b1fea432411985770cfa0c1c0a681190912196c36b82d29aa709d4042805f0e8e4334870873b223a01c489790c9086600f401b83b30b46354c8098d56849f01dc78c86ef231a3814095828f1302093c77e505d8c46183a127c27503f6454c896824f0db642748768ff5219208cc33e830705a6417419f50e781e200e40b990e69c0b0cec8e28e051a961d1475d4e058676) (ReplayFast.packedGroup 6 0x13c629c84f0a3c3023c045918091bf053446f51df804e031409e51dd818e0a827c0cf8109491a3e335868e9aef35dc0bf8cfca3b705cc0ba8cd6a3b30a0c1018222a3af014c05351d595622a7c1c58a90841308241058668a3a7021413786faa2af10f41b583bd22ae0f9a35fc05f03ee1afa8e8c44106d616b41de51cf81ea1e2a8e6c087087e1e528e5c25b014d47260dd831302cd471e33c86b2a38b06d406b51c18a56104c35751bf836e035a8ddc27b054146de225847c9757179c2f18baa9c330c941a0491f892e386247fc90b11fe0e3448f490b871e0e24485456f8ade0c028d9c325052640328d8c64b235b1b4c3ff456f836a13740f842d58ade0ed2167c2cf0caa0b528d5c03707f6025a8d3c4eb07c14696376809682a706ac07a8152a33f445c04a519b8f96202a8cbc0e5086a1e2a8c6c08d050a035a8c5d01b230b188c3055171851208828b0c0ef01ea33228acc1090665454e36186dc8f1701743c5514da29a08ba8a0c1fb045d44f62c191378d0e19a27d4c4511f5144a66b784c51ad1449628a85510f8e1f243d687fb095a129c1e486530d19448e26c83a2a20b098405350f99fe63fe67fc86b4a1e709fc19c50f19fee1ac2872c9f9064e2cf286ac553216b1f2c41050a18d721aba84bc5290d5d421e2948c8a9f8b125c2814fc381fa059a7e0c285066d3ece18f830c9f530dec1e243ab9f0212b21d0c3a1003e0eaa7d3c7f10da619327cec053082a0dd41d14f898cca167a7c0c7b310151ade35b86ae9ef314e428685529ee30fbc0f74f658f5a1f442c7865709493d4e28d838f080d3d3e24884bc9e330abc1624efb873212f2775c3990b3d3b561578ecb84760c72752c5370a053a862f1868c9d1f1ebc3b34e538af6182271ec6bb03d20d7a71dc52507de1402710c5271c3305842814e0f8afe00ca279c53909e51eee24387bb0f5e129a704c67320b137be14283349bc71fec253865320b1370e0ec8556880b11a430b84049b6f15fc2be80329933146464c4dab894e12940878385034210c40e3845d0aad363e248850098eb143c63a4d7ba20e0d020f2c1e501ad35ae3fd8ff29ac304941624259852609626aec23b0c15355e3de84f49a7308ec18b4ced847632e615783169943021c0408469080932660418081064e074c0c14c8b8d761aba63ac48709e9316e142831321f11e3e02f878f21824224861800b043130f604480d6985b14cc06b808903392ff6292850697d3014c0524be18dd21e225e4c0e501b2038c69c4813876e459403a46318c6231da407c1b722d51f7e02e880d207a04da3d2d0a70dcd1c2e01e80e307ae01d2379c5810c1118c61398ca08aef14b40d0456fa2ca01ca2b3cd610b5a355a2a2c5210a5605a400d80a48097012c052448d8a8a125c28044898372040c0b3433d8c5610ba183c4fb0de90c160dc813c849309d40fd805b010a00e48d080ef0db61b7435f909d21da422c7fa90c9046208cc33e82cb0aee0924185811b0ece12243ef41ef892e14842a18500834703f40d8818702cd05ae06f8043080202620a6c621067901de0b3816b02161402026c077009a05340d18c7521aa3a840a281431ea607bc6d5424f8542035423e41ef9c1244847aa41a3a1aa3a847a990d71b5601ec09f801b1c1242147aa414d809a01dc0d1814d01c2039406c81ef1da63454759824f00a22f2476c8ebb06921abc34e85690d79093e31891bb1d7507be0f78305049e433c6a1424f860a093c6a18f89036609fc1a781f10ace0a8a182c355060a0c1c2b581f1036a352a183d0770322098485a4305a1ce15ac0f881b517c107be6ae8fa506aa07bc71c81411ba641dc0c88261231507be71e8fc0829b068c0f7814d187a393403180db210e34020a6c1ef03463c640268077029a3a9486b8bfc85b715a4357414d84ea07ec0a682db00f6012c77542db80c6421c7868e0e83df0b6c03b81ef0ad63e241a781b503e10b6e16d807706aa15ac0f881b500fa326216dc1a305b6071c0748f4f22da32da16dc1a305b607be0d1807703de322c8b6830483df0d5489383551ee207ba182cfa501be350a16dcc5122da3d3a0f7d0f101be465a0d1c04d0ade07bc0d18e4d028a050c7398d7b1bc6448473c41a383de15bc78c827503f6017c042804d00ee316c0d1830504fe0b6c18391211f4e3acc26681a91f3a110c407430784fe42840a1911f1c310b6e0e182da860b01dc0268f190ade07bc62d827503f6017c0429171060a0c1c06881c51f8612344074307a2e209d402f8085197203ec09e82c921ca12347e1430583de01dc0268f190ade068c16d81c119710bae2c491aa85b7156c22685492306149423f41a384ea07ec02f808505b609fc17581a3037e070c616827f010a33b43858eb285d70b6c62d827503f6017c04286f31ad603ec890813d1f4e3acc7d28be905d60bbc26181a90872153c26686690df6430c3ca86f91f3a15cc89190c10f4a1f041e783bb0b5e0ed41198541102611c41b68307060a13948944d6b84fe09d40fd805f010a3e046b58c2d82863864616870b86921c2a6b5c27f04ea07ec02f808519da3acc37d83491df51bce26482db04fe09d40fd805f010a3e0437986fb224608cc1818d8f028635ac70c4d8f83f609d4042805f0df6448c119830304fe3acc6b5c34906691bce13f8d6b0286)) (q (ReplayFast.packedGroup 6 0x1f4e422804d23e6136449f44eda3e621b4679886b212e30b433b83210cd6023c046862310ce14443e687f90d1a258c61683210cd614443f98ff70cee178c2ec88c8809b2104422885f0efe01342768321011e0224046808b0fa605343d9893112261874049851f19f6053c49491e30a091f4e42088450efe0134276851d0f661f4c309851d064219ac7f847d3855619dc190866b011e0234045860d0c1e18b433185730a0e231430f88168f67023c046814d011200ac00c87b289db217c047808900560064046886909da219c0a687b38c46362a276cc2d064219ac28d87eb0fa6202c3d9808f011a0534437838f10ea178c2c78657058e12ae08784aa809b2104422885f0efe218c29585210a161ab41558677064219ac026808f011a30b4434886b090e183c2b99008809b0aac19086770cd6031c0478089011a00a4045814d0c1e15cc2c08229009a231430f80930fd6402467d87d309da24a44a589430bc60e3c2c748c59242244c8048487122d218e28586ad055619dc190866b011e023449588630a4a24fc243814d0c1e254c2b9861d2011218e42f886d123a024c495808f011200ac00c808d029a254c1d4838f1a7d1dfe6b988991256237415586770cd6218c356850b0a66149c48e893f090e023c046814d0c1e254c2b9838f0efe22463d984a490c7226449588dd0cee0224045819f021e4784348893e908b210442f8845112223144314c2d811e023461648c5a3e60c84335808f011a35cc435850d118930b630e8963829a21ba431c85f1122258c431850b0a2a14348f0892890c730b40e383210cd6023c04488630f96155c22e8ff30ff21f34309861f124214cc2164c2d8a960c8406480c7018a0084044808b033230b408791f70c3e378c881496390be2244434851512c533ce06480c7011e023435491da92c70c84335808f011a23160a68d8510dd2246190866b11be21946b988d50a2a202c3d987cb0a2a02240458891038e06740cc85271189224628a808f0112155c2a9853712c614cc29388d311b2121c44884a492c7145404780890116067c28288c5821e47d446c484590be23144b188d523e623640a781710a9603140458cf31089258e42f8841118a19ac28c832112c6361630e8ff09aeb18f43084963811e02340a6854b01920314045893123e6250c2a4814f0a7239da462c51910820c84335808f011a258c33b90590ff21fdc3e68ff70c262314306496391be378c08988449193023c04689630b021844462c62d0d6522ee3e688b98ff243fa457c08f011a0532431c3210cd620044058ff311bd210642f88af108222ec46288630a3a0c8c1558677117122fe6c48d7502ea335245cc66b011e023482c87f90f9a184c46488b9117e3bbc3f648bf811e022c242848717fa22fa462c677113223146c284871d42149c45f4d858a2a023c044808b20b21fe440087ad0f96361425384a5038e043c2ab819f0a6622e4448c40107f2350a420c85f23e622fc44885310a52218c0a78840912347cc45f889110c6053c26c884190c62104062808b118a33ce0f681cf1c8d2246044808b19e5217e17f88ab1122220442f887a9d43023c0458485090e141c45f4d8b874e10ba464c08f011a23226c2c089011606740cc8527021e47d445f48c98c360534464485f90fa361445283550692393c8f886770cd6443c309862b10be0c8c6c58e5123e647e43e6889b0ff23a828fcc51f0a26245a887c089011a09a2777c5730c1d393e044808d0c5209a26c2c089011a443a448c891110135ce044808b1a6314c4679c125033d2266044808b1131224e3e186fa91230bfc4558089011a022c4488cf31a62217c6c28d731ca247cc29788931116053c0498cf69b0b217c1a58e4f029e224c06285230a4239440f68d729a63031c12282a119e61aac06380c51b0a02241a58d1b9a62346a727c08d0116397a698c251048e34c2679c2ff115622446798245018e0a848f0808f011a032406391fd1c9e188c8ed4e4f90ce053c48b4cf39c9e47e47778cf29c9f031c1228089011a022c67b8e4f04aa0a8472d4eef8112022c128824719f1346e68d824b1ddd361619c83609ae702346b991ff02ea05e46c251ff9ae602240468cd102e6342a8fec89310be0224046808b029e024c6798cf9048e33da8fcc24523b92246044808b1122226629681e9033922460638321019203140108089011647e48fb8533185a067c1ac810f024a1abc30988911132378e28a8de2a3f30c84335861f23f247ee3f587fb1c11378e335880b0fd61ecc6f151038cd623547f8d1031fe147e6044808b0a16146c28b819f024a24aa8fbc3210cd6022404588d3123a3fc43fd89210fd6142c28a819f024a244a490c08f011a187449051f5890e129a8f9c08f0116148c8f94e51804e00640944cf3811202340458cf31c9e092c72851f38922141a8f8c089011a022c131826906aa47be356819ca3db04ac16945b38b6619a28f5c7f10da619223f3c7e70fe147a63f887d50b1d35ce044808d011633dc722817f1ae5476e6cd860c902f205c3594921829a2482829c665058939262f188a49b1702240458d779b1635da36bc6770dad362e8ed8d8b02f2344240ed053103935de6bb8e488daf0b4c82c86d71005479e0a787498e920c2a46fc08f011a187446f51e5890210b28f1c53721a1) (ReplayFast.packedGroup 6 0x24ee7cf83cb1f2d24d64539125111921ce424806900c624d44398c891a8e24ec89f8db4927724d4031806910e632240328e17028224ea689cfab1c9605e46894fab82fe05cc67f487390e60f5449a846508d62124034806512763eac7f8913f1c4e40260a18ec29fe3032c0348025002e07b40f8819306b20d2c7f186af0c460e947d84fe38d5e189c4914fab927621cc1ea83d9126a2124065806900ca3f8c6f681ed03e20d647f881411c6e389c27084af1f553fc649a8873127601947f18ded019607c41ac81ed07b2212403488a11b9e374425f84e11f573eac2988feb8b2e1aba7f1c145028644a26f6c06900ca37b40a08d8c9f57032c012801703da07c42988359097a3d26357862307493d1e41487949df7123c2978efa9e8319cc3584eef87de1822750c4fd0a9121ce034893500c6032c4398c4f03e23a661a58c9690e72124034893500c613840328c2b08d6257409f81cf182604944394e1b8c560284218493588d621241e683c712d243fc3fc87f70f5a3fdc70d89350a2a129432986b49c37386c23583cd08ca248c74c895c9d3b0d2c0f84e99891e21244b490ff10021f2c83788730a5e44241cc85f69c37212423583cd08ca248c1e383cf0196018c6488d8b195644fc60d8e1b096a257409f8d8503e20d648bc4c2d819a032c1648337185939de1b583e09cbb06ac8e74e438196008c80581689c3721242704c359c362fd40bc8c349c3705fc0b98bf29be701a40318c1b079a304a6f1c5150aa5204e00980051025362e034806500c630cc1e68c2a9b0b01a40318c57079a313a608c3d51c4d228603488a1079e0f546e048a180d2018c60983c7182121264508848825b04bc096909a9a8f0f3c1ea8f929143228444a4d378db61e1c1da4be197c2025a698c025002e165c1d342fd8d060bf411649638c521aba4aec851127711ac42b48a1910a11ac4504909828620e2424c83910922422487d0c5043921c68058870921730bc09f8c169093033c065854909b6131c485893b0d3e1a7449582ff109224162929178909301a40338025002e0e8c69888491dba3b347628e9d12c616a4482890f126223fa424c06900ca050c4ae88489a6301a40318c53198232bc65383c91091242e06780cb0a92138c26d806900ca009400b81f103da1ae40b885270d5e24ac17f8d311b7206440c38621074e34dc7cf8e1b1a8a39d47cb803701b203d40d583cb02aa2414851890b234934de0318c8c9a6301940318c8d0282386a4b5c1431d6d24264b589089277033c240893a92d720e403180cf0d3e25ac6988481197d34c617f80691a62050c7708ecf07a22212698c06900ca390c71a8df307a2212264ec1410286364a4b5c0cb12d530b60318c9c92d70bfc0f845a592d63d1c7a085a51e9125ae4b58fe10b4e3f8a4b5c5a90b5a3faa484c92b1f5523be19f877b10452126484884903b223ba4b3c143028a35b24b1cec507ae3b724aece3307a239024a9c5310a660e8a4a7c93110a5252e06682a49287149c357493f8c523e24160493b80ca018c70d8c8d02863ad2498c06900ce15e42e8492b819e12023c6c6e10f1a0f3c1da800700e524a6138907e8d831b0410c49258cc6199c10649218a4e068248ec27904311f6623887d90f4d245e81983c4922711641e248df9d320f3c74e48dd81a607c246cc41511ab0dd41fa48d386ca0d9c1fa8415194d2336078817902a9232613980dd218513ee27d8332918b081c11048938146402c053487d89d6055a43bc05d035e1bea43ac34b062d0e0624c83810cd121be29283e9091921b6449863690d735ec87f47af8f5e1dd2434c19d0aee03f4199486783ca20aa432c067044600a406b48638ff21f442c74845891e21063448668905714b42b84807836a46323d9c3290f651f4e1f7842e8f67187c04984098fe21e84204477f8566048416244ef8a1a14e427742678c56028413340ab80a602aa3a4c08f011a34da3a2c10f058d1c9e147864a8c9317c411643a998c63c8c1e58f2484af0134044808d04ad08b635c86a0809b220411684dd045a2264026885f119a21dc1d483df8a561aec8bc43a9811e0224046808b124a024c0a683a90e4e253a1d4c961124a031c0628089005600648f9893b07520ce41c78d46845b0134116885f07be19248f9894f119a022404587451a6221da3a2c9250112022c0498727829e33ea324c0c9011e0224297862323c90f7e026822d119a0c844ae887d055624ec337851507be19244b58619011e0234311860f0ae61604804867d12cd1926047808b090a121c5fe894e87bf032423f83de89db166c33282c087bf217c026822d12ba25ac492893b011e00ac00c808d08d205344b083a9071e3e5a129c4670c9108b635c885f018e031419c82a106b90616047808b0a4e141208ac1a50e89044633382c2809b217c8ef808f108221143bf804d10ca2374129811103de2362088c8d50a3a237c41583210cd6022403f808d0116053c35387f30e4e1edc63a84ed11a6024c1ef8cf719ce06140c1822d022a044485b880689db14ac3d942538d7647cc29488d9029e02240458cfb012645e4469404d90be2104422877f009a47cc27687d304a6421c49f42538cd60224046808b0a26053c15583211cba33ec12987488fa72104422877f009a13b415583210cd6184c3e9851323cd)))) (q (q (q (ReplayFast.packedGroup 6 0x2222788c92b0ac63b3a785c6af0d3a138276dd13f0d3a0db2767cc0b05b538d62b5892a9be7009400b83a306da15b434c84e09bb303e429b806900ca0b046e3c6670cc2135a6dcc0cd01961aec19b4c9d81c609c43ca878b0db6000c0384c81859641ca636c1fb20fd317e13a90c89817033c60546d98db243fa618c52b07451d563988754985b095483d4c0f84e207dc12a908101320ecc375873b0431302e20d847c81f3302c07c85630b2715a4067917908f90db625c8df281f303e4605836d00ce01940318059004a005c6078593197e31b461883c7086e32a425c83a3122236e462f86bb0ada07dc6168c55034e03a44a58c8104e2085c39e873b2076430c00481368b270db460580f9181e32742ac855d0b260f1c0318025002e37646e38c869be724446dc4dd980c61abc4888cab1b9f1a7c496c6210bed244625c8dd48b27303c07c806306da302c6468c9d19821a7c2ae85590d5e0afc26384bf0b2523fe47f8911071624b264ec063004a005c1e683c9194e32fc25c83a31baa15746dc4c0f81f2302c1b6806900c6009400b8caf1962157460783d31b8e328a607c06301f201a465884bf01f2018c0348cb3181632c4607836c9833143c8fa4c0f80c601a4644869f0aba156426386af057e164e33485930bed03e6605836d01f2303c26c83cb07aa033c03480651832156c2b585630ad238d47678143109a1abc1c6847d0c4e214a60cc06900ca008c00b8fdd1c66157c0948ecd02e203840a181a7193a3c22607c36d181603e460c855b0abe15746e78559181e1364070806900ca008c00b812902e21abc6ea8ddd079e389c6ec8efe9bbb03840328e2b1e0637660d38c9c9bab009400b83a70c4e0e8a6e7c069004a005c6e38d309b3f3ad41e78eb09a633b0c1e78ec4983301a401280171a62367c1e78c191b52371e25c83a71ade0e8a6d4cfd50ad63b1a60cc56d0ad230626cfc069004a005c7e68ecf09720e9c1d1856d1adf189c6dc4d31981e01a40328023002e03846988fcd1c6a12e40d3812902e232747854d31981e0f3c1e88d310ac615a426c8d6e9b273edc7868f749adf033c6b78fd91f321a7c3578d7f88fa35f631385f69adf009400b83a7236a0e8a698c0e100ca008c00b8fd51c7e12e40d381291e2205c464ec7072259303e0348065004a008c00b8c0f09720e9c1d181290c4e402c2b685690aba30640a18e35079e38fa60ccedb079e3b3a607c06900ca303c1e78fcd1c4e157c8044c0f981e3f54715855f02863b12607c55b0ad638b40a18ec6981b039c07b495b8d1a43c43fb491980d2018c4ad8c0d1966033c2408957195e119c48c86270b5d30362f4895686db0db4605c0f911290db61b6806900c6304c6e780651ad2157c2d9c9091b190db6067836d079e0f442d98ddb1bba2f1e2ad84808b6703e444a836d07960f3c2d9494f819e11f22d9c06700ca0164012801709b216cc6ec8da91ade371c2b58569224634c46c98c9d0816367c070912d104a07bc6ea803b03ee1b74721836b1afe03d436145b389b2019401280170a86156c6b68dc51a620e8c2af855d1b3a390c6c88d7d01c2259c07a912d06df4244402436d86da1374424436d80c6306407c8063097e131c1b684d90ab2156c2ae894e86db018c606895b1256305c6f98437079a0dbc2d9919310620db44aa45b38196018c07480eb180a456c605436f80ca018c60180cb034e303c74e8c0486db018c60681ff00ce30240328c03178e0164165836d183a0aa42d941ff80c6019c60480cd04e2303c88f8c0a83fb07fc0fe86cc86db430c86083bd00220dbc1b690df059a412a165c5ad04f2430c86083bd00220dbc1b690df059a0b2c825c68d0d9a1fda4a7cc17114237cc69886ae91131b5434640f980c6152c439888901f21f264958c1681f3152c4448873019e01a403180f9090232ba389c3c9194d03e6439888901f2033c031848118b9052642d905920da43fc33888550baa179c4a740f9911221cc07c85550f921c4c0a4883881f32224067848101f13fc62bc859a9b73008c00b8827a01604a2096c5ad0c7a330a07cc06310e632fc424913f194e0d9c02483c9198203e40968c7f0b5616be2fb85f50af2167a2d5c0cd0bee18a4150412d80ca018c61781a700ce31ac0fb8bcb01ce36e407b40f980c60204041882517fe30fc0e7818d104d03de1388059223a1bec49486c3211216bc2d580f701f2085c366812d0fee1a3442d4db980ce018c635827100ca30bc06780cb00b202ec1d9843d043232dc39c86c301ea3a8461f488990e621240328db9111244fc7f8904b0796421c49589091c55421e424913f210d355606580671d8a3cdc72581ed06aa3552843c0cf019a032c03384811d8a3cdc80f8e4b03da35560c88f73067605c48498d54a097033c06680cb00d2019c82584811e7e3b3480f8e4b03da06447bd833b02e2424c6ac504b819e01a40328481121238ca7f8c8731fe20f2c067806909023c227f8c889109244fc43980cf09023c0a49ac5750b1d222643980cf111224d41e88fab8902376a49ac873019e01a449a488990e6033c0348889126b12046e6488990e621241e5892b1b8a24d444485f69c97032c0f848898baa21241cc88a7111243fc28b904a926b212449a4db990e6033c72584811b71392e439884900d2138425c8db59256) (ReplayFast.packedGroup 6 0x24ac1b6463180d236d22d8c1ff07a20f3c1e580f900da033c03485b10c6224ec240844309151efe4958dc48c6303e403683cb079e0f440ff85b10886033c24584811b8a01b41e583cf07a2033c07c844303fe16c424584811fae14dc31890ba891706bc2a584dd09b2216c42690ff0ff21eb4254848b090e1cce09987158a821f1438846319f3201a403380650d0a135c2e884b10d3e18c436a885a8b6314dc06780651c2a38ac6b38e2f0d3e216c24090ff0ad21fe43d685b109b218c642682bf1f321a1425484850cd116c62f684d91add11be0a1856b1d5d07fe1e783cb00da07fc067847d1b8907fe07c81ff07a20f3c1e5844300da019c032894f1f2e38ac5f68f370d3e06bc07b821506db3554781421580b203840a188251902216a07bc3cf079601b40328e2b00ce3cdc01180170a96136409481711e0607dc07b8ec50286377207bc0f9079e0f2c03680651c5606bc7cb869f00ce3cdc5f68443019a061c0c8901f1cfe2f247b9808301ee0ec449441ff87a20f3c1e5806d019e11f47eb406d81f214dc0348065004a005c03683a3095e135c330814789720b12036cdd903fe12e400b8025074e244407c85371f32166c34f913f0b620e141b68df3042601b47b8821d1112051c10a421d80ca018c0d481af183d051e0a381ff097237640118017004a0e9c48880f90a6e3e642cd85d50d3e44fc1b6821300da1aec09485331d9e37cc2d8806900ce087434285d30c5a41cc031896911fa11bc0ea8c52843b087406780cd00c618f438a85ad0c611c5666180e918b10876033806318d603a462242158d76110c02c821521864304857873b043a17d2318c96521fa24ca10ec06700ca018c2d183bd0602004400982c9026e087461142158d76175415f806900ce08546dc86890cd217d424285d30c5a3ff44b488fd12720a4425487b10f6a1b4c3bd864b0d460cfa10ac94b019e0334033806500c618c431e868522e9051e07c85b1088607fc48884b9002e376401283a70a6e3e642cd869f227e17541b686bb1296084c0368f710a960e1406780cd00d201940318059128e249c4a690ff0ff21ffc40087ad0f261c5425483db028e121423781af09ae150434286890f8218f46dc86310df1084e41a882d0ce61a447b8882e80db16c41e78dd903fe008c25c8017004a0e9c48880f90a6e3e642cd869f227e0db435d894b025214cc767854b02e2162c221838500ce019402c821501c206a43df806d0286381c7088dfb04e207dc861873304251efe0d4888903ba138c39487bf0a81085607c85b107ee07fc25c8023002e37640948171004a0e9c48885371f32166c34f913f0a9637cc2998ecf06da1aec4a58215079e110c034806700ca37c45ef88df1a2e3a9c0d7841501ee0dac7694215879e110c034806700ca0164040803701b2025c37386ed0e5e08546f888df1d4e3a442d9c1af181d0856033806500b206a40ee87950286381c1388e1083ff03e42d881ff042a14ac2d9888d07a23b3c6ed488d87ee110c033806300b2305c6048c1b081616a460a880d06d61e243edc79707c516ce07c85b11bb207fc10a8443070a018c2ea869f0b66305c44683db083a15ac3c98bef180a1ffc06d90ff12d21f6c60345b39bb21a7c07c85b103fe08542d981af0a56110c03387c9128a300c20e84151b4e2f4c6d88dd3010e0dac07b4c0380ce016466f8ccf19a6102c2b58cdd1996021c0a18c9c928b0fdc29585b3035e1a7c3e48945081615ac06c8037035e019c02c85f50b46300c41c81431b06303c6c04c0380b2361c6d78d97028620348b2912c928b25146d847c98b5630722d9c52b00ca3b3c6b6421583fe03e42d884431bb2019c03285b307a21f2434f892b1ada369c5e981af1806337c2118415084a374c1b58c1d1b62021c07bc27101c60f4402c8c9d218601b486080f7077a003c10a90de980724ac34f83f7128a36c42d58c03183b39844a54c03896a40c24a2c0d9006e019c6d38059181e36723e4c0cf1f5516ce03187c883ff03e42d884431bb2018c1e783cd183616cc1cc81ff0a9640c20ffc063111a301c1cc81ff00ca300c0d783f700b2251436580df01d22fbc6028423206215b47f146cb8d9611d24a2c46f0fb52236040808717de105460a47db80c6019c60481f703fe019460181af20fe033c06680630b4618bc31e8c1c8b6716c41e78dd9079a018c8748c1a8b63376407c80cb00d2018c01280171e2216c46e68c1307b237442d9854b0a9e11ac2328d8d03e240c41ac84b51fc63d222d9c06900c6304c1ec8dd1111a1a7c0328d69035e10e407280671b4601642d987db21861ccc2fb858b1b3200ec0fb82128b6701a40318c1300ca35a42d984e300d2018c609888d00ca35a40d7843901ca01644a28d798dfa1f142a0494580d2005c04080870106336c6e58d7903121054052488d80ce01a46d182711b5a36ec1a4894a8fb7033c0348081010e336c46c8dca8b633764012801709720e8c76d8f711bb212e400b8025074e244407c8537074601a41b6869d1f32166c2ea838500ca22344a3894d124e19cc34687f90ffe1eb43ed84a9090a195c26b8685128a18bc2d846d58daa43fa7ccc06900ca198c32e84d6911b3764012801709720e8c1b6869d114e12e4339869111193dd631791c69113213442d8857109e143c25686730bd2)) (q (ReplayFast.packedGroup 6 0x5c6898e571ce2378473e80a5034e108c20a84251d06307404384351cd24684138907885b7033c16d84808a8b445c8d042db85b6122e2b1885685b708740248145021e15dc41b80cb02e2008c0348049043a151468981690a4205fc6a082db181635441eb8d5b0ab61a7c245454582e2005c052852b10ad08760348063009201946448c2b01de0874627813f034e04cc857872d0d96151465785631066036c41648338ac6152c031806900ca30ac0d3813f03ba05fc416c85717f515162a5806300d2019461581a701de04fc09990af0e5a1c443e280cb0046005c07481dd02e205fc0b98bfb1876029405181690a8a18ac27186af0aba32c421c85408d97018c034806518560124644821d189e069c077813f026642bc396892b195e03a438781dd02e205fc3658bfa8e1f153c43946cb81d2018c03480651856069c077813f02661c3c3ac903b00ce319c02c8017014609144168c730d96096c235846118f620c413886f8905b03a4031806900ca30ac0d380ef027e04cc857872d0e1243340338c670196008c042827503f61e2c117845f060607740b3817318751b2e00b80a3048a019c034806318ce096c63d827101ce0a5a165c17f01b6025a10ec21d1c96018c0348e98843b01a4031856b00ca30ac2af8cb1035e32bc21c856d01de08740f4852d019a13641658c3b01061b2c80f8c7b01d6437c64b82c90add1b2e031806900ce319c0668271203e31ea165c06300d232bc0b8806718ce033402c818917f61abc040803f01be37546518f83203e1b9c63d82710f290876034806301963a640f541d7804a005c2948c3080db05fc5e74049819e0124240806c825b138407cc52f01ef123c25e406d81ee01b4034806301f2322464383c7191903e603680f70b6220b402480f90a6e01a4033806500c6016434f812d09c20874258882f09ae1a1444481d7196a328c6338caf088e09e4074854f1062255448c862f12a20e2c36541d780da03dc41685b10d3e03e429b806900ca012427084b109ae1a14444812d105e08742ea806700c6110c38981d7078e153c6328cad0b5a25520ebc06700c601646358bcb198616b44aa885512ca20cc0eb82ca9113033c066863c905f01a403185fb989a314c1e38c4e8b6301a40318593194632bc1e98cb28b27084c65583c7198104b607b806d105a032c02481ed024a40c2024c0f700da03e406680cb00d2019403180590a9616c40248593105e04b46518c4f1856304c2b59187035e32bc859843917f6020402180df0802407c63d82710d964204322824b196a17ec639412d905e018c0968c4d0ad6461c10984dd125a32aa096c063025a15ac1e48c570d3e15a441786f18d5e14dc245412d86ce0f1c22180cf019a032c0318059105a1c4c62981af21662ffc80f8c7f0de21e441de85a302591bc6040827101ba1bf22c9c04901ee01b403480631912321c62483c70ad63232024c5b101ee01b407c806900c606a40248c89190e110c1e38367191a158c2c986f110ae2fda378c6f1019e018c02c80230102036c02186fd04ea11f46428c7107ee025c0b88175239230da2c9c06300d2322422180cf019a1e441de85a30b5a18f4649404981ee01b407c806900c620bc0248ca3111232cc44681c70a6e164c031806917f6328c2b88caf0d521aec20084311296248c478826b18f60a4c45a488d8d3e071c29b88570ae21aa42d748578ad2215c357488980c601a41e98593195d215e067842108f920d603480670d0a1742024c06d01ee03e429b81c7105e012435485710c46253a417c023002e158c294852d025220b2024c06d01ee018c357856904260124389c06500c630a41e38c2e84270f34389404981f214dc7cc806d01ee1abc2b484d90b3e1a740318213078e23fc5e580488427018c2d78caa809303e429b8f9900da03dc2d886af0ad220b4011801709b2167c09486bb0d3a110c0d480cf019a018c8128213084e386c0c682a31f8a20bc65388d318ba31fc0fb8049181920be1e385f7195520b603188a1182d122e35486ad091615c21b6c06500c630a41e383c9185e0db461945b181ee01b4034806700c6319c6318c65078e0f246358c6f06db158c2b4869f09161aba07bc5b101ee0db43dfc5690ac61aba1b6c92b01ef16c41b683d707aa03dc03680691f3e1efc7ef47c182861c1e38380708f7f1a7c2d745b18b620db41ea806d019e01a449d862308f916c61b683d707aa03dc03480651b9e38dc7ef8e3512123b42245c0cf1afd11be12a809886db03dc03680f900d201947c98dc11c4e06bc1b68fcb01ca10e41ec8fcf0d3e11bc2458ec30aca15b435787bf00d2019c79a85ab1ede09c42d8919304311efe03480671e6a07dc77f45b180d2019c79a827100b21cec84490c323a602047ac8d5104be41da245c0691f9610e40328e270286122a237c0691f960194713846f1a62153c0a1885088df01a406581f106963ec21b6c0cf090201a403680f700ca389c2b589091d8507fe2f4885681ef01b4034806507960f3c2d8836d01ee24ec2378e1481ef0db41e883cf079601b40ff8dc501ee3f5a0ffc36d0ad207fc29583d1079601b43df86af079601b41e8836d0ad616c40a18ec90d3e35f40ff47bf80ca38bc34f8d7d0d5d18c6138904086db16c41e783cb00da019431887bf06da050c4958e2a86db) (ReplayFast.packedGroup 6 0xf3c230804900c6075c00a856d0b6622d46008857084a07a40f048b58d3e1abc365c5970bed16ce2b681d700de0f341e78063004a005c1d285b30d9630022d9c01710ae029c0f4862903c1005601280172246018c1e78bf5082a019c6228d850d3e11742fb904f0029104e037804908c200fc2d9841309b212d40128017116a392c1ac83550d5e257446083a507ee43a406f83cd079e019c031805918de320c47f8c609183037c1e683cf00ce018c02c859718de32ec6418c6107f623fa45ac4b5079e009400b8d850d3e23041d285971169230622e904f1221104e024806f08c216cc25a8909082623041cc86af0d3a0d64488c3cf0bee3612460c4131212012403784610b6612d41e784db0d5e22d41acc3591c9522d604880631b0a1f24621826b188e095446084651169104e0128017082618841d24909809201bc23084d90b651b2e01286ca91ff07dc138846f181e1bac09790bc8b67037c01f8091079e019c0318059004a005c1d18dd507ee23fc2088f0b12221a7c4848c45188647042ae87c918aa16cc6234911879e3754012809111fe005c1d184111e163614484c56d238123fe6ea8025002e0e8c22e80cb11fe40ac29984e103da1a7c6c246bf8dce0dac35f48ff804a005c1d18dd5085923f636890fe802b009400b83a307ee10dc077806300b23144043836b188601140fb80150f360f8a478d19b0aad237e27e816891a70d2419b48a1819e033434f82a50b5612042b18e60911b069c077888d215e1cb40ee81df02fe0cec1528d3285b7152c0d380e1019a0b6c44690af20761cb437081df225a0cec1528ef0911b03cc6c94889809203bc40280e1007240ec370807090e71eb425248318aba1aba0bdc51902f61c22416c10f00c630d40cc88368e8b1f2c3bc46cb802e3fac1d244618e8a012216dc0cf23510a8e01280170846118210ec40b08f903ce0d7813280df033c034821d01e601bc1518d4722863e7a151c04900ca01a40378e17043a05040798e351f3e039415186db225a3be2151c06f043a01940348e1701e638d47cf80e505b6157c7d081af08721b2c2b68565105a3d8c1a782a30d5d20b603480671e4a01641388f4685b708740378069009203cc0328e17028238d47cf80e500ce3c9402c82db1f4206bc21c882d1ec609c48d08f470db520b603780f30d9603346a946cb80d23e1a16dc06900de03cc71a8f9f0a6e21cc44a406f8d96012410e80f305b600e4034810f00ca38d44168839028201bc70688311c3d215e065801703d607b40528565084a322a418c06500d2019c7018df703ee09c40658025002e0d2c41881eb059205c410b87390dd2025467581e10b2e20ce21283a4812b095404a4831819a032c1a58f19065d20b616d806900ce20b40a080ef104a20c41a58e4b0abe20cc1ec8f3f1ef63f748d081af1e0d20ce0a0806900ce01647a18fdf1efa3f8413880e5234206bc856483180d23efc03483d91f7920b603480651c660f6471b47078a6203da365c21d009203cc71a86cb0daf050441c434785260c941a346cb80d201946088e3288bf117c1ea83d71fbd117e7e583d91f9d0a8e0668025002e0a8c315862907490b6e066901e8493406424041e1a312392a079c049043a03cc0878ded107103ce024821d007201a4033806501c2051416d824908be1b2c05e80bf034e385c7018e331c1a0f541ec870f2342389c71b86db0dba1b84372869f213a422c398872f0f52078438384a10232003c07982170dae216a383c06500d2019c7018025002e0e8c1d38df707ee162c0fb847505260842365c21d00920514034806700ca1b2c79f8e331ef60dbe1b791a08d970874024814501c200e4387870688bf092410e80e1009200e403480650d961c3c22f8e17034e1f0222fc6cb0e1e08741ec83d508be0924024814501c200e441680ef034e423a387c54b0e1d20b60348065004a005c7138e370d3e254c3e446cb85b601a47cf894b06923ef222fc249043a01240a2883686df03bc1b7424985b60874024814501c2032c03480670046005c0b8817f02e6092479f8d591d0a028c0b382450606117c12d8f091ebe44b40fb82752299117e01180cb02ce0c0c03480671e7e3dec41991a10db63ef487691c922823d7a124c04902fe05c410e814501c201a4033806500b2005c1ea83d90d96092470b8e0319d6389c71b80a50146108c34f8415048a1f247188e0d1066021c21a91a10db61b8c3ca875903920a52124c02302e2032c024821d07aa0f64365816702d205fc0a2806900ce005c07781a704923c946918f351e86029420a845f06263cc222fc06900ce3cf4043882d0d3e1f2478e8f1704de465a124c049019605c4011821d07aa0f64365816902e605fc0a2806908be2f346a08d511ab61a7c41687c91a6a35248e482491a5120b601280170a4a118625a83a288bf032c0118169043a01240878017014a028c315845f058e149460e445f88be20cc00b80a5014618ac065802302d214941ea8069082a13f47b78fcd0d5e1ff42a78439059220b47d88db91061117e4198017014a028c31580cb004605a4292816700d21abc42b882d0872117c21a84611fb615744ab4857810a021c7ae83131f7520ce034802304e209d47b491c91e9920b60d3814501c200e402c90a48d9705cc0b8814501c201a4033806500b2))) (q (q (ReplayFast.packedGroup 6 0x16423d80cd1be239041d183a506b212d47f54059819e12041e583cf012a016403280cd1be210941ac86ae812b032c0328533012a07b46f8409580ca38d420c8dea80b3033c24083d1079e019406580671c0e37c47208cef1c9607b434f87c91bf60cec0b890931c2101260368065002a1184037804900ce046c01c83cb079e0f440a2809507ee05f402c892b1c0e3904677869f0f920b2c2a28e1080b30fdc032806700b21ab435585251c86075c20c840d1c0238bc6748ddf1c522284040843d0c62382a0ebc3f700ce01940668e0719de37942088081059603c471c86bf1bf505f604a817d0546107c066417d819e12041fb814501c20f3c03280cf0196019c02c80cd1c0e109420a8c1d1c723844043843d06d609c48d086db0efa1e541f081a909c6152471f4095828a03841e883cf007201940678067004a005c23d80cd1c0e39041d183a50d3e12d42c587c91bf638440fb912d0dba1ba43988095042205f4677411b80c60054032806d125630bc3878894812b05fc04a406d802a01bc024811b03ae0f2c01c85630ab615a42b5854b00ca033c357848b181637ac7168ce901c205140d4915f00d9075e08d801508c201bc3df8c0b06d9046e0328063002a118403780cd023630bc6c5869f0d9601240378461002a033408d806500c630bc6c5869f03ae043c35786bb02f70c040a4c2ad0589046e0378015019a01942308049021e00e41e783d11c82046c6f889671071046e34f806500ce381c0eb8025002e15b46fd81f70f92384407182710d5e165c1d285ed07ee10942d18cef04321cfc23740cd80ca1c4c1e583cf1c5500560378069002a046c1e583cf019a05240bd8d310abe36a40d781fe82f70524230806f02360f2c1e783d1002a03347eb869f00ce3cdc0248141034e0dbc0ff8f731faa16ac2ac883082931184037811b07960f3c1e88015019a3f5c34f8049028200e40a488010f9622240bd40cd9c6a033c066848083fb14bc25e40cd8092046c0a0882500de0f441e5801501de118406680670a96156c0fe81a701c207fc79c836f05b622320ffc54b0092046c0a0806f07a20f2c077844301e6136438884dd109a1f1442d85410b6643fa0fec06700b23b1c74b8ec9035e110c4508c9d1d45046e00a804908c201bc031811b027e07fc0fe83b308ba15ac2b4855b0ac608521d9c04900de118400a811b027e07f441785650ada1abc0378049023604fc00a85b108c207fc49643b18312029210acc55189a0f24378821483ff018c34f859308ba38d410a83c9189907f608780cf019607f4270848f097a14c429781ed08f620ba08dc01508c201bc024811b03fe07f427041ff821e032c0318023002e123c25e85310a5e148c0f6883702d2029461a41fd80c61a7c49585928237046c26e885a823700540ff804901de01bc26c884d21fe1fe43d6811b078e10dc0f0854b00c6213c2a18ca9035e1cca08dc1ff21fe1ffc3c987f700921364426866b104a03bc037806700c601641ed8367008e0e24251838d1096214c313867302361efc635411b9fee07f4364903b01e61ad200ac0490dae118408d869f0baa00541c283db0f261ffc87f88a683c3143c24384a482f703bc42884e10aaa12842ab817b01e5046e00a846100de012408d81e102820ec403183b30826302c62984d900c6392c1a58c9a8767033c03183b306b21204629441382820ec425a86ae8763018c0128017074e0e8c6ea8413076215e441a44138d3a13841d9c5690ada314a1d8c06700c608541d885a918d638d462243b19266044c438421580c6330471a8c5683c3078426d846103c21a5c08d8015070a01a4032884d09ba214442485150a6e135c24284a50f5a1f1c2ab41e1904a046c00a8385009203bc0378025002e216c33581e1074e0e8c270841320b21ffc3fb8793042a24c442a83b1076617841ed8039095e06bc36c44af8a96019c02c81330e121c443e286c3095e38d4205855b1d3e3b8476b81fd09ce1502257c06900ce01947a28edd03fa157c24284d6842b216c0f084e11baa075c08d80150d0a21542f087bf0d5e15b476e41e18236005402480ef00d2019425a84af09b221440a487f910021d943e585550aae14dc0d780f30d4a146428684d70e1220dc42786890e32247c421815521ee211a08dc015070a0124077810f027e069c0f0854b0ce2138442d814909421ffc09987930e12422c10a8efb10a6179c1ed8039023508560f08049027e19c40a488010f961ffc3c9885b0cd6152c0d38015070a01bc067806708f6212c28b85510a6e110c7cc883510aa17841ed82151e8919c60f0854b009204fc0e3846100d2019401280170d2e1a74424853709b6135c1d18dd5092e390c35782a3111220b20f0c049027e214426e8049027e21440d3838501de01bc012801710b613641d3884d02661c443e2841303c2416422185410b671fe4287848710e5104e3388675126221520f0c049027e216c08ecff920b100560248015027e20e200ac06f079a0f3c02480ef08c2043c0318413002a07846c28bf50d3e1384250811d1df617da08ec06300ce31140128017074a029c052858b048a05c4621804503ee084439a8705023907860658063004a005c72581ed06b207841d183a5096a1abc2cb8629014e30020f0c34b00c614cc357842517f10056209806f079a) (ReplayFast.packedGroup 6 0x345e68d8f4b1a4e09547744ca7811e329a689c1c3063133be29c8a7099d714dc7e24c2582be3092420c497108133a613d82810c15330e13d8242996b456416246c380861b0a658c2af058532b60dd8332994f0dd401947ed81de04ca358c50d0d6113a63b287ed09d20c2a650c66b1175327618f834099270ab44204c7f98fe3dcc1e58f7a9913367c6244c8182b6140a639c687099e19a2638c03900e531be1b98c5485eb0bd4083866898d70f341ec8c8898cf1a244044c658b3619942be857f058a317608f803298ab0ac4159803298630e5c61844cf856e3152261c4cf098619a262cc497185d315615c803298a3113423d4885802a22125e5c673179530c60928c44926730c44994c47863e1ad4889830c988b1dfc16282b10065310e18f87d29877049416341d78a6e075a0bdc17b058d30de02a83a3055a446261ac52d0d6d03fe07f81010cd130c60db819a867b14cc19e4c2f8a4e1402614c69f1f2d307e2338c1e984b127c2814c1f8c2e3e9a2aac57b0c4a08ec3058c1f184a0584293855506360a340e18f32984b309460f857b0c4a08ec305916904cd30962bd86250476182c307845507ea0dd42cf4c238c4a30862968c8a983f08ec1578cb905820d2404a4c1d8d0a173a60bc1610a0d046e12a811a982b179c2f18a9a98170e3c6054c118a861782607c3010581303617f835e98170e345c2447988f2035a604c6850cd207fe2c181fe980f249c0194c0582c20c62601c3930979300628a8aac97ff05842f0854712b92fee3a687728f731ee482f46d18bc60a4c3684bf98efa1b9a5fbc0eb0c8a09cc83d4bf5860240d25e9c2fb17a52fc6551851115712fb60a5819a97bf435435a4bd3824a0b0a3bbc777067d100e2338402979f0a2c4624bcd8f5e12b25e5cffb20b11dde3698776979307c45ddc0d308fd2ece1498a809757043c3484a2d85262a0a512c4990cd1288e29c811d8ce60472510c66b064a22ea3f3c2930fcd26ce17d9066934307646f1496982460b124b2c2dd062d257618e8fc10631256e149864a92af1aa41b1495588ba14dc2a84953803a00c41d149518af244da36acb790a2e2e22278c48709e112a636a84a8929f022404780c923c900860458021128d253615e8316929706d40cd494786320c6c04682bc928b022c046831a857b0aec15e80329277021c8cb49398afe0832499c1f10335046608c908d03b923be47786b2926346c487f492d91de20da27ac14b09e9060628c81809257187401249278d0e1614334492380a2028a48ec6630cbe247248fc2b51089247610f85d29233440482c491180aa0e92484c66b23f523fe342866891bf41841a048c19182145c28c8a269193147c4e448c19776147c51b46d18da21a32448c61d0f991f5e44887d6916b186c1c7880a914f121c40548a1871e3d9244ac6810cd1215e0b48857063522362d0859b073a383a405c66f1f01158e2938562880f024c40587a3080d2226444888d1442145c516488d8a32147c5d948898a36145428e8a2490fb074c88d4873851e0992438c14b1f8921a624f81650a05218e34285cc90b74434411485782d23c7a42ac4490901214e33f85d290a3074c0e689b2909f053c50c484d8bc6179c50e478d8f1a2832425c0d3066d2126142884783760cd23ddc6150f75210e0a5819c9073126401948378cf61aca41ac14b033d20ce29987f910021eb43e58daa906318bc2ee9072905f06e40818168904b178c32547bb8bc622ea358c7bb104919e633c862f0d6120b633f85cc904b121c277480d80660af4404c49b0cd11fbe08986908fbf03440f847d9a09243fa3e9cd7b1fe51f261ce859e8f8b06c406b47c183a623c23d9c27b05491e4e3fc868c8f1b073c4d0418183a6060239fc0eb20f51cd607087c08e6703943ec471b8a5a21a2389c51f0f651c3e33d90f8804b1764012470581ca1e32380c08111911bc60d787de876711741d942118646084204ac625012911be020846e84270f4410946d7835a21f2365c5250fa51b262ec8baa8d87037c7c144f38a1a13ca360c61719411afe06f8e048d2f01844064671806e20222b7c5270add13fe29184fe819b06f4066464d837a237a165c03f059518c62998e1a8bdb070c87a45e18a4e247a182c103060916ce06c87ee8b63188472942db837a0b6a183c1bd060d16ae14187008b2716b420f456f82c214122b1c1610aab140c333831c8a8b116c14380d68a8307a441544ff82c20a8a27dc6150b1d139e2bd86210b3512be32691ad21fd128e071841e89170d2c2b74461855e0c6220fc8130d81104e22d81c30a911046872831f0646281a1edc50f0a3a146c511436d8bca0db21d9c3cf08bd0dbe54b836d8bd22b3a1acc38f071a2a3a08dc03702350b6e08584fa854712442814215837a3f0a108c51320d507fe2c2803283af19cc4ad417d863a0ce20b5c5b91225046e06c919f00e1033e08584ff066503362298ea08197188c2c383ed0c11025611d826480df1c6c0ab406d80a6028a031c367086e05ac37590c1076901660f68c8b03d5012630d858e804b19d42ba88630d19005e2d6891c802b0194031801508c201bc0658067004a005c036804900b2308c60f8e3506b2392c0f680cd185e0cec1aa81711b16309481884b518421abc849859710662fc202cc065019e009400b83cf07a2)) (q (ReplayFast.packedGroup 6 0x3ce466980eb007601d436d8787052e333c78f8f42852f3ce466980eb007601d437187590db61e1c1dd85a3052e3d0e67284551b3e337214bccd301d609cc32291d9052e091c66843bba292337422a83bb19c93d061a48cd4840b08141624f3f854a0d5466a4f3d81ca01d279cc3cf078e2fbc8388cd89e6f091c14b4f3585c633521ddc3cf088a0eea799c2dd19a931b60428c6c9e63004c00b4f1f81d609e41e7859298d3190c2d382711e3e002c6344f1f84e2017c4364c698c6e086663482189e3b3c5c66a417d851a05f278bcf171996122c66b4f17834a0c146644f118b5a0d9c22283bc9e1f157c26b4acb8c5216ba45fcacb117d3c2e26584c10cd13c2626884d5040d32062938c809e0f40ec09947c1864e1f02781c31d03760c5a77fc61f0f993bae7788eea82fb1994301817c9df3145428c89c49de33bc40ec81cf137d3bc654281cd13913bae4c5898103a625b2774c10902cd3b86193831f13e93b6e57d851d13b13b5e192832713b13b4e1e783c719553b3e00e8031074d23fe24788fe9d8f1dec88a4e4988d2155a17ec8af05f9319e3138c66894f121c08984a698cf14bc1cc8c6691371dec64e42fd9136392417e4ec58c56402a750c6610cca17324b0c615115e258268bc619236533ce75681431c2522060a08db288bf17541e8845e85fb22ac17e86830baa0bec67986a085fb0bf41b8888085fb031c17e80c506060cbc1528d1710f50bf62ea82fd1d4135d606380c51ae93a8e313894e9d430dc412b47c18a321f0268bc089011a345a6bac3710669032606480c7011e02346ba4e9f82ea0772718c4b9074d0dc6046808b06e11a5e34b91630dad2236313888c96b7198416045998c4e16625abc5791c6127e628f87cc929b2534289850f13f125364fd851d16ad251e4a38b5b0a3227ea4a3c5130a1a27f20b2c165046e25320b2c03302ca251a74cc629073e167a74bc23b1d23029413448258c2a2092742c6150d1d3a0e07780f29cfb080c721413581de04d2738d1651b3d39a6224847c9cbb09c410c47818f0e1e0272bc41d17d10b5607282d49ab719dc6ad4df381d637ca729c68705ed390e2fb8c1c9c7f19ec19188169c73189471bc5810c1521ce18f8fef067e08ac4394e35863e4032719c289044208141604e318406174a5fec289118908565fe82150a0138b67b2879285d319a42e9820705d138ae11b831c9c53007478742e985120ba41104e27864a0cfa70fc74305620b02689c6291fe11d56314859a899f133c019456f87de15ba14ac1bd1a25083e071826f03f200ec12382950eaa083a70dc5391e81046607781a70231383615583089597386c5658e0c8e631ce4398820e8b43189c2d04e1d8a6212f270dc17f1c19164e22285929c2f036403a4e15a0c63fba708c38b0091383e337851d0f990936126863c9c1b343c0b98cfa959705e472346c98d922b3c56a85d715a51b263648acd0bba2b2a705c0f5026508f631d823d0c15090e10482429c0f18946454e0588a613f446a4e0383760c4c03b4735834e1cd23abc7570529380601b80729bf7186430a8b009bef034c23e4ded803637b267bc085010633da6f9c27322e537b601783a497ef10ec12a8bf68263069c6f59111026137ae09f8cd49bcb0214137824720f9378e0ba8041012d378650b853914290a0e2bc85eb0b35080e10182830441377e006801320fd36363108d8c9bbb1aa41324dd987de2ff26eac28b044d374e08984ac9ba3160c1e085d09b9f04948334dcd860a135a6e5c45307e9371619383409b83188c8504bd3855a2f4a6ddc3f30a0136e617c90669b6b0c8c3e648bb8cd60c8c28f88ba9b630be43774daf881e11fa478c1cf064623c2251c2710945207633d881d20bd36b607591669b5706d484c4da9831a05a26d3c05b228921ee046808904c621ea6d1c03901e205cc07081551aaa01ca6cfc43d06d60ed26cec0f1034a0552105c243041618226ccc3530d5d365e0d781369b27112420780a5003e0fd26c6c57b0c150a8e29182a29b17038c03a4d878b023572647c5170f9925ae70e896b191d36167c885ad1f0d360e1ee860883b703840ed90e300e536061e58fd69233145448c4d7f828204fc62b4d7da2a601d2168c2ab05a135763128d5c83030c9c0c04705886e1c1239ec13f0e790cf6050833c982f149c60b45418d7615023e4c62b0f9135ee3138eea88df037423746cb8c461b2a360c5170d81348e2908d22984b149c612442b85760c5a214c42b0d5a10a210dc5ad23a242fc10d473d834e1fb216ac3d5007a01ca002c73d0dc201c400282188007050c38283cf20762014008800305a922460418e5c8d6b19b444845518aa242d435a4d6f853a035a6b6c5110fd535a602a90470251359e02a83a29ab735ec34647238a26121c08984a70e4608422a9c1d30a32154a6acc53920bd319e044808f085d197e21f84eb1ced133e2678c66821b197c330810c8043022c04680c5018e3ccc0104c2f8a4e30ba453c50f114d355638c86dc8b8f171c3344d5383d215da6a8c1c3066930be6178507091a06f406b46d58daa145428d8b7c9a93112423d4d478d0e1742618c39f186135060da81989a6b00cc0ae8946870712641c14a258d122892699c1871a5311840da895c9a4f0ab489e4d238a863f1268dc397092612f2404c6851011) (ReplayFast.packedGroup 6 0x6bc09b8cdb002633240858109026203b40168d970e221e4409c90df010a021c0068cd119ba0ef42d182290c0e0bb43344139805a126c2d182228013002417a8cd6801304e4669813719b6089467285ad1e96005c66381af026203b424d800921bd0bd609c8cd31e963e0c16488d319a9089609c8cd3002e331c0d78013199204c40768f8305020bd47bd90df044a0b246658cd7069e0cbc0ae81ea844b04e4669828105ea005c66381af026203b43c590df1bd60b247a08cd68273006c09c83e682fb16b408641399ee6005c66381af026e336c098810d0b5a16a46728ce31ef6005c6638131035e3354076878b21be050c1648ccb19ae0d2c72c410d8f1e377c1de4013821a004c6728023004e3e0c14082f501ae004c6728017198e06ac041813719b60174098843308aa113c37e8cdd19be1e441b58f390769043600b8f83029604340098ce50b6a04e41648cd7004e008c017801b005a05f42e341398b6a008c0138f830272334c7b982248b7b1c3467045b5820e004e2458ccf002e331c0d5813719b604c42d684450026170466b4013826e336c2458ccf0b5a03b401180271f0616d40098f711ee6035c66f8cd3089a112466b8cd519c233741a48e9b0d2d004e09b8cdb088a122c66785ad002e331c0d5808300ba04c437d86fd21121e4400945b5826e336c222848b199e16b400b8cc70356020c09882c920a2126e09b8cdb002e331c0768023004e3e0c7b880d719be11342248ce10de23372245c02d04f3335c1448f330441089600b8cc7010606ac076813121bd04e621980d6826f005c6638279026e126c6678cd519ae089409c85a3059204c47c185c10916234c669448b802e331c66a8cd71efe2fbc09c85a3026203b47b9848b0696332c0a18f070009122e09c85b50b7e171409882250b4604dc66b85c1059200bc00d8023004e00b47c1848a8b6b04c47b982250272168c66b85c119ca31a467181390b7a16d409b82c9005e006c0118027005a3e0c2e3c80d0671170613f828519a633447b98c6c893704dc164802d04420a2466b422580360f9c09c81370592005c663802f0036008c013802d1f0608940a18f6319aa332c67285c50b7e335c146834b091720341974225816602fc09c85a3002e331c09880ed026640ec0028ccf0b92089215cccd7231a334209cc02f078a04dc1648017198e04c4076801b0866115c228844b19c2337466f81af010e3dc466b8cd50f1601ec2458bef0286332a09bc017198e04c407681370866115c228844b19c2337466f81af010e3dc486f413780360f9c09c8cd30b82337c017849b078a005c66380ed098a33840d7813720760ae40a18f9885733dcc2d18017198e04c40028ccf057217240848ce51992111c44845c1921e3dc401783c50b46126c00b8cc7026203b40d7843921be020c0048cc9199e042415c4279835e243a09ccf4b027109d622b845119c213ac66e42259ec6339209cc023004e3e0c06b401784f2005c083cce5020b0a3466b401784f2005c7a58cd2802f041c082802d002e333c13a8cdb057204e41124275802e333c7b98f7f17de33540818cc9020a041c098802d05c609d411240179ee6132467084470b82017c0818cc9010604c486190c10df642242668cdb0b5a004e00980168b83040c1dbccc9035a0eda009c013077909e601380231f0609e406b43b78992338213cc27919ae3e0c7b88cdf00fa2fbc07180e119a6332c1a790da84f3335c13c8cd505be3c5a13cc43304f2333c02f81031992020c098801b0df6430c37e908921821e6c2e08ce5076e11442248cdb19be16b479887f507cd0ede0818cc9010604c42198279199e017c37e879b0b820eda1f3c07b17dd0ede66e8ce50866020c098805f0dfa1e6c86190c10df61f0c2d883e709d6338422b844d19b6337c2d6836b0c6e0edc23383e287cf10cc017801b07ce0f941b483f7074a33622e0c43308b2116c22a8cdb19c23374275881085eb008c0138f831ee2035c2278cde84f33cd413c42b98b86172c334427584ea339422285a301061a1433485b719c60f4478e86c6826304c47ae813104da09e6016822084eb17042e341319f06009c13681310046035a098c023199e249c66f827519a209c46698cd704f23394058826d01da3e0c22d8ce10dae0ce46d5833505920ae4665833b0692180c2a782f505de04c466346d784f2339422a8cdd08b2336c1b5845b19c209d46688cd7018203b41818313199213ac36b871f0f360f9a493c27919ca3e0c2278f42923b0adc48e89268a87150c1994f41851a3e0c4694ef399ae3d047794fb7898a336a7d5c7a908e13dc60728f709ef702140438f7b19a13e861e38c7c9f073e0c7b84f938886336c223843f19ca3e8466e4f8399ae06ec0da8ccb01c2070c67081bf198e45847c980f320761b847c14fa186f605aa7ccd14319953e4e0da81bf1996050c6634f83a25a333270ac31f1c293e062c086050b9d3dee3028cdc9ee7038c7b8c07d17dd3da6071912c9ec71114223890f19b53d7e16482209ebb335416e8cd69eb30f3c79e4f4d886a0da41f1490f898a3382004c0090016243a79bc64501d609b41448285199e33446668c5f20863cda494c08503f624a27a5c27f19ad3d260ef81431e8f04f46634f45879e156c66f4f4384e209d4669915519a10eee8608d9e852f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9c18f89fa84670a4c71342298a3a2852112c08f08a646fa011c0231a76347c1238d2e843b06c40f6421b8c5611f210bc397073e12ec62242078652187c20342058c52167a0fdc6611ac105f63128e3904ca18b43934157864a1ad20a8c6250476183a09cc1271e3104c61f7905c825f049c16241058d561aa4051842e81db199432e82f281830a348e2406f81fa36a2032c43901be0fec27581550e3e428c3cd86ed07c2001c04b402380463d441288ef4804709541258eec802b06ec6a040138c7a1154307400f87d6002631186f2800b0024002806519b5002600a8cd10046001466d806900260304667827100fa2fbc7b9805b1f060024861808719ba11440074009802a33440028cdb00d23e0c004800fa31a335a004c73b00fa2fbc02d80131ee6008c0608ccf04e2001466d845119ba021c88e871908ae33848e687530012337c22c8ce50c8a0a6419d80d5002a33447c18cd7066e37bc16483030626085c664800f04ea055a00ac00919be008c0028cdb00260304667827100fa2fbc7b9805b1f06021463690c30b46438400a8cd906e6244c1e28ce501aa37cc19d905b19ad005601e83d51e7900260028cdb089601a403e8bef002603046678f731f06041466b918d19a200242d1901519b200f400a879921c21cec03880ed1fe900560028cdb089600242d183c506ca01bc66e802322be0f8a004c06f19ba001466d844b1f0601a40828cd7231a33440608ccf03f6008c00982710012317c39c90cd0f2e08cc181847d07ee0f942718151002904160028cdb0896008c03480130182333c1388f731f06041463682b8820b004c0608ccf04e23dcc0378cdd010e01f45f7805b00461bf43cd800519b6112c2d19015078a33641b2803d099a429466381430262332a037ccd7000a336c225802300d2004c0608ccf1ee63e0c8c68cd11f52168c4948065899a131466381af19c1008e0028cdb00d23e0c7b18ce50046338421c843f19be337408290b080473edc002c023017e0012011c0091f06008c1648f47000a335c03e8bef00260304667827100de337c0328f73083e3e0c0d781a719c2332c66a8f451d3903b616480091f0604bc7a3402380de337c03e8bef00263dcc0608ccf04e20194076802319ca107c1e58cd904363374086c449043901962d68204800b0014032810d087a110c66e813919c104360378cdf0026030466782711ee604340be82058b52008c672413980de337c226807d17de3e0c858820507963d1409c420580de337c00980c1199e09c403e8bef1ee6164c6728023050e16a46688c5f0e8242743c886db0772001c6c5400580de337c00980c1199e09c403e8bef1ee6331c66a82050b46081c672802305fa03b42218ce1000a158466b8e6b0696392a103c0130182333c1388f73040d081600980c1199e09c47b9820519ca081e222817c840b331c0378cdf00260304667827100fa2fbc011844f0b520f4444e84a320723fb466e8ce1000a15843028cd118be427436d870b02733364205847a80df0eb400980c1199e09c403e8bef1ee63e0c78f806f079e10dc672841f0b460814668808d050e035c0328cc7040e20a409c4207840e335a102c0c1199e01f45f7801304e210dc7b983cf083e168c78f8ce5075a01bc66b828d040a081c663919101160eda103c1af0b7908160608ccf010a10dc03e8bef079e004c1388f730273016c37b413787b22a6a098c56b09060fdc1f1410b81aa0a92083c207044503b61e8841e8183081413c406f99b63334147807d052e2fba033c57b0b3d008e2278ce31f0601bc0118cd304e2338c66a806719963dcc227869f090217d42ad85a30b72338466d8f9303520432037cccf051616ec4324067889e450a013c37302d5008e227828108fa008c66a82a51cc218ac150402388fa14ac24040178c4a09aa00ac333199100360d491cc800b332c5f78005001a004e7798cd2800b004c7c18005050245aa009c00900520064015808f05fa3374671843d19b616e448b400d820a050c05980bf00123e0c0338069199e336c3fe843d002a0b2466b8cdd225e17b4370833b001a0ce4397916119920c0c7a4854b002d00166698cd719962fbc0028ccf020a156c00980cd19ba10f466d85c91e12088a009cf83020a4584664801706063ccc19c4005820a050c05980bf018200247c187fd19aa0b2466b85ed06720cec1a683030026458466480170a963d24386872f0b46001200bc0bf0826138c037880480270024188800d19ba10f466d80130826134426a84f70cd217e435740139aa61c3418387e4801b03346a9864c80133e0c0138023005e04dc66d8013199200242198445088610f421b8ce519c2337466f84fd07ea033408284788013008c0138f8300123384076800d205a3392006c00919c203b40068013199204dc66d8017198e006c011917719be041c665800307cd041e07681071e7e334a083c13719b6122c66785ad00123384076800d002e331c0988023004e04340d38ccb00fa203c5f78f1f19bd03b62458ccf026e336c076810519ca16b466b827f050a334c6688f3718be337c3a0879123a23c4466e901119b103b608380131992002467084fd19ba138c2458ccf026e336c2d69156801b008c0138f831ee2035c2268cde801300b40048ccf19ae0a247af8009199e335c1448017198e) (ReplayFast.packedGroup 6 0x2236442888c900f22144034e8f910a455261ec8851879079644281e49cd7221473540d7910a035a019c8850065125644284949d032e1430d8daf101535761758d5c9cef0c046584e598c3618545c14aeb9dae280c1948aea9c97187430a8b049067143c28d8b7a8faf0c7c1918a028f27147428d8a108ca7120482646518a3a145450b407780ee1412318c88501a637dc43343e9814214943fc88331eca12141c285010c620fa424044fb8bc61a941c784f50ca2194c3eb84fa8eef18ac85040498a360e3c3bb86510ca61f5c02444f58e221e4a19ec0a1067a067c1ee84f48453143c1144dc18a663702724c14f094e3a3c87b4e31969e178c5a94e2d8c5602841344e17965e178c5984e1196d6178c5b64e0b8a1e1eea701c6770d1d38060ec911a9beb043c83348b98e2222e26f9c321063e2baa6f5cfd91fa613ac7404de38c2e186c5d34ddf80a23c626eacce9053d374622d91828e1b188c1f781310c1a16043864dbb9c7615bc3318dba9b9322140b08f191c42048c6714dbb8a4a0fbc0988e030a0936be5c88c0b175136b64428cdb1b7600ca6d5c2eb0cd136a60e989a885d7221417547e387ba1f8a6d1c29314853676832855698bb22140918c5c9b2f0d9c1c844ed8c5213b26cac6151c1d363e31390029b171aec8654d818c2e12ba6afc1250e0d356e33d8bde9aab0d343574d4187963b3269dc5231e9d34de21b83b49a5f1b6c3c38c7c9a4f18943574d1f814218ac13547458e8a0d123bbc61b0eed34060d481dc99ef0abc6024111824a044470e4cf38cee1c7a672c5131b69175e18386631c7515d62ba85d70b1d338e3338cdb04820c7218dc23b1d960c6c33282b5038643d46ae46f589221bd218ac669062a090a1d9c3b3198236047ef4bcf8cca198433385d1179e3a82659c32106462762487c6090c1e0a1c12143b38766243c65942538c2e094a60ac3fb0b651f167648e8102e637221b7c08b0f890db61b68c1506de2b321b6cad506da2a7221dc43b088e11047f24ce1874e0e8c3138ff099bf02040438d0099bb0a4c4dc44cf944a133a66dc49f093a00ca66cc3272235335e56a8a5305262a3266ac43b0c8a11da606c57b181a192a669c42317d1334614780949193145c464402b805635540384ccf8c4a162411c860a910322046424545811a1512188c1bb06223ba2666c0d30901255682689551c75332e1ac8f9a9993147c28d8a12998f1604785492192420662640ccb120ce0cc2038c03901c205140384921924205ba137c08504de430a42dc85b1ee910b633086650b9d01b6216806d084d176e2ed85751c2131be1f78008841b08e42c4820c98db17d42734c69839e1c8a32cc22b06190c2e3b28771061619648004c5fa0aa13ca601c0df18051f0623587c0985f11541fa4c2d845638e2606c63b0de5301e06c8efc98070fec21a908090fb146443e46558fe6434c86e86550fb1098e152826297df076464e4be19b2a35fc6fa49fb93f63a9c3218ede93f7191c3208eaa93e72a9430a8aa893ab36cc756813f1c250b5e16b833092b713242448fc492a7052c75249298bc617a45a783231431059e0b38506924f04240b647af834a1eba48bc61912b51c4630d8710894f143c253474183b21d022cec1a50b39243e1e68ed291b3036c6f148d3887636b245dc43d1ced228621b8fa0913718ac82b489184b646ea432c52f180508f62c2823c907303647004829806e385a408c6851ba1203e2248dae805705cc6ce402180560082406c5231b1d1fd60c883ac876f061c1db47eb8c42357a3f2c08119ed05be0dc816e80c70f1c0314021803200823ecc31f0615101628b840489e3143c27847158e2a1fb23d7c0db1d3d1e6e0d58e0a8f1f014c1ba84150749037606e8c2c8f1306ec8c647778a2e0e3c71647538fb241ba3a0cc9d220e382239dc5171c911ce61988f8e8aa314e42a84731843e0832393c5730b1d1c7e8d8868c8e23146c450470b8556479a37dc3270fd51bde3d78c9c8cf30a4c2ee862f0cf2186483a46f199e6321236bc44f090101060fb825500821cc2363cc2f07e2035c2a38c808d2f19b43378b8a8c9b0fbc10a849f0252015402886ca8c97183c30482870c7917b604290ee8b97015471845c9848208322e3ce951bfe050c6314289840632e418e82890b8b06ec19b45c185f61bba033c6210cce019c25982c48b7b1a6435745bb8c42019a2dac1310cc637622d6c9091c120474401854d1135000e21b8002834f069c0ee45a98286069c803459d828a368a2c9c6b9181915862dd8dd48947128c4eb831f13a9128e192832113e501a60348c6e875719bc1d5416782ce05b40de850086b30d642518aa489ef037c01b8be12291135600e802d02511346016803112a622341d344a3a3aa0d641c48a968937048c08f81fe891701543ee435986b24752059c7890dba0ed4059807288f311241fa4445887e469a20fcf59086e34da203c19d00a2066a080c10110710f9e31290a087cb0ab46938c06877336dc102416981fa05a21dbc0fd036205a21d6c0510149085e35682171f120b121cdcc550cd10d96307826908aa2362183c6231ddd0bd66db859c85e7189411d826885db185c45d42b982463c6214cc1cd1ab50a5e62a82c48517414c2ce41fd873607f213cc1cd10d509d628f86170fd509c63bb864a848f)) (q (ReplayFast.packedGroup 6 0x1a9c3598f750a3618b45d68c6f17091b2e33d90f71c1a052c11586cb0a3616d45c246cb8c2a33ac86943e986da0fa419e82290d2e1b2c87f87f90eca1eec3888b25171e284c7068615106236d41158b8d199216040988b788e2343fc3fc87650ce613d438890f71c1a052c11587930b6a2e0a3c9d0730c5a43fc3fc8615106232847078a1b18de1e4a3ddc76517162cac50c90f71c1a383c0a5822b0b6a378a388cb2f1b2a27a2365cb4f16922d4c4fa86150a3a32821f4c36d07d116363168834894f146c65043e987d208a419e84a70d961c4429390ff0ff21fdc3b28ff70b1a1eec592458da1fe1fdc7fb87f90eca185465086730a4e13d428a858d0f7743dc82f814b19d51636594858d16451b2e5c58ba70f7620c430c9073174a3284316851b0b020c1c5bf44a787d208a419e84a70d961c465c78b2f0ce643fc27a87f917061c2e3b290f71c1a052c11585b48d9719cc87f907310621fe43fb88030c5a1d943ad877b0d9613d45928edf171a30b470646cb8ce620d42748e0d067e0b4414987e889d32cb46378b22894f2e9c5b390ff0f76200c1498ec687d308a45a78b4916a6219c58c867b09ea13a45a3433d867a0fa45aa8323143d0fa619e8711067a1b3411483e906460c845098a1d143219ec87f883109ea41cc36c87f9142218b429b87650a4a21c21f4c7d70d4a1a8c5a78b4916a627d427d832921fe2d1c56f87f91002226c7b287cb0d760e14365433d84520cf45aa8321160e0c7c5b685271c0e138219ec36d0452129c190852721fe1fe43b287bb067a241c5928b8f15f60aac41890730db21c2c5c6433da1fe1fe43398321063e1a9435184f51eca0e1419e86d90a6e24145b58b0517063b1431586bb07d22e82482c6d90a6e41cc31690ff0ff219cc27a87650642149c41888718bae0aac57c8b811c7208ac438830e906b2d846378b68867b392c19e8ad88f7743fc3fc87650a4e24345d38b2b16020aac41890730db22e94385c62d0a6e38e46678c25045636b4187809b024620d2253cb4f16922c6433b86a50d4643fc27a87f910022d1c7b287cb070a129c2c686cb969a194e352904d12aa194c331844f060d163635d890489d341cc418862d18de2d42253cdf3067b02843654229867a08a45aa8a1f06461c2a114c36d094e0cf411486970b1a19dc3dd82ab0d1e43fc3fc876521ee213c30a8b8f09d22e623ddcb4f1d0a2d4a253c33d094e1c46433892906462872253c33d0d9a19dc77484a719660c8c36c8a131432378427a86bb200a2842253c33d0d9a19dc34687f90f5a2d244fa8b4b094e2672366cb19064627a219ec36d0d2e1c4419e8b9117522ebc5988b55173619ec30a82ab090e143c3f986cd1fee43742b986b3061218b4115860b0c463a0219ec711067913a627486d88b1b2cbc5958ed71dd90cf634b8c230cee1a3419e8daf0cee1a343fc87650d2e43dc2c68b8f170e1c3c27287ba8b1b0aac33b868d0ff21d94184822b0d2e41cc387862d106613a45cc8831172e16048c244e98d1a1fe43d681e10a1e13a42c68ca09b5f2d245a98e0b16950cf63fc87710f5a2e2c5ca850f090e30640f08ca11066043c1c2833d1bf5308e34b8b2f16563b5c3dd47119dd21c445988b5517360c845838c231b5e206a611cd5918462e8a6d7cb91090e2ea435286a30f5a1dc47b28c19070a36bc087833c8e233ba487f87f71fee3aac3fc8ef30e222a4c19090ff0fee3fdc77a8afb1ab2308c5c44ef5a1fe1fe419087ad0d4a1a8c7b2848718320e1408783590fee3fdc3fc87710a660cf46ac86231de90cf6299833c9deb322c57f471196922d2c3888d59168e2d3431186bb20153bce3b887ad0d4a1a8c5928b19164e392c7b28321090e3064299838515b2043c19e4eab969e2cac5ca83211ab22c046118b9c909f213c5ca422984523aac509470b8d2e2e445d48baf16622d545cd8a1f045218543854eef965e2ce4776c61519413ba6198836d0bee3b861808f8e9dbf2e3c5b18afb05260cfa76bcb250a1e2c9a419c7fb0ff21a5c6f187cd10662e1c6b68b789c972c9459784fb164537ee7258dfb174d3b4e598886b16353aae28e8513170d18ee31c863b01ad1cd601d87349d4f19b48f44ea58a321a3a750c48f18112dee289851f16f539665d789ad05322cba5bec9e90a322ca259cc9e90a262c9a4d5c7d717522d9c50c89ab05322caa50bca170a3e14645be4a17942e145c50847d79dc21f5c59c4de39bc639645bf4d458342014c88247078fea475c3834d3f9a8a3a841fd83f91a7d3a867ca84011a8535166a28fa507fa3e5a656c0a7195a067274fc2af1ac13a765cf850d172d38c60df84d69be737cc59c832515bd219e7188b5484ab09545214631818a034406981bb036a18c4433842123dd252e0dd894a89ab13541624ce382d23c62442c88519c51516442854486df22141b74cdb910a336a267c885099d1b1e44286c68f1322143c442f5910a0bd214bc885052d0ee644283b8844b221411244d1910a1342080c8850201219e442886683ff22140ff4c09910a302224dc8850935085e4428216873722141cd43e5910a0f9274dc8852161030644280c082cb22140b24c73910a31ca6dbc8851b6d35be4428d6e9a6b221469a4c65910a3192653c885194d31564428c54986322146184c45910a311215ec8850579) (ReplayFast.packedGroup 6 0x2a7a2c6c58d155d194e2bf82288ca30c9419389e28947186c64743e989460fa4191832915b916d628f8bb48a47123c26b40fd8922148c0b380fd0a0d1646287851b1541163628a851b154513ee2488668892b125463944ab86560cb406b4229824e08a21f4c327094508fe6588a7884671a2c1b64229824200ca0f2c58111fd05f61938e0e80430db4010413989323022082c0fd0251008687f88010f961fe40be8dfb152e067c010866b020a2c1409c8b8f1d3e287419482330c4608a209cc67309ea2e0c3119003174214543478a231eca2e641c28652820b067c87f817d1bf62a5c09c81e507d208fc6508623213e3c6409384b9020a27041f78513152508fe3fc86a5047d129e1f6810487d32a5c0be90ff0ff2008409c86232006079411f865107d2284a0f2c19f004204e431190031d3e138209cc17d1bf6067c09c8ca1094e079450b44a782fa37ec09c8ca1033e43fc25389c10a3e2a3a253c2af1ac230444194139a1fe1fe40be8a970d4a08fc0cf8e9f09c2067c09c8a96847f290c17689c082730abc2fb90730c5a18bc26c81390b023c2c43142298f9a383c28c8b8f04522e82119cde313f22e0a0bec17d153508a635d909e82fb067c11d8a970c2a43fc3ff86d302fa067c54b90ff15321ffc369862f19a220920f2ce9f0da904e65c684fb17010086010819f02722d9c7088b6b0c2a280c0f28aeb1942147c2898b6521fe1fdc7fb90731eea163209cc36d033e008411490ff10061dec09c8a1d1b8a07344d64139a1fe200c3bd86d90a6e41cc31687fb0ff219ac30a862f047e1a94285833f0526129c1198869101a04e44ec851f07de2be209cc13906e23572119c23313b2144c57e42338466144c6c38b96894f1a9476d82331c1e2a4211fcd170df62764119cd87143508a65d38a19064e0db487f9073100618b4317877b174a0cfc6c382931601079687f87f71fee41cc7ba862d1b0e2da208cc13f023100860cf8021055e07940b084a683cb067c1578d6106da067c54b82290cee07945b28b63175639da0f2d0ff0fee3fdc01088370c5a07945cc8b8f0a1e13a46fd8a21160907963fb8ff7106e18b4401877b1eea07945cb8d8704662bf20f2c7f71fee3dd430a88370c5a1fe43b887ad004235640f28e030a1e2a420f2c2af0d4a0c942748afb15fe2c0c243852d0b021a142558669071e126457c86230012182c1ee83eb047e090463a81e518ba2fb2274c2af057213a2255c4ab058913a6765815d1ab9129e67b895d03863722114c19f165e2cac70b861504522c6c4f4832721fe32843ff8b390a3e1b4c2c88ad9122e18b431784e88453067c74f8228867b0abc5ff42299656385c597819f04522c9430a85b5094e0cf2114c19f165e2cac70b8615045216d658d832515b21646839862d0c5e361c596430b8646356429c814f0616206a272c1b503d90fa6328851917110bb619486b485330284299819c840f3fdc86e905f0a6e081c87b419f833e2a72118c8df0ec614dc103c14b0545067e1b68591033e29ac118820705320bb42728a1d21fe1b643fc85370eca43dc0a5814f07d1139630a86770d1a1b6434787f90a6e142c3b290f7029613941518a1516f614643118c8b17250bb65d38a1921fe1b6417687f90a6e2dfc24787651c76213c87b42998b22067c5358231040e26ac14c8a1d1cb22daa14cc61521fe1b6465087f90a6e1d9487b814b09ca0a8c50a8b650532269a2c8c19f0462081c5958e170b222cbc30a867313d23bbc34785230a3e2df46458623164516464f48e17163626640e68ed2833f0db452c820714d608c42da819f21fe1b643fc87f70a6e1d947fb84d921ee2e840a58d5907d30a8c5cc419f8cee164409285310c2a1a3434787f90eca20c483986d921ee38343168537029608ac0cf819b054607a474e858107d2182c31187068b6b2964103823114d6164409285b48c6b1af480545b58cee14c434687f90eca43dc0a5819b038e1f4c5b586d90c2a14dc65082a309ca2d922c8c36d165643fc36c87f90fee14dc26c87651fee2e7487b8d5902960a8c5ca4231846216446598323143a2864426883120e6286c31683e88b2308c443382070fae43fc40087cb13ea0ca456f899d16a616445a6906f039e14e429b873b1696123c71d8b468b2314a470343e99c72160473e430f8d7643ea118c20707d21a8c2da8a6b06422a6c1558d73024a178c41890ff20e61b643fc87f70c5a18d429b87d10eca3fdc0fd86cd0d961244151880d1c3a052c1ba8385061e164416281f9046231543a38035218d1b2e57e86cb172d1b366ac84d915fe2e7c365ce390b02080c87545b5824a14c45d38b4f064203dc1c2883109b22e747f98bcb0e1e1fe431685370a721d943cf8b9510e21f8c40643e98d46081c5978b2b11a22c6470b86cd063e0c842988b1b15b2049407b838521fe0fa43fc87ff164e1f443698491126a2cb40be82350d8d0fa6298812501ee0e145958e17165e1a8c87f87f90ffe1fdc3e886d31fee189449a858f19162cb42b98b2902fa386c101862d1c850cf641890730c5a13a2114ced71941081e34b8229067a0fa45c88ba9175e2cc45aa86150cf61c443b690f71c1a052c11586cb143e147471f862d0c5e2eb42c085b50c2238e46058b8507ba081c58346cb9722185433d87110eda149c36547119046))) (q (q (ReplayFast.packedGroup 6 0x40fc23e8114806b0be417f8b271e32217c27080f7033e00d41a68483022b17dc1b68b2b1f8d03de10b80f6806b2c9c16282ff05f23c640cf836106220acc842833b006a17cc3648483165633047898edd1c82376c744803b0b5100d617f84e1006a12d417c8b271e32067c162836106220acc84282b115be0cec2098053090617dc1b68b2b19823b746b18e8916520452209c2c505620acc2098ca7230100d617f84e1164e0b1469d82f91e32067c1b08311056642141588adf06762cb42098035090617dc1b68b2b19823b747208ddb0b523a22209c2c50566421442f841315b12cb60cf85f30d92120c5958cc11fae3b747208ddb1d1200f42d4c1730b512cae595846508d62aa2595cac708ce2a8a594ccc112ce3b72209c661120a0f04209852295c3131410948118d0a20440ff839a93b7008c52989db15c12c9e17f84e1024e1dfc247913f057e217c17c8c090bea0a2c2418b0304262c961758f0a96473b2465581431c5d18c60e18630822335cc50681109637112c2404b19975e2e142348ba2961314c429983a095bf2bbc56f8220960f35fc61949ad86c20edc23049a5951e290c54e89c10a3e0ca465042f5935a269423489a885170a2c09382f4946339041ea8e2e8927199c2498229058926d62dd85f6936328dc0478375146126be4d889b508ce26ba2b0c2030ac23632033c06712a12c1670f8bfd06b92bf657e8c629607008454e4b0186e2013257fd04515e928c662a8a309363119423589b092ef28540cf46d78906333436b8e9b001125ce2dd8ca702991d0e4bb897912e6119c6c042e98d72214c174874306b92bf679283cf1e5116e62dc85b080272bec80e80130b0e40ca57dc60b0c1a023c1754af98426067a57ac2ff0d720d8a579cb5b04592bbe3a1917106c12bb602a871095d701541d3440d881a3522510ca211d6909467728d2104a23c52570c73b19412b7e06881ec867309fc6fb8338943b44ec0f6430b97420c2c50e4add869e284a002c039006e00121d9cc79078e31ea109c213076528de02a82c690bf0be41b8885e942b285451b83d907a6321a51bcc9107aa3e6a3ebc7d7146d283625c839314192b6617c8c451e32217a56bd0d7058d2a9e313909e946f32447d683cf1f45160e33285830b0a28c611482c2945f177c5694a298c560162513c46517810c2e5a98b2f06162e62511c0d521b128861ea8eae94370c8c7244a1980aa172c0178128942b3eb464683d71f2d278e49f87f193c60b1a3eac66f0fe21f541c6858f0cae202a478c46b11e1284e1b1908306bd281e5e185131461276e4ed851f0a22277a4edc9db0a262c224f6c9c70a1e27124d5ca070a262dc24ced13d03fe31ca4a9c9ed0a262cca428c85113391e363c689aa8aa745b463142978c560b1414b866522690a5e72782c5052e19943e4439d8a3a284a1cac66505660ac42cf8395073a00ca07bcd1b01ee0e7c62241818aa6254c0c04a138a1e28224a2c9451c9e0ee41628d1b073e3152508c31d1e0605a22d0c6270b5e1682506c1fd0585282e3458bf4940b31541604a03839e2bca4ffc57911fd27e686b817a8f67347c3d98e2c93ef04446b98397106927964c384f51309274e1cb8c54911b0c9c13c459b9c9e18a42cd8665111925d6193832513b922364b48c6490a30c9c18f89e48f1b0c9c19289d28ca735ec63386531df50ee63bf83b9040a199409744e992ea21443c68b7483fb199c0fe40218d160082075c37109d100a60758cd4803b00a400e400381c2000a2ccc599111925564aa8d5e8aeb18542ba45998afa16624fac08319bd0d961b2860a91e3146447846c780b635f2326c5250c9913de24b86c6883f0f3c20f44d187f613da00ec01d09a101960d6806493d3189474b42158a4a08524a2ce4f042d0ee672783b882cb25140b24975941a25d40ec8a3693c701546eb49d993b22bbc1908b3c93b30c9418f8ae09357279c1948ad6933b2c5c19189e69333282c1918b4092ab35cc618493595de0ca45034929925228141948aec92530c9419389da922f245c59d83231409245e193831f13ed24367df8c9f07963ee2482c6850cca241462a48658cce0afc43249078cd244642598d6681bb020406e49058782174a468c66710cb21940fec2b1045207f462a473b8e7626f41948a3e862f3a3c18b48c9919227fc1938b4291930c7c1918a0c90e3111c6bc48698a5646d2433c513166914265d98a46866f3734284429599723c0c19b416382c6219c28286670529219e0b1850690c70c0427646d5852a25722dac6d50b6a28ba3e9c6510fa62832427c747137e0c944dc484d862206ec7e182c2906b0b04163812318a920ce62e82c4904b2324551851913851b5628e851b144d135615884d48d9b1b5428e86cc8f271e4c77c8aae900f273428f8aa686a7057469a831d033615b41a988dd100d1ffe315909e8fc71f8c514851114691f8e28f85131771117e1cb82b10451084e22f821319460f4c65747d798d632341e88f9e8fa70ca457a47bb855e0ae481747938a3a14544e4474786520c9c520473b86460c844dc4599872a1662388c0ff02511c3e0198db714491c1e192831f147d12561cb84948df7336c28046d5953e147c4e246cd8a36270a365c62904d5194e2be8652846708cc351c5d509cd12562bc839f092916362c685150a2e) (ReplayFast.packedGroup 6 0x6616086650cce1ae426d84d50d020ba457f82c709b6375c02880190582199c81a8681233204b46b783e70c4a14d413485470c0a0cda062c3a115f102962708035058e02942fa80c5006a04840d084ed23ba0b0422f828a834302942fa80350906068415782b104ae067c11481e906e62852052c035014a0b1a0e2d1991209029609380a5006a120c16082b103de17dc0e28229074a222c0478d3e83df12e42dd40c589c200d406282c6838b0f045e740c5806a068415781c5018a01320e2c1a105620abc0908483006a08a40e285f503d20dcc145897683d317d409084b9051607ba0e2c3c1179e12e44da41a1806a0b02062c08d018a09940f68956825b288c81f8592822b28dc03440f7934e14e44d44035806a0f7c01a885f05fe03dc08a4057882a183a01ac03500ae068401a81c500af015c1aa8035025a2c241d08e61024a3512096c05706920d5401a81150a5a30840968d53033609844489105049e0a842a080d11972006c2a1412d85fe217c01a8057022a17dc1aa8c2106920be408f8123057e4414096825d1972067c0f48ae10a8107a6296847d089237dc246871a825b093c2a082eb0259015e01a80570342015c01a81c585fe255427041a18c423082096c4bf098e19a208ac0351abe0bfc270405785f20bfc096819f006a015c58483a109b2120c0d086251aaa04520d0c2f905fe04b40cf803500ae2c241d084d9090604948eb81a106960452096c03500ae3a7c1d04057806a0bfc17c8d5f09c207a429686bb00ae15c426285f70599015e01a82ff1abe138418787bf0ab6015c6fb852d03d2189409681c5196a066a0e2c11f024632b2096c4970a020fc423e405785fe00d46af84e10bee00d40f482ff06da1aec6af82f906763c6410b8241041d00d602b803510be0bfc1ef80f7a27e0e9a01ac057006a0d5c17f80f71b1e2a9c27040f780ae00d41ab82ff01ee4014315909f09c103de0e2805701ee00d41ab835505fe0be41268f19025a067c2958310849b00d41ab80f7038a015c1aa885f05fe0be449182cd0852132c26084c51f5209f42ac84e10a5615c20e2c057006a45441ef848082db0b14332875480af015c07b84e6815712e46b44057806a015c1d084b506ae1abc31282f905fe015c1d084b91e32067c01a84d909060d5407b8349051e02ac12684cd06da05b40e2424d80ae0e8425c8f191c5200d466180ab05f20bfc0cf82c50cca198426c84b509060d5c1aa8aef1bda03dc1a4828f179e1b248a881c502da256c09e88d501a2093430841c58e8626bc6b18edd02fe376a032c0f100c905b632e8c9e80af148407b82f905fe00d41aa834906da2c0c1098057099a17fc42f85b9057e104c1098f0b0efe04bc175405785f200d402b829d0a4203dc17f835506922c0c10984c10996231426284cd10be0f0c6b781c50b5202941308891075a006c7308cb9058a05b421684f91b3516a6109834910be0bfc1b682f9053a130426588c50ab2104a02bc03501ee14841aa82ff05f20db45818213099a17fc02b85a922a20f14017801f025216e22d4c52101ee0be417f80351606084c02b836d099a17fc1aa877f0b5216e62dc873a8b53217c15f81271649015e054852101ee0be417f8b030426217c1e085a9058a015c62a45a98a4203dc17c82ff006a2c0c10984cb098209f415f85a884fb09f446245598efe204409380568a43148424186250f7d1486127803481ef217c17f855910ca03dc4048559006a16ec2cb8e6119a60bfc17c803506aa0d242ac88651e32217c07b82c50cc213842dd85971cc2148449385f50cca1754147886f04d221d43168d77139e270c4e889bb0c2e33ca43acb5720361822437c2b11e32330c8cc86650c1521962ac82ff057e219440482ff006a0d5c2ac82bf10ca0d546b484e10bea16bc3428acb0af21ab41278669097e15c2432c9ff0be920266c784e08ffb13ac65d47c59dba0f3c768473b931e264441889928cbb2f840a281431ae117fe5188c328be728bc56a45d18b0204e22dccb29164635fc1ea8c1a8b531a142c08f0b0ba1156617f85f68273202409c803286c30f541e78f6e83df17cc24182cc806b00d41ef81ef09ce07bc01a82ff0bea16a41628f190cce0acc34286bb05f218842dd8c8b0ab2159429083611446421446a85b909ad16a60f7803509b235a42dd442f92f6292452389b9147a1cec7248a3e83df00d41ef81ee86232b842b841ef85fe17dc1b680350d76152c26c81ef058a0acc188834b085d083e1ac820e885f0e84209c3591f710c461d08361210a0c441ac8cab1e0a38bc76487c50e6907be01a84d90742135417f85f706da1aec17c82bf042e1fd42b58565191607bc0cf81a30426348c78586130c4a17fc4ed41ef86960afc35d89ad10ea18040f742cd84262c0a10bc3a106c22bbc890835919563ddc7178f3b1d92050c3fe898d13260b344f2420f99563c147bb820f1eb500d617f8035042e194c2704217806a217c17f8217074f0b1443284e0842f0bfc27082ff227e085c355877f024e0afc42f8ea105fe17dc354803505f22c0c1d384271f52084a1d3c2f9042e1aac3bf86a9006a333409e83a7090221bc240844f0896405c6c985230cba18221d3c855085d0d3601783a6842f0bfc27080350c46427a01ac85f05fe0be45938f1909c203dc0cf80350696)) (q (ReplayFast.packedGroup 6 0x3834186814f1375081e53781e114e1053e0a78a5e811b081c00c808d0d9a136441242078032081c1f486cd09ce17541a58ca0840f16ec10380ab05890f7e0d78714811b0fa400f89088047023417e808900450f76313857915da167a1dfc57b15da16ea131c08d0112031c13143b98c4a0bac0468e908047008c43d43b3932211a44c243a7864e21f217ac2f51e310e7e18e8f0319c509e64e281a1130e09e4540435786ae2fc2024c049150d0e4e18f8762809329fc542804915010446180811086bf0d7c1c98acc873b0c7c19389bc8727185c4f9438388d636721b1c6190c2a29321b0c30113c50d7e30d89f2840f22bc10385ba86970d2c528861f15510d767498dfd028631821abc50d0a2e2a821aac9ed0a261474556434b8c32185c52243498bca1f52126c61904990ce663f836107650cde0ec831f1b390c464b3890a861f08e474842658efe049c132430b855e0c2678c8ecb031a0bca17ac9e900a20bca159c9af05e900ee01d8f5884530e5c11442b18af61884457883505820dd41bb8661121d02960528228853b07641584265a3e60a720e1c3e903860acc1328a070a3a143c51a42b3856614742898b0e85d3219c4f842cd859a185430e8ae6859b2b9430c8b5e8567277428789de81930dc409382290c460322158c1cd13c10a2e0ec8d9c8327064c14581d914710aa662581411bd10a7617584fa8517268c0c98a0e85032db466c8a1e84fb17ec69883d51a81099630c82930f9a44544a6425d863e1f3435387730eda21ca12bc5370c5a175a127c30512ba06fc18c424d864a1f9a116c51b1169085e0a18e24842312e450c413d827a25e20fec65d160e306a0e2c1fd0389083e486820f192a0f447d8420f87ae0f2464b40358b1200d2103c39f13a507fe10387f6806b0bac01a808d15f506160c28cdb0a0504b6624812d1d5d07f61908325168907a606a884a83c7126444a41cf864a229a0e2cae9063e2bda01ac2eb0c0617e4063803483870e744d541a3977a2c620d0c9751269064e0e781cd16ed04f64db81d3134504b61e58eb081fb36a44cf40c98726129c84f40c594423122052c3f301f9013606484ce806b161c57d90330c79007e00f86190c2e1854585401f803e2c5430f8bbe803f186c30e8b0c803301f46d88019003e136401a8e3d1b161aec26e852d11323084318804d200a20d44b18d6f0bee40d41df8339018901366c590831c79007e00c8035025a007c4fb8629127e393c8079035058e0b0441a83730cc2138485081930149007e01a813d003204b435c8ec50906136c1d0801f0342013457941a1811e022469f8902809b0e84107401f803204f426d812d0d723b141d0803515e61a0441a8031005e007c24c85f1181207fc1e082af05d20e0c22a804d03c603046b7835c809b1a042c9804d1cd638c209ec019006a30ec270412d825a2c0400c8035106a15f480789f7027a0abc334868109c104f60968b01003200d441a8031027a1ae457985eb03420d7438b8a23232a36320d0c12d1602006401a88350062330c00f802f12e504f600c8035025a27dc270412d806a0b0401a813d025a2bcc270412d855e04b45808019006a17dc2f886b915ea0d747198a230182241400f8834827b006401a8c3a825b00d400c82c10cc2199c1638123160230ec270822d04fa07142f840a58b2646e426b81c3009900666d88018813f0acc09e4019813e00d416380190d7602944b189e309760ee2052c019006a0b0433086bb058e027c802866509ba17dc1b684d915da332a04fc03505820ac43308667058e40d400c86bb09ba2c0404f835d06c6213438b91af20ee348c787811509b216ec2fb836d004610ba04fc03500321aec56e8035206a0b041588cc305420a0401a82c10cca006481a82c70d760d7c0d18d230cc2199c8d78f0f2316184200cc0350dde0062026c1a115e9006601a804d0d72006426d89e30149006601a804d00321a043244019806a0b0400c804d006a04b43bb850b0d72226c3158681045a17ac26d8667055219941578b0503d228dc04f82c704d209ac087822b04f61b5c21483dd0c0a214c26684c504ae139410881fd042e093c1268a72849f1ac44c481cf138d085e4c3821712d509364c589c91572286c5574211849a1a5c18582111d6d09360fe867b049a29bc53986b114e109361268bdf049e085a126c24d155d095e01a82c7021e136c2c981c704ae1a5c1858f8d042337841088b4d0a722d2a108c32306121dac3b687250d4e084430a8b9484af3e3410b824f19de29ca127c66f049a14e44c489c7157e2aec30a88f0849b262c4e487231571085e5578539155907f652f89bb14c229744be8c6914a907a6340866509b61c44163412d8d7202960f49045142501366d884e1003200d429780a5009a04b47d4852f009a0b0408a81fd077e12043118426825b0f0410b404d86e204b402642178b0607f447f40a5806a006405285f5006a40d416086530efe095c0cf8661141a084c666813d202e148a096c62b129d029616086530bee2f3a00ccdb1014a006401a8681045a136c81a82c71bae007c09683c50bd600d481a868109b60b1c08787f1045a22241078359152e2a445358a9b1382185419183aa841f120c1ac8b2b185107a650e8a12834343cc2c94019806a0294340822d09b61fc400c85bb0be1) (ReplayFast.packedGroup 6 0x364462981411be11236227863c88873c942218f2a88a717ac3504431949a0a4c566441393f63b7477186451d5108de11b89388823114c2a444078c5215fc2cf43ed95aa186452943e9870a1faa009cce900250f9e33684a287730ee4557850f15710ee62868c00873b202c32b8ea6869318541a441818a4a06021b0c62f23d5068e0d18bc5144e2eba1afca8118322a0a174ca81109e0f9a166c7811b2d044611c82b081db35d42db80ec804300640d0868b02220b3431181a105d200842b6900a85d30b34311835f03410086345801906020b340d0858b004217dc56b82e90fae285404e915c86bf15a480542e98c4614cc81584310aee0fb457542e58c4618242a2905c859b006431181a10d1618d215dc3ed006507460eb866303a10ac62938c250825095e317907283ff0f5425741d787de305a0e8c53307de0c1c2b7816102c637420e4c1610a4e38842038884838741cc12b86d8834308cc345801917ea00641ce85810d16007c31190ff0ff21fdc3b88ff70392070c35e81d10d5e1ffc28581d703420d84208899906be0c8c59f84870575068687f87f90ee21eb465081a10c2a0ac456341d18386072400c839d0b02007c2c583e903fe06844a382cd1941070e0e1839d0b021a2c2c582e48387072487f88030ef61fe400c839d0b02007c336858b07d207440d082cd194213640e141d180320fa40e490ff0ff219cc0e883b905d21b4451e41c9873a16040e4801e83af006442881d6877319b458e8b21162e279c30a8ce483a300643c681d083ff07fc0e8439d8d1600645fa868b0032162c2f783311dc10d864288327063e091c6ac89fc86bf28246ac89e6852b08ec14a42f584822842172d0730c5a39f471c42bb9c360d8427741ff92a614640ff42b18ce62d745008b590a72306427881731231075e650861503ad099611d8ced0e1a36ea0e4c497039107fe28689ea83af2cd44f88b370a721d4c4cd41d1a1fe1fe435a8ca10c2a2b6a0e4c3071c7618b40eb41a1a1fe1fe43b290731c1a18b41159184814b0e340f0408d85761212012c11905a5007e00f801900d2009404682ad039221140e880a50341072600f80690b6a08cc00c81a105ea232465041a184661f4c650408d803e0064034868b03422fd404681c903a3136446041a1803201a4345801f0b6a06840e4c01900d2007c17a88c9121106865fa808c814b04bc3bf83b8804b01a41af401f803e009400c81c8803f006400f8025014a0ab416281270efe123c3448dab108a0dc41dc83e8814b00941198019014a0bd445c81a0814b22e42084025804a270c0128019046629fc43581cd13090096012882503a100960ff81d1004a07fc288851f003e271c78c81270a521dfc17a8371206a0ab400c849104ca26741728485082614dc4dc89bf139e19e440340258a22147c00f82ad00320094312812f058a1dfc74882630472124c052899d0fc620c45194025846643fc3fc87d10a22147c156861b0d16271c15880250b1e15cc27d8687100d0ac630d838b134907fe36681d18c3624220e4c92905ea245a00fc01f00321a2c0e48bf50739072600c801f137e0c8c3a382f514d105de271901a803f072400f85e31551007e0e4801f14b619dc00c8a7f0d1a200c3bd87f90eca270c3458ca11b8a05dc5fa90f714d9007e0e48a5b0cee006453f868d00d2184c00f88030ef61fe43b282f510e629b20e4c61b03a2178c2ec801903fe072454541ff8a3e273a0e4c9cf1146227c0e441d180321a2c0e886cd0a3e14444dd89c717ea19dc4de81ff0d19074630d8ca0839319ac66c900d0392074415890d104e6111c43644858b1217220c2c527030910b6310842c856f161415b445f863e1952217c31f0b59104e2098dac885b03546064429855e0ae40b088851b55104e045808f0a0905362bc8e99072e104c0a68494882747cc2488c728807146c54843dd994e1bea1b2c6d304a6100c1b0c62d1b050d4e06a8760856f0adc39842b18cd619cc40b4279857a14c401984b906a501de1f783070a4a0544325845b01a601da114c23b06c9053611c8ccf029a18e41fa420793d2014c179406d87de0c1c325844f00d901a600c806700d20ab40a789691c9e0efc10289550f66081c343902e840f019c0a780690dde42ec2cd4069829e1a2c0338e4f077e303c2cd82050bea15843308e4f040e048c0348ffc840f1a2c0bd414f8b7600642bd868b00ce05ec02a86291c9e053c1038653061e08a2103c17b06c235a434383dc829f019c3aa868b0be9019e2dd814f00ce1a2c1038371077e3c641578019181e1a1c88c8c5d043e17220a7c5bb070a019c13c82ad058a0ac43438969115e047c6d58485021e36c44aa86a3095227640a7427984f216ea158c2b10b750efe332857d0afe20ca158c2791b620a9c03382ad058a047c34585f50826019c4aa8279055a0b146b38379144909e600c80670d160c04158414f89522a045238ab5176623f2033c14f040e1a1c0338279077e3c6213cc14f1b62081c03382ad0d4616ec4a88385090a43fc3fc88030f5a1dec13c84a50a3a26f44df89cf19ba4452213d1d912c9104e011859887cf383c4df4067829e081c1568066840f1a2c636414f829e0064505414f803202342dd83850af60fa432986a321fe1fe43fb87650f5a3fdc33986b30c5a4614183822b040e)))) (q (q (q (ReplayFast.packedGroup 6 0x26a486b8c63007a0b5436d86dd214e1e0c6cb83911e4a004426284cd1e5614f40998dfe817b0f54057d0d718c5027625c8f230802348409283ac80b300ec02c84b9013a46746288f2b101a435c1d480f6813b01646a440939ce220e202cc3f7094200ec86b84b918c63c8c01e805916363c941d48d970f0a1b9403ac83900e6348407190cf1e35016679190d718c63a5402c8b1b07510166070803d007601cc36d86dd214e1e0c6cb83911e4a004426688051bfd00ee28a8e9500763ca42b5824b0a2a3a5401d8f290ad60164690807d18c600dc06c81710902120c219844b08920fdc7928f27012e0dac373877d07c5016602c8075013a024c054c07b18c5024e01d8f2900ea108428a8e9500b206446d08195028237fc13790e680eb01d401d84831e5101d628a8e95007615ac794405980763ca428a8e9522de14542b98e948077024c2a9803b00ea145474a80590aca07b202cc03b00ea024c28a8e95036a06cc0f38dff03e605048bf835b1b4100ee03a81371e4a10dc049845d0a2a3a540d6854b03ce07ac0f880f115fa02bc05480750a2a3a540d681e703d603c405780bd0676024c0f881371e4a091402c82611e361d5c01d41e7812645b428a8e95036637fc0498c63028215b46d087f5200a41da078c1ad0a9601d409b8f25086e024c22e85151d2a079c0f88c6315fa039407880a98152028c1fb805308e23c8c2b787a681e3145474a809300ea06b40f381f118c6039419d81371e4a10dc03080591dca097c13080f083e3012c51490a8835b145474a857700eb04dc792843700c2024c28a8e95032206240ca8da11caa095463181411bfe06cc03a81f1035a09ac79183670072107a0d6c1ad09923caa135c33b18c60394135826f9b323c82135c053084a3b948eb910504be03c678d8de51e2901d604985151d2a095463180e5031239540ca81371e4a10dc030855f0ada3cac35781ad00ea3c8c0298425220a029c01d8f1b04be43841378f1480eb024c28a8e95031239540c88da104aa318c2af8f2b035a152c0a08dff036600e409b845d15fa03c40418f2506ce039421b80751b4e1ccc36386e504da0fe440987a9187a3c9c23b84550c663cba12ad16d012504de049916d026d092e00c81f2826f024c28a8e95049636843fa90770c560644631813708ba095420b857300b1095683b805103221fd41c384b71bad092e1258c62826f024c28a8e95026e3684125c1410ac104de1b987f5032241dc211842500b2034c25c856915d6130481b84ec8127150404940ab86ee0de4649409384963c8c838845d015637fc04980dd899a2bf2049c09302e234841258f2320e2318c01b80dd1e3502ae04981711a42092c791907118c600dc78d85151d2a05046d081871caa06ac0558f2d07b2037679e86dd0dd245ec77240ab9a4202ac631805b1e3602040138f2f17ee3b92055cc631a4211747928afd0156172c2f883750b46134479340ab9e3634842cb8ee504d60952049c24b1e4641c46318f1b1a42024c32286471e5e3cb40138f2501ba37fc0a08da101560fdc23740dd8a2a3a540d9801903d5024e28a8e95075e3cac21c81371e5a092c791907118c6016c78d8d2108ba024c57e80271e5e09cc2b180dd1dc9024e01b80df1e7a270437186e50eb21ea4239809308ed04de1258f2320e204dc63140938a96024c0f9833b053515de0f68573836a3c82125c24b07aa15ca125c24b0a83145474a914b1e41092e03e8c631e3634842a084010dd61e643d385b311a6092c7978f150c0a3d3479345158a2a15ce03e8c628ae345b469045158a2a0b022b7d0c118f915a6332866109722bb228ac06b038e171c28a81bf1e41145615685148ac706bc2b0c4cd1bfd15668388c628a8f13142a38f2488df3c6c772803b222e11ba2aace551c0a3c9a2a3c4c9000637fa2a1c4c1103100ee631803b1dc9150687088288a6b05fc39b873c8a5f1314795452386263c52290c4c91bfd145674a8c630b8e051484a8da0877316343c9851503a20ee228ac3b90a46163428a83ef0c461a94290862d0bae183429b822b20be444c70645238a461e4c00c858d0c46170431a45298cfa18bc477451594e61454537431b82c208ec18d4267a1fe21ac3fc8803038e1d943bd8299067e0a3c0a5865904cd148e52e851514c10446312826b237a026c08845218cf61a94359870b103513f600c87b286370c6c2b14295852a34e414680ea89f3052c1c944f181c232f2277c7490c75139627e8dca888b0da41fe844517f2025a1aec1c703b207341ae8e250e6a327a26ac085228d0b9617284d507a20f3462944d59d9a0f6462744cf85f240d21a1c6150cda0a4c192815721a63e9c3b9854f0685114e1018d8c8453099432642078cfe114a098c6290af6155411d85bb045204c410344c786623c82257c431150d0f2611d8856800b001403942e58f8a315a0fbc061010e10f486141d780320c02020c1f70082397203bc4af07920f5c627406d8a4a188c03b806c82c7149c1f781d70ade058c33182e486cb1e841b244bf89ce0db225dc4db152110d621a83f9102912d646e87df0c7908d611a8268895f3b0c1e88c4c84370a9c10d82a48953153c4d444a7a386120a10dc0d504350d3654d8a7d10b62a6200dc01b069912961c083f4894725b428e8986893319b43378ab0892b) (ReplayFast.packedGroup 6 0xec03986db0dca1e1c3d483b5002203c46ff84c91e56038c0148e9481c7001c6d0817f0a9e038a014c3751e4a02f406f803b000e368401f80730dca1ea421b86db0f0e0ed400880f11bfe1324795808f005211540608f2080533c9421b80611e5e3c8401d80071b4200fc06f80730dca1ea4870914b1e3600a429e870081e300ec382903b086e023c001879b01e63a5472a8f211e5608942728e6b04fe0fdc79791671e3502f622e907115f902a62628f2b017a41c405440bd88a202f480d84e301e203d60868f2881e3001c6d0803b087213346ff83df08da153c23280ab1d2a34840c48be8817b11441fb840b082a3ca469080df087202ac6ff907101b902ae04080071b4200ec07781af0f161fb4136870906de1ba41658e948153318c26280071b4200e401d8e5501520fdc20584151e52037469080df1bfe05e405e809681533ea480d8d2305463f148ce83a10d5a3ca41418069034501d62b5847e80b3001c6d080ef02fe00fc01d86ff0e7901460038da107ee103c1658d20808713ac466403d87ee0fec1d180531a4100de16a91390869001e021803d000e3c8c25c80f0800f001c86b8c6300b2348401b80d900760144794856b0ab63a5479580751e4e10fc1b483fd0152395407a80ab0f3103d6793804307c2138c0b481bb1e4102ae8708c06815305d42224075807a435c631801900d60f5c7968543055e0ab4263406b8076260a028c03d21ae318c02884390a5d0166003804312460eb431580590f7e3ca202cc00709b2001c02183ad0a56248c86b8c6300b23c8c02884391e5615748114059808603c401ec00721ae318c2a58f25007a3ca457e843701ca014479184b900b20fdc23880750f4d01660288f2301ca010c003854b00762fa46b38d2106ea20e479386e507f63eaa01ec153000e15ac74a855b21ae318c07084431e4a00ec1e5803d1a5e01ca028c043000e152c01d805905aa44e440a4043800e152c01d8171008634840288191031a3a5472a81a500d63c8c0558f2901d2077439690e105aa02a2055c06b1e46010c69081911d2a063472a81a5000e05c42a5803b21ae318c01e80e103ba1cb487080730752112c23e84210f7d01ae0218d2103223a540c68e55034a01440b8800700d615642a5803b01c2077439690e11dca3da478d8ed90f7d01ae0218d2103223a540c68e55034a05c4003854b00763ca407481dd0e5a438403590d718c62bf4898406b8ab2010c69081911d2a063472a81a5000e152c01d81711e5203a40ee872d21c244c40358373008634840c88e95031a39540d280070a9600ec0b88f2901d207743978051011203d41ec8f2d097215742e58d67035a0a6407b80328087001c0b8854b00863c8c86b8c6301563a5409b8e550116061c79480e302662bf2071c0d9007620e407186e11e561cbc68041878086054e791800709721efc20d8621074104de0558091000e14b442140f59056131457e40aba1ae318c01b80431e4601540b880070076061c72a80f51bfe46bc2b580ab01ba03f41fb912281eb15ac07a81ab00763c047948c63006e036437391ab012e3c9c1fb8375224502be0d5803b214e45f43ca874b02a609b41648303065e3c82021c04301b202ba021c007036a37fc86b8043070a05c42a5803b18c61afc794856b1d2a04dc0d341b580860e1400381710a9600ec2648f2b0fc2318c35f8f290ad63a540d481dd026f1cb439590e10dd220e404b83a907ee46da07ec83901b2196a071c0e9007600dc41c86dd0dc21ba4397809723561ebc1fb8554817b1e943cd407598c600ec773405987ee10041d68d2080370dd441a40078076001c79190d718c6016474a801b1e520b5436d8787214e228479284cd1bfe1e6c0718e548037006c02c8e95000e3c8c86b8c63007a2c6c79280750db61e1c63e9021088501d601d80748037435c00d4059a1ae006c01d8059003203f44b84059a1ae318c0038f23007605c402c8f29017a1afc69040bd817a05c4028818d1caa020c0d28a9b00f603a401d8c6300b600f416a81db0db61b8419d872f03ba118c3ca826d05220a9478d4059a1ae318c07081371caa01640da86db0efa405c2418481101e3cac2258f271e4a0fdc32f41b5800e3c8c86b8c63007a00ec00d807280b3001c79190d718c600f40b8803b00b104de0038f2321ae318c01e81710076063402ccd2100b2025c37590e1003620e202cc3f707fa2eec8858e9b1e4d006e0038f23017a0ea458d8f28800f435c003803b09060acc7944007803604dc79280590076318c0038f29083a102c20d8d211e4e024c1e88f2d09c2015434c8826800f04dc792803b079e001c74a854709523caa003c03b026e3c94382903b01ca0f3c21b801b00aa016400381290f22064437288391a41001e1fb81371e4a015402c803b1b3e0ed479380071f3a01cc69086dd01c61ba472a80970f3605c48138dfe8037016400d81371e4a138401d868121ae03fc63185951e5a0f444c1413780b204dc07841ad8b2a132c07f40f19ca20154078413780b201541b983a322ba14cc751813386e620d207bc6e10dda038402d808307ee00ec772801d11b23da40138d211e363cbc20e8f9d054210ec13686f881e30dcc50240e3830e087204ec8a100861004166405980b23ca407183f70139038e02c8f2909723c8c05e84a10076)) (q (ReplayFast.packedGroup 6 0x3bc0308087007604d43cd82c91caa3c84772804507c61e6436281f918b63c52015c7db0e11006e6ff801b1e520fdc006871d1d29006e1fb80051e4e003474a83fb07f23484791805317d2475c1d88171032a395400d80e50ab1006e0d580071b4203bc792800d1d2a0014793801b0e1242bc38c81f702aa09b42758f2b036e30f422d8f2f04e609dc78d825b1e29006e0d5845d000e368407780051e4e3c9421e8061001a3a54043803b01e63cac0db907118c62bf401c807304d602bc36d400d8076006c0d4800d1e5201d4074854f1a4200ac791803707ee2fa40b881dd0e5a022c00d800d1e52153c07480751a4200ac791803707ee2fa40b88053014e022429b81c7000a3c9c0038da106e600f41d284a10a6220344b1819b008e37fc08c80390aa5011e0b782bd046e09e201bc00d00ea348401b805b0aa500de00d800d1e52153c07480051e4e10fc0d48087000e368401d80372186447465e90cd02e205cc72a808b001a00ac7918f2901d20014793801b087e06a404380071b4200ec1b9804700b237fa023c00d00ea34840158f2300a6028c1228089020620bc244803302ca0c0c18981f5045e3c5201bc00d00ea34840158f2300a6022401b8dff00a2022c0388f2f04e6011c78d408b801a01d46908f25011645b457e408b800a3c9c1b590c1001a34dc794407186e6468c34285bf09a60e6a028c00d00ea34840158f2300a6022400d8f290a9e03a40d48537000a3c9c0038da100761cb43d381dd03be40a40b881730522028c6698e551e36096c081882f07ba2494280403784da003400d8f290a9e03a40d4803b006e3c6c02890af0e5a42e40ef4051800e1cf46d0404784da003403a8d2100563c8c02982771e423c548e5825b084a108c1a84037800e368400d800d1e52153c07480051e4e10fc01b84750f4e42bc39e4037800e3684077801b001a3ca42a780e9035200ec14881df0e5a42bc079402b801a01d4690801b1e52153c0028f27007600dc2a9400d801a3c8c00d80051e4e001c6d0802b1a420ff416586eb0dd242bc03880a91e4900ae006802b1e4a01448b683a8805700ac0028f27003610fc0d48087099a02a46ff903b00ba011c37c40518056006c0d480051e4e01441dd81f680e300ac0028f27003610fc0d4808700c2014488e405981de1e2a023c0e10aa500ae05880071b4200347918047000a3c9c01d802b1bfe01f463184cd1e4a0ea406e402b800e368439e802b18c601642b8402ba0761b8400380711b4100360038da1001a37fc39e903b0dc241c40388c62801b003404b80051e4e006c21f81a9010e00ec8388c6300b603840158e550372036c79684cd01c63c94271836b105e05bc04584f103ee152c86083bd0b4617d434c84a68117022c13680d7089e3cbc13b85231e41038e2668f2520e200ac72a81c701c60014793907118c6038402d8097003610fc0d48087007613c488e854b0f2e22ec1fb848281c7040c0dc808b000e09b406b844f1e5e09cc13b8f1b1e423c5418991c91122248206dc3d1099a3c92015cc63000e36840028f27003613ac015400d81b6395404580e3037215640028f270036001c6d0803b00b600e407080730db61e1c006826d01ae112c6cf8f2481c7001c6d0803b1bfe41c4631803901c201cc36d90a70e79036e00d80051e4e001c6d084eb0b3a156204bc0071b4205c40bf8e571a41006e79584c50036025c03a857115f9025e795844d178d006e00d8f2a80eb001c6d0817f0051014606d80e10aa6348200dc4c51e4a001479380071b4213246cf80751bfd004622b8bc6800b0014028852e800b006c69080051d2a001c6d0817f005200447918047007639a41fb807d18c60ea407e4051800a3a540d4801b1a42001c6d0817f0052112406d803b099a02a46ff87090a6a1ba42a5805108f5006e00d840f1e520044791803b012e1b6c16a8552803739a479480051d2a004479180071b42006c26284c91e4a37fc21b83c718fa01d681e873c8037001474a8e691e5203a40088f2300763cac0d4854f003607740b8804b18c60b5404b86da8037025c3944005800a348400d8449081e01d200dc01b1e5102fe7908f2d1e5200ec1468f2f0c82264200dc0111e4600ec04b86db05aa006c631409780223c8c3c390a711423c9426280a91e55006e2b8800580fa024404080111e46001c6d0803b18c6036400d81791caa0014228837b098a13341b78f2b1bfe09b405480ef035e40ec3c586e1088e44ac797816b1e59001663180111e46001c6d0803b1e4a0ea400286db0f0e429c63e80bf08861fb4290401b98c603640038da100223c8c023803b005211242b5801b075203f41fb847e803700a40038da100223c8c02391b7098a0fdc79580970f4a02a2008c01b0022348206ece7100e502f668e8e54805302f4838802918c6001c6d080e301de37fc01d80dd0ce100a61228091005246ec12840e39e52037c0038da1007e00ec0718c6301e23c9c6d291aa81e3004405e40e3a0e202f67948f230d861bac38190c10076001c6d0803f022e001c6d080ef1bfe13344508f248153001c6d0803b099a3a0c6ff402998c63b9401d811b1e35006e20a8be9011e006a008c0071b4200ec00880a9098a13347958dff035e1fb481d86e110721562008c0f50ab2037c05e8f25086e001c6d0803f06ea) (ReplayFast.packedGroup 6 0xc7c1188539157d01ae035807389b22ad2035c06b157e0cec16484dd15aa0c0487e810f188608fa038c54b00c22ad403685370a722afc27f89cf1b8a1dd43fd8e0909b62b52036c67b11be1a945ef406b86760b24691814b072613745fa8a7880c319ec33784a11146227c56383b903b22f7c29b8539157e125c030806b139e044c1d383271b8a374c6ce87730ef20ffc39087cb03022aa2035c5270bc23f1427c8a7880c319ec5ef853d0a761eac3da87ad1fee1dec3e38837068a38642ab82730e7d002654d807100da170452c801914fa018454b80730c2a00245218075151e01ac312830b04ba29aa03ac009148613f4038400980e201b42e08a590cf6006453e8073110e0c941498d170a5223bc2858a990c5a19fc2c0806b151e032c8c29179001220d4101869b1f0101ae036851b0a2e2a4426f8a9480c3006453e806d0b822a6c52c806b153201d4521806100f30c94294407580da01c42e0868114b2221c54d83bf09b62a4400c8a7d00e613f43148205151e146c30b825d0f7629aa039c06d0cde12ea038c06d0976006453e89c100e22a540e985190cde336400c8a7d138201c454a81d3064e01b454d834d0c2a01ac54b407189ba01b600c8a9d00d201b45fa819e80db006453e807114860c940368a9d00d22a5c3398a8f0c36007c11982ad0d1e3584201407180da2a3c54e8069152e186c00f801914fa19ac70487f710061fec7fb877b00e229ac18f9069222a35b429b828f02222a4a038c06d153a0c2c00f406d803229f403989c1064e01c454a8a9d00d201b454b40738f6629f4521832500e22a5454e806100da2a5c3518a7d21fe200c3bd8e2680e3152c54a8a9d14fa260c0ec807113820c9c119886a80e32a7453e8a9503b238243a0880114d61f2c7bc81d1152501b600c8a9d0b160db454d861519421364548850f0a3a2a4c4e0806d02c629aa036ca7d21fe200c3bd826700c24452035c5eb09cd016e18f86a70eda117c3ec8fb30a7e08042f640598baa12fa029cf190053014c04a802900d201ac014801900b22a6c53e8a970ce60c943684059855e40d40eb805900b6109c242806b005238243fc87d100da2b34568892b0bb60e345548ab5024a0322036c019005238243fc903503ae0db40358059055e0dc430c806d04ae2a24343858109f603fc21482e880db0c9414988fc80d700a402c82af148629442f4903503ae095c527805b8b022102014ca53003200a4546403b84820ada014c3250032335c02c8053153a0fb402d85f706da2b3c5f28f6703ae00ec55b838d1eee00a46088a1880772b541b88121024e049424883e505d62744036803b1555016e00c8059055e016c2488bf512a231b202dc57b00b20abc81a84e70b76075c2fa80550d0e1c440b1890680b3014c00c805b0bee01a402c8a8d15822adc2dd8095070a0fb40e78a5280b340d402d85f700b2075c15784b112a1016e81a81d700b21a1c86b810f00a60064157858109ce0254334836d00b601ac245807119063ddc039807521fa2a4a03ac3cb1e163df2039cab515220d8c0ff4071895e38243fc87ad06be01c41498157157e143c55a407194923064523406b855e0dc46b082f50925018654d8da314f9016e81a84e706da016402980950032335c0eb90d7055e00644c98a8d00b60b8c16e831906ba0edc754405b855e16047858d4680b3014c00c8c6d06da025402c8ad3159e2b545468ac114a619b4317824d0a1a143c56484d9156d016681a805303ae0abc2138095090a31b41b6810f00b219d434687f90fa2043c157825715362b3455f85db21fa2aa455a8d610191016600c8abd15122b4452790fd06c60c946508ab30a2635844e64053a06a00640859127055e0dc40eb84ab062d01462f58d12808f0bec34182ad146e1f72022c5750f9e3fdc7ba40438c5e1774498403d9da23b241e58c568077119c1c58712807300640bd4037827e30aa015c57d0b3d00a655b83b90739009e31d8d86803714ac35b4011993e085c75f400d87724032003c97b1302345c4c8400580fa318c00d800d1d2a0014791806b07aa3ca42259142800b001c6d0807d18c6016c00d800d1d2a0014793803b0022009c797844100523ca407284c5099a3cac6ff80a901de06bc38490af12761354374826d04e63c8478a8f1b069e0a7c122825b182a3482014c01b089611f400d844b001a3a5420d8248802301f4631801b000a3c9c0038da100523ca4225802b1bfe00dc69080d9002246dc79583f7087e06bc05480ab0e12395438c8042806f10748db402b803640547908f2d05fa030c2c08c1c8053006c2b0803b00fa318c79683d9000e368401c80e500e61b6c853845d0036003474a87ed0f3606bc72a8f2b08ae02fc1b7401b80fa00a40068e95003606cc631802b0752436c01b8419083609ba01bc00d1d2a1c74014402b800e368401c802b02e200147938f2506d6003474a803b012602cc690908b031202f2014c0370056003474a8171005234840ca818915fa1b3c03d4037805605c40148d211e52006c01e80e5006d00f60028f271e4a367c3c886e5005605c40148d210036001c6d0803b18e200de03c8c628057006c015800d1d2a06cc003914e8057003474a801b036607ac0038db880373c940028f2706d610f400d802b000a3c9c7928dff00360dac21e80071b42))) (q (q (ReplayFast.packedGroup 6 0x34c067401381861aa403f802f0136028418d815902ba08ec04a8027006200d4009402f8186032c407878f006600bc2c383f306f60ccc0548605019a45b406240cd8d3220b2054d1271bb900ce03f80c3019a1aa404d80a10066377405482b102160fd2054c0a10152333c0ad83f109de4072019c189031e026c11c860700663ffc08486930cd1032e34c84e681933ecc47240c58be202ba061c18f1a4d02ce322806081330f2c004408f915a19ec623407580d62fec1a340659fde1fa41684063855e0a22027c2af0529012600c80490d16013c092817a80bb0c0461d404f80ba013c4df804f0c3a272421789bc80bb018c0d08e090ff21f44024861d0d1601741c2801f005203e2031ce9f009101761198727123d01260318db1009e017419289bf0d16017419286bd0466162c8e1804880bb08cc02e40638032162c03085e30042018c192804880c7178c02ec3b90c3a3282027c171034218741948233194205c428c8db11dd62a1470488030ef63862025c8af0c520c3c019403f807e02f426c81f2807f028c180803f017a028c26c80b2807f00fc02580bd01462f6c26c805d152e285c02781a10c360a0202ec4d91a1e02f412284831d6a0174758806304223aba02ec05d21ae031202ec3731221013e54b81a1170900fe05180bd09b20c040f980b31b12012c687805d1d62013c759836b007e09142418eb501be0fec04c86eb218234dc56b8c88809f028c05e84d9016607cc180804b00ba3ac468784a100ca013c0178ded08f23abc03a8eb4809f028c05e84d900ca02cc0f98301009601747588d0f091e128402784bd1d5e01d42068eb4809f38a465388d52022013c06a80d3079232240cf4065860234ec71489b080bb02f426c81f30146091426684c500ba023c80d8fa903ca045469d405da33a3acc6f38eb7035e362402e8d0f007e019475a80df18060fec13680990dd642bc3f685c513a9019645f8d891d6a3adc6878e4700ca3aca025c0bd075a028c18084d9017a028c02581f317d202cc0618cb1033d030e062919d025902f600c80bc817f0c4424a40bd8a62136c26c86bd1a4d02ce04e81a109d100c601880a98c4a162411c80a8816300cc15e8e2a815f084c00440ab811e0aea054c60b185e183a051c149091e324c156812f0c4a048401a409d832604f2049c0611dd6104a044c1f30112002203bc31f2235019e033807681133bac172407792de26540e9899680cf0a7450189d68073146c60f400780ee001c04489931b82260403b8089132617044be809d012600e44c5800700c2019c4c687b312f619ec1a14089813a0224030409d807201dc003883d0772049446882c481270184033898d00e31794004403989b2261c003806100ee019c4c68623186a264c2f180890a1e070c4c44007803201844c2803900ee01c4033898d0126262c28b83e70766206c0038c3b0116261a04bc2ad1449001e030898100ce263430a807700e219b417d897d0cf6417c8068551000e14dc14781111311024e4c284dd0073019c4c680610c2a01dc038866d1326178c87f87f90f9a146c4c38125007101de033898d00c201dc251898700e2022e1a480088113019c4c6861500e2178c650407792da01c4033898d001201dc2f3867300c2185475284d9131501de4c98019130225b4033898d00c21854004866d0f82137c4c540718032260418f897f064e25b41578325061225ea033c06709ba262c0338077130e0ee4337806109ce17542f58009131e11ac044896d00e2022c4c2861706c1022e033807709ce02244b6807100c2262c00486950bd617544c3866f0772024c30c808b12f5024e2358361131d01c6193807081130184044806709ce01dc00486990baa0ee44c3857b0c42024c4c28389128626240f083650f61024e03384e70d3244ca045c57b0f921c4414b40898c2e18644c284fd12f501de26d806680e300644c0406780d2264a01ec0770079018600c8a8b00c201c4532406180c2170456a406180c2006454540618d160184563833b0d7a01c453282ad1c1220043e58067132207643a08a791ef22afc24b8841128617f460b40678d16019a03dc627072901d61e3809c80d70c94035400f8c72003a039c399029901b616c842680d7186412c40358b0200d2030c99100c21374036406780da2642030c06109ba2b52030c06700c22ad44c88019151601ac5328df50a96228c44f82331c121fe43b290fd157e348c608814b14f23ecc18f886b023a2f2c13b81d5039621c2030c06700322a2c4c880611b9e2992033c06714ca0064545807180c22642033c07300e2136455a82fb15aa08cc033850f03862afa033ce090ff200645458a5102ae019c566407380322a2c0388a51064a136455a8aa90696146c17d890915a901c617d8ad500d20bec56a823309b22ad456684fd11722aa2036cad5139e19cc0368ab50a3a1fbc0388e09157e1fe43d68dd300d22b34176838f14a208a4554406d95aa01cc56681a1055a01b40908127114a123c3448daa80e7053c56a406d80da273a038c9cf00d201b656681a1046636e44468a8a80c301840ec8ac700e601ae03081d9158e07344e7833b0cf60b2426e81c715aa0c0408e853700d601f464286f1028a0c143488d23157d01ae4528331190207240878691157d01860358ac700c201c455a8a7900da) (ReplayFast.packedGroup 6 0x4034892e804f1e7c013888e806741643398000805f38240004027810e020430d8f52804b006444140158d663dd43168e391139004e03480018032220c0008013039a20ea009c001064e22a40418081002a32640c188970a3a004a00ac7250ef23714000c00110b9004e26f888e801707340034003810602147d940019152006426e85c100023c64000800302b20abc009800b024634cc0378681002a225c0ec883a802b01fc0438081010a342c68a824106260e0469a400380020abc00580030106021c04084611a520c744ae8241002a047c091883b004a393467880ab014d00960ec8896802b252c00a86ad0d56377c44940138002170419e400b8002002c009833d11ed004e00588cf11f2020c04384f30a721ee2005c8f90002021c17d800b11ee32c45e9810f0d6223d2005c2b50106021c0408c0502c20cb41958e7319f60fc461e400180020bec000800b0106021c0408d43005e39ca000c00b0006021c0428331006a00044588f5511da0a4c0198f6a8003000c00580350662020c0438081010a3ecc3b4876d1cf23d546a58beb0e9e208c0c681891b7a3aec000905f004e004a000c083010a3ecc3b587bd010e14dc00088db09e6316446b40018a6e020c0428fb30eda208c3b587bd0ed21d3c3b3875f02e2021c33d88370c5a000446184f318b222f2000c2ab063e02b40008081010a01ac02d83b90a9a1284012405b8d4e184c30e820b085a257a01ac083010e22cc47188f9119e0c8487b876b0eda1ef441184f320be23dc29b8c588017000c041800b0a6e170401a88b311c6233c19090f72226417a01ac5c1001614dc001808301020214009887f1f66311c3b4867b0e9e009e03588e08027020c042808f1161002e0428013004e002c0408d2d031a26cc1988f568027000c04180850026230c45988b11f661d943b98bef107d004e0408085002629cc471853911d223b403587510f461b041f788e48027000c009853901060214190830d0ed21e8401a88f711f60fbc36088f2806b020c0428321061a1da43a78081006301ac030402f831a26ca013c00b000618142d58607004e00bc0188c1d113a3ea42d240318c02063c2de402f804e002c42480811a9d009e001800b004e333406786070c0a00bc1839159112900be067860722161a0418a4027805e009c001800b054e000c00988490062153c01a80cf01021a0468887df048500d6040815b036202a43228d0c806302046a6402f804e1804001800b031e1abc30386050b561a6460e889d005b18bc03040278c0e180400186050016004c016818f0312203c3578dd5004e153c34e8fae804f009c054815b1bde3b02016c00b0d02000c00986070c0a020442a8d650a9e34640d887df019e0c52013c6990825002e0138605004e000c04180810c02181c0058d051d1a00c44078e871baa39bc322802e8017009c00185ab005a002c019c27b053d002e019880f001602ec05c8083010233d46848d0719f21b7c2d382188067203c04180810d3e33ea016c0270c0e18040018083005a3a2c018802f1baa39b43218e8901061a7c73a40318006004a016c0270c0e000c009802d005f02a42938fc4805b153c234802f005a23cc29c830711ed00be45b83070a7222f2016c081010a01d2013c027010a020c73387e50006203c1538e630166396a013c083010a39943f2800308aa203c731807f01060214009854f1c8a030472f40138106020404288f914e6230c7d987690e9e01ac4ac4003804e004c00189f50102021c0428d2b0f12352a013c0310026000c040808701aa27d44238d4a8007000c018802f005a0354069833500660fac013402d8d0200b2019c0130106020467e402d8f66000c018802f094a009c01880130106020467e82d719f5000e01780130106020401681bd036e07044fa8299033206746788ce7203633fc86b840d17e6000c681402d805e00c400984110d0227d4199915905b600b433485490102021c06a845b08ae160444e856704463492018c01305e500be312801300fe08d427b40138026028412280ad016a02dc05c8083010e02140178031006a00cc47c891b127a29cc30b85111f66016c3b5864f1aad00ce041808701020214019879d012900d60098ed48063020c0438959129202a427985390f7a208482f88e1056a3b2a017c013005e149c01a809b11f6020c042831b11da3ecc3b587cb09b600c47e2409b8142020c042831b0136398c73d825b050a3544088409b88d611a44804035901e4602017c0130136028448d89590c2e0c6c293802f11f201fc041808514e60c7c7d9876d10463dd444e83f30b0200d40c28cdb0a6e31cc82f88da806b18940418085047208f45eb8e5f1aa21a9c15183b8805f23e403f8083010e2f642838505093e124424e8537077202c422f8a728027030c3548013005e056c0af809b006a182430782390a8a0ac2018c9370a6e268442c402f802606240c680a1048a05c4041808701020214017816f006200cc3ce80a9012b101447988e5012a2452054c083010e021447d88ed1292025662f8fb28067020c04290dd006623dc7d988e880671edc041808709e500c60568001016a02dc05c8083010e23e448d8959127a29cc30b851100b619bc5ee8bd502322f42017c01301861aa404d815d006a0542013c16f20361a046e384d7094a)) (q (ReplayFast.packedGroup 6 0x5400f802b004619b419d8623186a402c009802f064a136c006402f8046005461a802f0c5a007c19d801305922c4c3178b110cfe38dc379822b040638547c08ae30d3640d2017c01f0046292441b881b005e055a00fc01f06762a843d98014803f008c00f851b09b62ab200fc33b00c2186c1fb8015048a19ec16480bd003e0114019804f14e100ce336831f0f9a1fcc3ae90dd00c900c62c884df155900be26d83b88057187430a8b12804f177c0044023958201a40308abb0032008c0098a2d1582003c2f186730d1a1fe43fb87651fee1d6c5418a5f106e3dd431680650055008e5608abb0bc62b0455d86730c2a1c7c346862d10061dec0118043004e4454015ca711b0e2af2013c625002a003c5608673004200645b78b730b0238e437982032036174c0fd84f51501008e00c8a83158219cc34688030ef6389c524401b8c5a18bc013401580562b0426d8019001200544e38abb15062ab41aa8007039a0e340898bcd1b89004e0098abe802b00bc3148015128a194c3bf8023024e012a00ac061005e393c018807b0582003c00a805103ad005601780310c5200cc00d83b90032002400a8a8315723bac1c140338032003c2fa8862806300bc0188009006a00dc0198aac806f185c55040358baa177c6898abc806719bc00a87cd103600bc0198051006a3dd45db40358cde119c1c4803908120a3c04886ca806700ac560403187b62ec428f8a2a805f00ac00a80298032003c560806114be2a0c00985290cf623bc55e862d0bd619fc014402b8056003c0d0402b80d22aea00ac015157600ac0178ac0805700ac81a81a1138e0c9c194802b05f2000c578402f805e2a0c19389c6805f00ac17f9034802b0054015c24700560c8c00c8a088057006459f4015938e04c41948a4880030b240d08a87000200540308643179500561648015064e0cfc6b58774802b06844e54001805e0b240d086770cd61a3483986d90ff21fdc40187fb0c5a1d6c3bd8001067e194446483271b0e28ea000c9cb04e614dc223862d064e37140d480e7000218dc31f827500562a942eb8aba80031dbc3e180150002017c167402f90620182015c5130f990076003801d001100a62bc84530b9d008e1cb802a803b02fc0fe82e507b20f3401b8c128003000443b401580021bf2007c009002a00bc00786ef00520bec01a85f505be083a00ac6ef05f600bc007801d0052052400c80330f7e086c01a80310bea15ac31080070046188c1568b2306b2083c25881270242005201ac01d00661efc31186ef05f6003c4da80330d0e00bc2c085cd089e11f2019c6ef00520bec007802f042600642fb85af00d218a466b82a7067100a637782fb003227e200ec6ef05f6003c01782ad003213846af80a303e60b1486b801d007a09f424185a10bed007604e80690065003e00e802f055a00a434380350af21bbc17d82e30ba6254488c80690292241c2598aed1156317415b8287001e04ec06b403580521a1c00e82ad003200d4023906700aa03ec24584b30cd203b44ce4047806a0bec2fb4035805200bc00e82ad0d0e446401a82e30b02351a01ac5cb058500a601a802909b6011a014c2ad058a00d400e82ad00520bc40244029805200d42f89071003a00bc156801900a60b7c1a982ef0fae120426c848a80a70ab4855801d006a0ab41738049a232172a01ac01d055a15ec261401d8dde0bec00e85f5003a1bbc17d82ad00321a1c01a817b0092394c10f85b700aa0ab400c85f704c603fc387404985f600640bd80550d0e0ab46ba82dd0bee15e41068073223231743884035829200bc377801d006a0ab46b086870baa0bec00c9119091601a402988ab038a317448e862d19ae018454683ed04e100d602a8687003200d450c81290af203fa01ac0550d0e0ab409084b3006a0bdc6ba899c806b1a1c15685b70cd100ce04e8067009213a200ec2ad003a1a1c88c82c500aa12e4670401d855a051c377802f055a0074344803505ee088c0638032806b007415680191aea00ce16282fb0d12138415680550202135c2ae848b10d230da018c2330be500be017837f012d00be37782fb00a600640188353005e0f12018c689055a133426082f700620f1406a810680630ab42668f0b0b86394a017c2ad198d009e71b8ad2804b081c3548282803f2a841c78aac802728b45244003855e34e411d91bd1e1a40d2000c00100061fe40194003805e000c3a6802501020214030806b10f1000e001823b0026009419d80010d1601fc67682af1d9604bc7818bf5061640d43bf82e10dea36aa001c87f0eca000a00ac2e11b55000e0018024802700040128013004e1fdc7fb80310eca020c04286731f66239c11d8015126d004e01380310026021c041877118ea1d94012833b0002021401a801f122a0c6c0644035810e020c3b88c750eca00940008085006a25047d9802111d20ad411d830b073d00d6132803500b6199c32682c480b70fbc2928dd902ce085408482c4806b009419d87b28063004c44780350e9a009404080850062021c041877118ea1d940128085116e22f47d988b102c6232c430861502f900d63a6802501020214463806b12bd009e00080250cd6009c01a851b00b601a446383251dfd016e04380830ee200d463a83f70eca009419d800101060214034801f12820c6c7d988ea806b) (q (ReplayFast.packedGroup 6 0x8403b4005828a01f40388c9e8007005401d804f002a010c007802900fa006c63b8f6d07722abc02e804a800300cc001801500c200cc007803d00fa006c1dc8017000200140388ac3003e007453a40058012003c6df8ebf0022001402b91df0936130a00bc061001e006c013803d006636fc0188037005a3f2402d80551d7e349c00b819700ad00de00a83b9006d009e00a83b9004e00de53b8037158a007618f801c8067018400a80510016006c24c8363077200fc0198d17003e00bc190808a806700541dc8033009a292a028c01500c2003c01d800b0052006c1dc80510e0e014c00e8a4a80a70a4c5f18d1680a300541dc8043005e00cc190861907d20eaa026c7071c01012e0ec87451b85001615f8004806b00d4002403180620012004c005006a0014004856b00ce00c48e180628013139c00d824b009a14cc024818b009601f4584806502ee0022026c00f000a002c00a84e7006245e403e83a1007a0134028805900be327a028cc9b00a63f1a026cfb5192a01747dc400d809a0032027c04300a2291a025c04f009501960028035015d00660df8019007901461498060807f010c53780651c69006600c803e8003014400040678032463a032c0190a11018e00c8bc880b7006425a405780323bc202ac01922d1013e00c88dc809b0064499404380322a02020c019137d00f600c833080770064153403980322a1201bc019151100d634f80008067006452040318d3a0002017c01914d100ae0078028804b0064000800f000a002c014807d00360ee45578a731936001c542869f1f8e016c0298fbd099a388c0a081430dee12b2011c01914ad008600d83b8803b013c145401380fa309a004c009002600740108053009a30fa010cfd109d639fa00ec05d00b20082009c01300ba01646544013997e014c7ea400980ca37ac02f8068800b00042e08001002600a403e8c85002a008c7c280051f1601740048f8f1f0e13342f583c11c262bac4408006800b007400980150052008c7c28025000a0064015801b054a120c20e8d3d1ec2010477b4025800208840128ece8047004c014807d190a006c04c805f1f0e3e2c1e18480802700a403e8c8500160064015801b002a0ee40098f8500be2a2453b8ac5066e001a009c02900fa008c7c380190036404c26688dd0025008e014807d190a002c00c802b003600245448a77158a0c7c00a83b9004500ae014801d0b46089c002802b1f2236142d38fa91f1e16c42f8402b8b4600ac22c863c805701f464285a31f0e00242468f8a80530064014401d800e006400d87df01a20074014c00b0661007603e806a80371374000400b800200c4017802b00520abc00c800f09ba093c00581f31dd640d434e803d0066007402a801a8067106c20c86ae80370004340824f002a006c08286d509ad00c6000802909ba00c4017802b0032002c044403180021374241402f80020abc017858703c500be00c800f00c60dc478c808d18b900ae015800109820abc7858f190d020df41b88019001e20cc24d8209085607a41e2402b800200a426e80190d020abc785837d0b020f144898df90216019a014c001055e1a7c160401b8cc612c4388400ba1ae3c62000c015003200a400d8035005e00040be8773064e002c1a0401b801e006c01d8032803700bc015801b006e00c428d8028806f0aac18f830306620004003830117ce1f3488d875d038e01f433d91ed0de1006e27e803900c20c7c4968e150456188c00d400180c2000430b80308003184c01b86150002010c02b857b0f9201ec09c8c6c80af15ec203823900ad019e0f98092807f027c127401589b6019c000801500e2018200ac019002a019c26d800f003217dc01c82a703ae3d9a00ac06709b600fc26c801480db312c0048eb880d73ab464286f1028a42546d9405780ae09a2034ce891fd213ac7f3406789b6003c0eb81ef058d012e0db804a809b32dc2758cbe80770ae41b882af009a019c607803b0ba1013603382af06e23c6481a8c0f023e01b4175808d0099019e26781d72069019666287fd1881009e013806080130f3c004405f87aa002202ec3d90011016e1e8800880b30f4c004405387ae0022027c46b0011012e2718548801b140c00640498a4e0032023c497001900f601e8008808b14e46ad400180022b3a00dc0010035010e00083ec8073000466b40378002258201ac00113a100ce0008a7a80630004555402f80022a32015c00114cd00a60008ab680470a2c0034021987213ac6524001801e000200ac6bd0ffd000603480010d16068400c805d001200042f390ff0ff21eb4010868b0bee068400c83a100462a7c1c680a5001a0cf419880148047179c345838b1f36303c15782d71f7100561d08fb88003005400c8001163e0c9418f8327004627ba000c015003200045438325063e008e526804f14e900565318e0910061dec00a801f08620cfa00fc019150d005600c80011c121fdc7fb88370c5a0064345830101d601642fb873880271bc4003400d801a0064541400d801a2aec011801300a21a2c52483250051004e00f8a5f00560cec55e80611eea18bc40f86d3002a004c03c8a48802b005427e859b15421754129800880572aec006c00d003f1704011400d94be00bc192801f0676004c006802b004619b4806803106ad00be00f8a48801b) (ReplayFast.packedGroup 3 0xd40038001021e004400580130002003c0178003060a01f400480048007004c00780230002000c00d80150226010408783b90072005c02480470019005e1558539008a04fc40e4013802a0004001811300c200240078013060a005c230812b0cde043c00c8199033645b4285852d009214cc68b8487003a132475e8539099a01b42418024803b043c0ec8a7314962a8c18f816d045a2b0a00cc00f137626f433d82ab05a61d7c3ba8c9d0036015a00bc00f0031004e004800100fa00ac0024011801e3c6401e4005855204fc0a2801280070054000810f000605b4007806109322ac400580150c2a010c01e8a6f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31355 : (runProg 6 (evenMask 217) (s31355,get4 s31355 0) p31355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h63 h64 h72 h76 h82 h84 h90 h94 h100 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31355 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R Z4976 u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1937,Z6729,Z1937,Z1937⟩,⟨(R u117 Z2755 117),Z7219,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4136 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5117 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z6836,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7375,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4471 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5252 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2342 u125 125),Z6926,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3413,(R Z7540 u82 82),Z3413,Z3413⟩⟩,⟨⟨Z675,(R (R (R Z4755 u20 20) u76 76) u84 84),Z675,Z675⟩,⟨(R u65 Z1704 65),(R Z5658 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7068 u82 82),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3632,Z7720,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),Z5002,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1966,(R Z6750 u82 82),Z1966,Z1966⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7259 u31 31),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z293,(R (R (R Z4178 u20 20) u84 84) u120 120),Z293,Z293⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z5140 u20 20) u84 84),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2136,(R Z6855 u31 31),Z2136,Z2136⟩,⟨(R Z3119 u122 122),Z7428,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u90 Z476 90),Z4532,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1509 62),(R Z5440 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2377 126),(R Z6961 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,(R (R Z7588 u28 28) u31 31),Z3452,Z3452⟩⟩,⟨⟨(R Z704 u94 94),(R Z4832 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1759 u100 100),(R (R Z5690 u100 100) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2612 u82 82) u122 122),(R Z7097 u28 28),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3675,(R Z7751 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3984 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1067 117),(R (R Z5060 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1993 7),Z6777,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2884,Z7285,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z316 7),Z4226,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5170 u20 20) u84 84),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6876,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3318,(R Z7460 u31 31),Z3318,Z3318⟩⟩,⟨⟨Z548,Z4627,Z548,Z548⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5514,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2423 u43 43),(R Z6994 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3506,Z7615,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1805 107),(R Z5750 u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2652,Z7145,Z2652,Z2652⟩,⟨Z3754,(R Z7782 u31 31),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4055,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R (R Z5095 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2036,(R Z6804 u82 82),Z2036,Z2036⟩,⟨(R u121 Z2957 121),Z7337,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4359 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1374,Z5225,Z1374,Z1374⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6898,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3355,Z7486,Z3355,Z3355⟩⟩,⟨⟨Z635,Z4688,Z635,Z635⟩,⟨(R Z1656 u94 94),(R Z5587 u100 100),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2489,Z7026,Z2489,Z2489⟩,⟨Z3579,(R (R Z7688 u28 28) u31 31),Z3579,Z3579⟩⟩,⟨⟨Z784,Z4930,Z784,Z784⟩,⟨Z1893,Z6469,Z1893,Z1893⟩,⟨Z2674,Z7181,Z2674,Z2674⟩,⟨Z3824,Z7830,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z4983,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1950,Z6735,Z1950,Z1950⟩,⟨(R (R u117 Z2766 117) u125 125),Z7232,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4146 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5122 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),(R Z6841 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7390,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4486 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5260,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2347 u125 125),Z6931,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3424,(R Z7547 u82 82),Z3424,Z3424⟩⟩,⟨⟨Z680,(R (R (R Z4760 u20 20) u76 76) u84 84),Z680,Z680⟩,⟨Z1723,(R Z5665 u100 100),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7072 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3644,(R (R Z7735 u28 28) u31 31),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3903 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z5009 u120 120),Z969,Z969⟩,⟨Z1972,Z6756,Z1972,Z1972⟩,⟨(R u126 Z2816 126),Z7266,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4183 u20 20) u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1235,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1235,Z1235⟩,⟨(R Z2160 u44 44),Z6860,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z3201 126),Z7442,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4560,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1520 62),(R Z5447 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2386 126),Z6975,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,(R Z7592 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4842 u76 76) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1763,(R Z5696 u100 100),Z1763,Z1763⟩,⟨Z2623,Z7104,Z2623,Z2623⟩,⟨Z3696,(R Z7758 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4002 u76 76) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1078,(R (R Z5065 u20 20) u84 84),Z1078,Z1078⟩,⟨(R u71 Z2007 71),(R Z6783 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2899 u64 64),(R Z7298 u31 31),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4232,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R (R Z5176 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6885,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3323,Z7466,Z3323,Z3323⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4639 u120 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1637,(R Z5522 u100 100),Z1637,Z1637⟩,⟨(R Z2451 u127 127),(R Z7002 u31 31),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3522,Z7631,Z3522,Z3522⟩⟩,⟨⟨Z761,(R (R Z4914 u20 20) u84 84),Z761,Z761⟩,⟨Z1821,Z6005,Z1821,Z1821⟩,⟨Z2658,Z7150,Z2658,Z2658⟩,⟨Z3760,(R Z7796 u31 31),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4084,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5102 u20 20) u84 84),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2044,Z6812,Z2044,Z2044⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7346,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4391,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1378,Z5233,Z1378,Z1378⟩,⟨Z2308,Z6909,Z2308,Z2308⟩,⟨Z3373,(R (R Z7503 u31 31) u82 82),Z3373,Z3373⟩⟩,⟨⟨Z647,(R Z4722 u120 120),Z647,Z647⟩,⟨(R u1 Z1666 1),(R Z5593 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2497 108),Z7046,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3594,(R Z7698 u31 31),Z3594,Z3594⟩⟩,⟨⟨Z800,(R Z4954 u100 100),Z800,Z800⟩,⟨Z1899,(R Z6545 u28 28),Z1899,Z1899⟩,⟨Z2683,(R Z7193 u31 31),Z2683,Z2683⟩,⟨Z3830,Z7846,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),(R Z4991 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1955,Z6740,Z1955,Z1955⟩,⟨(R (R u117 Z2771 117) u125 125),Z7243,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z247,(R (R Z4152 u20 20) u84 84),Z247,Z247⟩,⟨Z1191,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1191,Z1191⟩,⟨(R u121 Z2115 121),(R Z6846 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7406 u82 82),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z447,Z4514,Z447,Z447⟩,⟨Z1485,Z5287,Z1485,Z1485⟩,⟨(R u62 Z2356 62),(R Z6937 u31 31),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3430,(R Z7558 u82 82),Z3430,Z3430⟩⟩,⟨⟨Z689,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z689,Z689⟩,⟨Z1734,(R Z5670 u100 100),Z1734,Z1734⟩,⟨Z2586,Z7077,Z2586,Z2586⟩,⟨Z3651,(R (R Z7740 u28 28) u31 31),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3947,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1046 u53 53),(R Z5018 u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1976,Z6761,Z1976,Z1976⟩,⟨Z2831,Z7272,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z305 7),Z4199,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5151 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2166 108),Z6866,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7446 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z514,Z4568,Z514,Z514⟩,⟨(R Z1601 u127 127),(R Z5452 u100 100),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2393 126),(R Z6983 u31 31),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,(R Z7598 u31 31),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4856 u76 76) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1768,Z5709,Z1768,Z1768⟩,⟨Z2634,Z7123,Z2634,Z2634⟩,⟨Z3712,(R Z7769 u31 31),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4022 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z6787,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),(R Z7309 u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4324 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R Z5184 u20 20) u84 84) u120 120),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u107 Z2226 107),Z6889,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3333,Z7472,Z3333,Z3333⟩⟩,⟨⟨Z615,Z4650,Z615,Z615⟩,⟨Z1641,(R Z5527 u100 100),Z1641,Z1641⟩,⟨(R (R Z2475 u44 44) u64 64),Z7009,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3533,Z7641,Z3533,Z3533⟩⟩,⟨⟨Z772,(R (R Z4919 u20 20) u84 84),Z772,Z772⟩,⟨Z1828,Z6145,Z1828,Z1828⟩,⟨Z2663,Z7156,Z2663,Z2663⟩,⟨Z3776,Z7803,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4102,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),(R (R Z5107 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,(R Z6819 u28 28),Z2052,Z2052⟩,⟨Z3018,(R Z7355 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),Z4426,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,Z5239,Z1387,Z1387⟩,⟨(R Z2318 u61 61),Z6917,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3380,(R Z7514 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z652,(R (R Z4739 u76 76) u100 100),Z652,Z652⟩,⟨Z1680,Z5609,Z1680,Z1680⟩,⟨Z2504,Z7051,Z2504,Z2504⟩,⟨Z3614,Z7706,Z3614,Z3614⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R Z4963 u120 120),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨(R u117 Z1911 117),Z6714,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7197,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R Z4996 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1961,Z6745,Z1961,Z1961⟩,⟨(R u62 Z2787 62),(R Z7251 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z270,(R (R Z4164 u20 20) u84 84),Z270,Z270⟩,⟨(R Z1207 u20 20),(R (R (R Z5133 u20 20) u84 84) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6850 u31 31),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u108 Z3114 108),Z7416,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z462,Z4526,Z462,Z462⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5419 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2364 62),Z6945,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3443,Z7572,Z3443,Z3443⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4801 u76 76) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1755,(R (R Z5684 u100 100) u120 120),Z1755,Z1755⟩,⟨(R Z2607 u122 122),(R Z7088 u82 82),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3665,(R Z7745 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1056 117),Z5040,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),Z6771,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2863 117),Z7278,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z309 7),Z4212,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),(R (R Z5165 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2177 108),Z6871,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3303 126),(R Z7454 u31 31),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4582,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1605 u127 127),(R Z5509 u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2404 63),Z6987,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3500,Z7609,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4904 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1789 u43 43),(R Z5729 u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2645,(R Z7132 u28 28),Z2645,Z2645⟩,⟨Z3735,(R Z7774 u31 31),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4039 u76 76) u120 120),Z88,Z88⟩,⟨Z1100,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1100,Z1100⟩,⟨(R u71 Z2022 71),Z6792,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z7326,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4340,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,(R Z5210 u100 100),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6893,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3341,Z7478,Z3341,Z3341⟩⟩,⟨⟨Z628,(R Z4663 u120 120),Z628,Z628⟩,⟨Z1651,(R Z5548 u120 120),Z1651,Z1651⟩,⟨(R u108 Z2481 108),Z7017,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3550,Z7660,Z3550,Z3550⟩⟩,⟨⟨Z777,(R Z4925 u100 100),Z777,Z777⟩,⟨Z1837,Z6269,Z1837,Z1837⟩,⟨Z2668,Z7164,Z2668,Z2668⟩,⟨Z3786,Z7815,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4123 u20 20) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R (R Z5112 u20 20) u84 84) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,Z6831,Z2058,Z2058⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7364 u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z402 1),Z4443,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1421 90),(R Z5247 u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2330,Z6921,Z2330,Z2330⟩,⟨Z3386,(R (R Z7524 u28 28) u82 82),Z3386,Z3386⟩⟩,⟨⟨Z657,(R Z4749 u76 76),Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z5653 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z7061,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,Z7712,Z3618,Z3618⟩⟩,⟨⟨(R u1 Z817 1),Z4969,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,(R Z6722 u31 31),Z1925,Z1925⟩,⟨(R u117 Z2746 117),(R Z7209 u82 82),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4979 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1945,Z6731,Z1945,Z1945⟩,⟨(R u117 Z2758 117),Z7220,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4139 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5119 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z6837,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R u121 Z3048 121),Z7377,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4472 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z5253 u100 100),Z1447,Z1447⟩,⟨(R Z2344 u125 125),Z6927,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3415,(R Z7541 u82 82),Z3415,Z3415⟩⟩,⟨⟨Z676,(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),Z676,Z676⟩,⟨Z1706,(R (R Z5660 u100 100) u120 120),Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z7069,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,Z7722,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z5004,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1968,Z6751,Z1968,Z1968⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7260 u31 31),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4179 u20 20) u84 84) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1232 u72 72) u120 120),(R (R Z5141 u20 20) u84 84),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨Z2145,Z6856,Z2145,Z2145⟩,⟨(R u62 Z3192 62),Z7436,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4542 u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1510 62),(R Z5443 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2380 126),Z6964,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,(R Z7589 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z705,(R Z4836 u76 76),Z705,Z705⟩,⟨(R Z1760 u100 100),(R Z5691 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2613,Z7100,Z2613,Z2613⟩,⟨Z3677,(R Z7752 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3990 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R (R (R Z5061 u20 20) u84 84) u100 100),Z1070,Z1070⟩,⟨(R u7 Z1995 7),(R Z6779 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2885,Z7290,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z317 7),Z4227,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5172 u20 20) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6877,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3319,Z7461,Z3319,Z3319⟩⟩,⟨⟨Z551,Z4628,Z551,Z551⟩,⟨(R (R Z1630 u31 31) u64 64),Z5515,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u107 Z2428 107),(R Z6995 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3517,Z7616,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4910 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1808 107),(R Z5765 u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2655,Z7146,Z2655,Z2655⟩,⟨Z3756,(R Z7784 u31 31),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4056,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5096 u20 20) u84 84),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2038,(R Z6808 u28 28),Z2038,Z2038⟩,⟨(R u121 Z2961 121),Z7338,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4371,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,Z5227,Z1375,Z1375⟩,⟨Z2295,Z6899,Z2295,Z2295⟩,⟨Z3357,Z7488,Z3357,Z3357⟩⟩,⟨⟨Z641,(R Z4700 u120 120),Z641,Z641⟩,⟨(R Z1658 u94 94),(R Z5588 u100 100),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u108 Z2491 108),Z7029,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3589,(R Z7690 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z787,Z4931,Z787,Z787⟩,⟨(R Z1894 u53 53),(R Z6497 u31 31),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2677,Z7182,Z2677,Z2677⟩,⟨Z3825,Z7831,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z4984,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,Z6737,Z1951,Z1951⟩,⟨(R (R u117 Z2767 117) u125 125),Z7240,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4148 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),(R Z6842 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3071,Z7391,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R Z4490 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5262,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2348,Z6934,Z2348,Z2348⟩,⟨Z3425,(R Z7549 u82 82),Z3425,Z3425⟩⟩,⟨⟨Z682,(R (R (R Z4761 u20 20) u76 76) u84 84),Z682,Z682⟩,⟨Z1724,(R Z5666 u100 100),Z1724,Z1724⟩,⟨Z2560,(R Z7073 u31 31),Z2560,Z2560⟩,⟨Z3645,(R (R Z7736 u28 28) u31 31),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3914,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5013,Z1023,Z1023⟩,⟨Z1973,Z6757,Z1973,Z1973⟩,⟨(R u126 Z2818 126),Z7267,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,(R (R Z4184 u20 20) u84 84),Z298,Z298⟩,⟨(R u57 Z1248 57),(R (R Z5146 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2161,Z6861,Z2161,Z2161⟩,⟨(R u126 Z3202 126),Z7443,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z493,Z4564,Z493,Z493⟩,⟨Z1590,(R Z5448 u100 100),Z1590,Z1590⟩,⟨(R u126 Z2388 126),Z6976,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,(R Z7594 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4843 u76 76) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u100 100),(R (R Z5699 u100 100) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2629,Z7112,Z2629,Z2629⟩,⟨Z3707,(R Z7760 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4006 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R (R Z5066 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u71 Z2010 71),(R Z6784 u31 31),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2900 u64 64),Z7300,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4243 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,(R (R Z5178 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6886,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3326,Z7468,Z3326,Z3326⟩⟩,⟨⟨Z599,(R Z4640 u120 120),Z599,Z599⟩,⟨Z1638,(R Z5524 u100 100),Z1638,Z1638⟩,⟨Z2454,(R Z7003 u31 31),Z2454,Z2454⟩,⟨Z3524,(R Z7634 u31 31),Z3524,Z3524⟩⟩,⟨⟨Z764,(R (R Z4915 u20 20) u84 84),Z764,Z764⟩,⟨Z1822,Z6009,Z1822,Z1822⟩,⟨Z2659,Z7152,Z2659,Z2659⟩,⟨Z3762,Z7798,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R (R Z5103 u20 20) u84 84) u100 100),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2047,Z6813,Z2047,Z2047⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7347,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4399,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1379,(R Z5235 u100 100),Z1379,Z1379⟩,⟨Z2310,Z6910,Z2310,Z2310⟩,⟨Z3375,(R Z7506 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z649,(R Z4724 u120 120),Z649,Z649⟩,⟨(R u1 Z1672 1),(R (R Z5595 u100 100) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2498 108),Z7047,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3595,(R Z7699 u31 31),Z3595,Z3595⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z4958,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨(R u117 Z1900 117),(R Z6577 u31 31),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2694,Z7194,Z2694,Z2694⟩,⟨Z3833,Z7852,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4992 u100 100),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1956,Z6741,Z1956,Z1956⟩,⟨Z2772,(R (R Z7248 u28 28) u31 31),Z2772,Z2772⟩⟩,⟨⟨Z267,(R (R Z4160 u20 20) u84 84),Z267,Z267⟩,⟨Z1197,(R (R (R Z5130 u20 20) u84 84) u100 100),Z1197,Z1197⟩,⟨(R u121 Z2117 121),(R Z6847 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3103 108),(R Z7409 u82 82),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z453,Z4516,Z453,Z453⟩,⟨Z1487,(R Z5289 u120 120),Z1487,Z1487⟩,⟨(R u62 Z2358 62),Z6939,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3434,(R Z7559 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z691,(R (R (R Z4766 u20 20) u76 76) u84 84),Z691,Z691⟩,⟨Z1743,(R Z5680 u100 100),Z1743,Z1743⟩,⟨Z2587,Z7079,Z2587,Z2587⟩,⟨Z3656,(R Z7741 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3955,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1049 u53 53),Z5031,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1977,Z6762,Z1977,Z1977⟩,⟨Z2832,Z7273,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z306 7),Z4203,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5152 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2171,Z6867,Z2171,Z2171⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7447 u28 28),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4570,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1602 u127 127),Z5481,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2394 126),Z6984,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3491,(R Z7599 u31 31),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z736 71),(R Z4883 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1771,Z5710,Z1771,Z1771⟩,⟨Z2640,(R (R Z7128 u28 28) u31 31),Z2640,Z2640⟩,⟨Z3713,(R Z7770 u31 31),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4026 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1086,(R (R Z5071 u20 20) u84 84),Z1086,Z1086⟩,⟨(R u71 Z2018 71),Z6788,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),(R Z7314 u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4328,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5185 u20 20) u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u107 Z2230 107),Z6890,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3335,Z7474,Z3335,Z3335⟩⟩,⟨⟨Z620,Z4652,Z620,Z620⟩,⟨Z1642,(R (R Z5529 u100 100) u120 120),Z1642,Z1642⟩,⟨(R (R Z2477 u44 44) u64 64),Z7010,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3545,(R Z7646 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z774,Z4922,Z774,Z774⟩,⟨Z1830,Z6149,Z1830,Z1830⟩,⟨Z2665,Z7158,Z2665,Z2665⟩,⟨Z3778,Z7806,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z163,(R Z4110 u120 120),Z163,Z163⟩,⟨(R u7 Z1139 7),(R (R Z5108 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,Z6822,Z2053,Z2053⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7356 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z395 1),Z4427,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1389,Z5240,Z1389,Z1389⟩,⟨(R Z2319 u61 61),(R Z6918 u82 82),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3382,(R Z7516 u82 82),Z3382,Z3382⟩⟩,⟨⟨Z653,(R Z4740 u76 76),Z653,Z653⟩,⟨(R u65 Z1689 65),Z5627,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z7056,Z2507,Z2507⟩,⟨Z3615,Z7707,Z3615,Z3615⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4966,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u117 Z1914 117),Z6715,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7199,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R Z4997 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1962,Z6746,Z1962,Z1962⟩,⟨(R u62 Z2789 62),(R Z7252 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z290,(R (R Z4168 u20 20) u84 84),Z290,Z290⟩,⟨(R Z1208 u20 20),(R (R (R (R Z5135 u20 20) u84 84) u100 100) u120 120),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6851 u31 31),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3115,Z7417,Z3115,Z3115⟩⟩,⟨⟨(R Z464 u26 26),Z4527,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5431 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2365 62),(R (R Z6950 u31 31) u82 82),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3445,(R Z7578 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4810 u76 76) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1756,(R Z5685 u100 100),Z1756,Z1756⟩,⟨(R (R Z2608 u82 82) u122 122),(R Z7089 u82 82),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3670,(R Z7746 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1058 117),Z5042,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1987 7),Z6772,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2864 117),Z7280,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z310 7),Z4216,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1279 121),(R (R Z5166 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,Z6872,Z2180,Z2180⟩,⟨(R u126 Z3306 126),(R Z7455 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4584,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1606,Z5510,Z1606,Z1606⟩,⟨(R u63 Z2409 63),Z6990,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3501,Z7610,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4906 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1790 u43 43),Z5732,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2646,(R Z7138 u31 31),Z2646,Z2646⟩,⟨Z3737,(R Z7776 u31 31),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4042 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R Z5091 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z6800 u82 82),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7332,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4343,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,(R Z5219 u120 120),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6894,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3351,Z7480,Z3351,Z3351⟩⟩,⟨⟨Z629,Z4666,Z629,Z629⟩,⟨Z1652,Z5559,Z1652,Z1652⟩,⟨(R u108 Z2485 108),Z7020,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3572,Z7665,Z3572,Z3572⟩⟩,⟨⟨Z779,Z4926,Z779,Z779⟩,⟨(R Z1844 u44 44),(R Z6309 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2669,Z7165,Z2669,Z2669⟩,⟨Z3789,Z7820,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4124 u20 20) u84 84),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u71 Z1158 71),(R (R Z5113 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2078 u72 72) u100 100),Z6832,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7365 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4459 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1424 90),(R Z5248 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2334,(R Z6922 u28 28),Z2334,Z2334⟩,⟨Z3388,(R (R Z7525 u28 28) u82 82),Z3388,Z3388⟩⟩,⟨⟨Z660,(R (R (R Z4751 u20 20) u76 76) u84 84),Z660,Z660⟩,⟨(R u65 Z1698 65),(R Z5655 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7062,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3619,Z7713,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z823 1),Z4971,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,Z6724,Z1928,Z1928⟩,⟨(R u117 Z2749 117),(R Z7210 u82 82),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4980,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1948,Z6733,Z1948,Z1948⟩,⟨(R u117 Z2761 117),Z7221,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4142 u20 20) u84 84) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5120 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R (R Z6839 u28 28) u31 31),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7378,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4474 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1455,(R (R Z5255 u100 100) u120 120),Z1455,Z1455⟩,⟨(R Z2345 u125 125),Z6929,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3417,(R Z7544 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z677,(R (R (R Z4757 u20 20) u76 76) u84 84),Z677,Z677⟩,⟨Z1712,(R Z5661 u100 100),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z7070,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,(R (R Z7733 u28 28) u31 31),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3895 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),Z5005,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,Z6753,Z1969,Z1969⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7263 u31 31),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4180 u20 20) u84 84) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R Z5142 u20 20) u84 84),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R Z2157 u44 44),Z6857,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 Z3193 62),Z7438,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u90 Z485 90),Z4548,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1515 62),(R Z5444 u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2382 126),Z6965,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,(R Z7590 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4838 u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1761 u100 100),(R Z5693 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2619,Z7101,Z2619,Z2619⟩,⟨Z3689,(R Z7754 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3992 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R (R Z5062 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6780,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,Z7295,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z324 71),Z4228,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5173 u20 20) u84 84),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6881,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3321,Z7463,Z3321,Z3321⟩⟩,⟨⟨Z557,Z4630,Z557,Z557⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5519,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u107 Z2438 107),(R Z6996 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3519,Z7625,Z3519,Z3519⟩⟩,⟨⟨Z754,(R (R Z4911 u20 20) u84 84),Z754,Z754⟩,⟨(R Z1814 u100 100),(R Z5850 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2656,Z7147,Z2656,Z2656⟩,⟨Z3757,(R Z7786 u31 31),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4064,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R (R Z5099 u20 20) u84 84) u120 120),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2041,Z6810,Z2041,Z2041⟩,⟨(R u121 Z2962 121),Z7340,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4379,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1376,Z5229,Z1376,Z1376⟩,⟨Z2299,Z6900,Z2299,Z2299⟩,⟨Z3359,(R (R Z7491 u28 28) u82 82),Z3359,Z3359⟩⟩,⟨⟨Z644,Z4702,Z644,Z644⟩,⟨Z1659,(R Z5590 u100 100),Z1659,Z1659⟩,⟨(R u108 Z2493 108),Z7030,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3591,(R Z7691 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z788,Z4952,Z788,Z788⟩,⟨(R Z1895 u53 53),Z6525,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2678,Z7183,Z2678,Z2678⟩,⟨Z3828,Z7834,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z859 u82 82),Z4985,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1952,(R Z6738 u28 28),Z1952,Z1952⟩,⟨(R (R u117 Z2769 117) u125 125),Z7241,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4150 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5125 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),(R Z6843 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7396,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z436,(R Z4492 u100 100),Z436,Z436⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5265 u120 120),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u62 Z2351 62),Z6935,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3427,(R Z7552 u82 82),Z3427,Z3427⟩⟩,⟨⟨Z683,(R (R (R Z4762 u20 20) u76 76) u84 84),Z683,Z683⟩,⟨Z1726,(R Z5667 u100 100),Z1726,Z1726⟩,⟨Z2566,Z7075,Z2566,Z2566⟩,⟨Z3647,(R (R Z7738 u28 28) u31 31),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,Z5014,Z1028,Z1028⟩,⟨Z1974,Z6758,Z1974,Z1974⟩,⟨Z2825,Z7269,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),Z4195,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5149 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2162 u44 44),Z6862,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3207 126),(R (R Z7444 u28 28) u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z496,Z4566,Z496,Z496⟩,⟨Z1591,(R Z5449 u100 100),Z1591,Z1591⟩,⟨(R u126 Z2390 126),Z6979,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,(R Z7595 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4846 u76 76) u100 100) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z5700 u100 100),Z1765,Z1765⟩,⟨Z2632,Z7121,Z2632,Z2632⟩,⟨Z3708,(R Z7761 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4010 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1080,(R (R Z5067 u20 20) u84 84),Z1080,Z1080⟩,⟨(R u71 Z2012 71),Z6785,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2904 u64 64),Z7301,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4248,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1361,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6887 u82 82),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3327,Z7469,Z3327,Z3327⟩⟩,⟨⟨Z602,Z4642,Z602,Z602⟩,⟨Z1639,(R Z5525 u100 100),Z1639,Z1639⟩,⟨Z2458,(R Z7004 u31 31),Z2458,Z2458⟩,⟨Z3528,Z7636,Z3528,Z3528⟩⟩,⟨⟨Z770,(R (R Z4916 u20 20) u84 84),Z770,Z770⟩,⟨Z1824,Z6073,Z1824,Z1824⟩,⟨Z2660,Z7153,Z2660,Z2660⟩,⟨Z3763,Z7800,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z156,Z4096,Z156,Z156⟩,⟨Z1129,(R (R Z5104 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2048,Z6815,Z2048,Z2048⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7348,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z387,(R Z4411 u120 120),Z387,Z387⟩,⟨Z1385,Z5236,Z1385,Z1385⟩,⟨Z2313,Z6911,Z2313,Z2313⟩,⟨Z3376,(R Z7510 u82 82),Z3376,Z3376⟩⟩,⟨⟨Z650,(R (R (R Z4733 u20 20) u76 76) u84 84),Z650,Z650⟩,⟨(R u1 Z1674 1),(R Z5596 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2499 108),Z7048,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3596,(R Z7703 u31 31),Z3596,Z3596⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),Z4959,(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨(R u117 Z1903 117),Z6609,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7195,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R Z4994 u100 100),Z932,Z932⟩,⟨Z1957,Z6742,Z1957,Z1957⟩,⟨(R u62 Z2783 62),(R Z7249 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z268,(R (R Z4162 u20 20) u84 84),Z268,Z268⟩,⟨(R Z1203 u20 20),(R (R (R Z5131 u20 20) u84 84) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),(R Z6848 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3105 108),(R Z7413 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z458,Z4523,Z458,Z458⟩,⟨Z1490,(R Z5300 u120 120),Z1490,Z1490⟩,⟨(R u62 Z2360 62),Z6940,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3437,(R Z7568 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z693,(R Z4771 u76 76),Z693,Z693⟩,⟨Z1744,(R Z5681 u100 100),Z1744,Z1744⟩,⟨Z2589,Z7080,Z2589,Z2589⟩,⟨Z3661,(R Z7742 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z3967,Z35,Z35⟩,⟨(R u117 Z1053 117),(R Z5033 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1981 7),Z6764,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2834 63),Z7275,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z307 7),Z4210,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2173 108),Z6868,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7448 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4578 u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1603 u127 127),(R Z5485 u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2396,Z6985,Z2396,Z2396⟩,⟨Z3493,Z7605,Z3493,Z3493⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4886 u76 76) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1787 u43 43),Z5711,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2642,(R Z7130 u28 28),Z2642,Z2642⟩,⟨Z3715,(R Z7771 u31 31),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4030 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5088 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6790,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),(R Z7322 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4332,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R (R Z5190 u20 20) u84 84) u120 120),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u107 Z2232 107),(R Z6891 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3337,Z7476,Z3337,Z3337⟩⟩,⟨⟨Z621,Z4654,Z621,Z621⟩,⟨Z1649,(R Z5530 u100 100),Z1649,Z1649⟩,⟨(R (R Z2479 u44 44) u64 64),Z7011,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3546,(R Z7654 u31 31),Z3546,Z3546⟩⟩,⟨⟨Z775,Z4923,Z775,Z775⟩,⟨Z1831,Z6209,Z1831,Z1831⟩,⟨Z2666,Z7160,Z2666,Z2666⟩,⟨Z3780,Z7809,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4112 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),(R (R Z5109 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,Z6823,Z2054,Z2054⟩,⟨(R u57 Z3020 57),(R Z7357 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4431,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,Z5241,Z1391,Z1391⟩,⟨(R Z2320 u61 61),Z6919,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3384,(R Z7520 u82 82),Z3384,Z3384⟩⟩,⟨⟨Z654,(R Z4745 u76 76),Z654,Z654⟩,⟨(R u65 Z1692 65),Z5632,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z7058 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z7709,Z3616,Z3616⟩⟩,⟨⟨Z811,(R Z4967 u100 100),Z811,Z811⟩,⟨Z1919,Z6716,Z1919,Z1919⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7200,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R (R Z4999 u100 100) u120 120),Z943,Z943⟩,⟨Z1963,Z6747,Z1963,Z1963⟩,⟨(R u62 Z2790 62),(R Z7254 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z291,(R (R Z4171 u20 20) u84 84),Z291,Z291⟩,⟨Z1210,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1210,Z1210⟩,⟨(R u121 Z2126 121),(R Z6853 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 Z3116 108),Z7418,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z465 u26 26),Z4528,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5435,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2367 62),(R Z6953 u82 82),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,Z7581,Z3446,Z3446⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4814 u76 76) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1757,(R Z5687 u100 100),Z1757,Z1757⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7090 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3671,(R Z7748 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1062 117),(R (R Z5058 u20 20) u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1990 7),Z6773,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7281,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4223,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),(R (R Z5167 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2187 u122 122),Z6873,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7458 u31 31),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z540 u76 76),Z4623,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1620,Z5511,Z1620,Z1620⟩,⟨(R u63 Z2411 63),(R (R Z6992 u28 28) u31 31),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3503,Z7612,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4907 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u43 43),Z5736,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2647,(R Z7139 u31 31),Z2647,Z2647⟩,⟨Z3739,(R Z7777 u31 31),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4051 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1106,(R (R Z5092 u20 20) u84 84),Z1106,Z1106⟩,⟨Z2030,(R Z6801 u82 82),Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R Z7333 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4344,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,Z5222,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6895,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3352,Z7481,Z3352,Z3352⟩⟩,⟨⟨Z631,Z4668,Z631,Z631⟩,⟨(R Z1654 u94 94),(R Z5563 u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u108 Z2486 108),Z7022,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3574,Z7667,Z3574,Z3574⟩⟩,⟨⟨Z780,Z4927,Z780,Z780⟩,⟨Z1871,Z6325,Z1871,Z1871⟩,⟨Z2671,Z7170,Z2671,Z2671⟩,⟨Z3792,Z7824,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z4132 u20 20) u84 84),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1161 71),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),Z6833,(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨(R u57 Z3033 57),Z7370,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4462,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,(R Z5250 u100 100),Z1427,Z1427⟩,⟨Z2336,(R Z6923 u31 31),Z2336,Z2336⟩,⟨Z3390,(R (R Z7533 u31 31) u82 82),Z3390,Z3390⟩⟩,⟨⟨Z661,(R (R (R Z4753 u20 20) u76 76) u84 84),Z661,Z661⟩,⟨(R u65 Z1700 65),(R Z5656 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z7063,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7716,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z825 1),Z4972,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1931,Z6725,Z1931,Z1931⟩,⟨(R u117 Z2751 117),(R Z7213 u82 82),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4981,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1949,(R Z6734 u82 82),Z1949,Z1949⟩,⟨(R u117 Z2764 117),Z7222,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4144 u20 20) u84 84) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5121 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z6840 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z7389,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4476 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R Z5256 u100 100),Z1464,Z1464⟩,⟨(R Z2346 u125 125),Z6930,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,(R Z7546 u82 82),Z3422,Z3422⟩⟩,⟨⟨Z679,(R (R (R Z4758 u20 20) u76 76) u84 84),Z679,Z679⟩,⟨Z1713,(R Z5664 u100 100),Z1713,Z1713⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7071,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3642,(R (R Z7734 u28 28) u31 31),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3899,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),Z5006,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1971,(R Z6755 u31 31),Z1971,Z1971⟩,⟨(R u126 Z2815 126),Z7265,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4182 u20 20) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5143 u20 20) u84 84),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R Z2159 u44 44),Z6858,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7439,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),Z4558,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1516 62),(R Z5446 u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2384 126),(R Z6973 u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,(R Z7591 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4841 u76 76) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1762 u100 100),(R (R Z5695 u100 100) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2620,Z7102,Z2620,Z2620⟩,⟨Z3691,(R Z7756 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3994 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R (R Z5063 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6782,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2897,(R Z7297 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z325 71),Z4231,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R Z5175 u20 20) u84 84) u120 120),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6884,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3322,Z7465,Z3322,Z3322⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4638 u120 120),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5521 u100 100),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u107 Z2440 107),(R Z7001 u31 31),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3521,Z7630,Z3521,Z3521⟩⟩,⟨⟨Z758,(R (R Z4913 u20 20) u84 84),Z758,Z758⟩,⟨Z1819,Z5957,Z1819,Z1819⟩,⟨Z2657,Z7149,Z2657,Z2657⟩,⟨Z3759,(R Z7789 u31 31),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5100 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2042,Z6811,Z2042,Z2042⟩,⟨(R u121 Z2963 121),Z7342,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4383,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1377,(R Z5232 u120 120),Z1377,Z1377⟩,⟨Z2306,Z6901,Z2306,Z2306⟩,⟨Z3372,(R Z7495 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z646,Z4704,Z646,Z646⟩,⟨(R u1 Z1663 1),(R Z5592 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2495,Z7045,Z2495,Z2495⟩,⟨Z3593,(R Z7695 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z794,Z4953,Z794,Z794⟩,⟨(R Z1897 u53 53),(R (R Z6533 u28 28) u31 31),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2680,(R Z7192 u28 28),Z2680,Z2680⟩,⟨Z3829,Z7835,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z4989,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1954,(R Z6739 u31 31),Z1954,Z1954⟩,⟨(R (R u117 Z2770 117) u125 125),Z7242,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4151 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R (R (R Z5127 u20 20) u84 84) u100 100),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6845 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7405 u82 82),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z440,(R Z4494 u100 100),Z440,Z440⟩,⟨(R (R Z1473 u31 31) u61 61),Z5269,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u62 Z2354 62),(R Z6936 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3428,(R Z7554 u82 82),Z3428,Z3428⟩⟩,⟨⟨Z687,(R (R (R Z4763 u20 20) u76 76) u84 84),Z687,Z687⟩,⟨Z1729,(R (R Z5669 u100 100) u120 120),Z1729,Z1729⟩,⟨Z2581,Z7076,Z2581,Z2581⟩,⟨Z3649,(R (R Z7739 u28 28) u31 31),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z5015,Z1044,Z1044⟩,⟨Z1975,Z6759,Z1975,Z1975⟩,⟨(R u63 Z2830 63),Z7270,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4196,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5150 u20 20) u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 Z2164 108),Z6864,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7445 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z499,Z4567,Z499,Z499⟩,⟨Z1600,(R (R Z5451 u100 100) u120 120),Z1600,Z1600⟩,⟨(R u126 Z2391 126),Z6980,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,(R Z7596 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),(R Z4852 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1766,(R (R Z5705 u100 100) u120 120),Z1766,Z1766⟩,⟨Z2633,Z7122,Z2633,Z2633⟩,⟨Z3710,(R Z7762 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4018 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1081,(R (R Z5068 u20 20) u84 84),Z1081,Z1081⟩,⟨(R u71 Z2013 71),Z6786,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2936 57),(R Z7308 u82 82),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4319,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5181 u20 20) u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6888,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3328,Z7471,Z3328,Z3328⟩⟩,⟨⟨Z609,Z4644,Z609,Z609⟩,⟨Z1640,(R Z5526 u100 100),Z1640,Z1640⟩,⟨Z2463,(R Z7006 u31 31),Z2463,Z2463⟩,⟨Z3531,Z7637,Z3531,Z3531⟩⟩,⟨⟨Z771,(R (R (R Z4918 u20 20) u84 84) u120 120),Z771,Z771⟩,⟨Z1825,Z6077,Z1825,Z1825⟩,⟨Z2661,Z7155,Z2661,Z2661⟩,⟨Z3775,Z7801,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,⟨(R u7 Z1132 7),(R (R Z5105 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2049,Z6816,Z2049,Z2049⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7350,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4422 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,Z5237,Z1386,Z1386⟩,⟨(R Z2316 u61 61),Z6912,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3378,(R (R Z7513 u31 31) u82 82),Z3378,Z3378⟩⟩,⟨⟨Z651,(R Z4734 u76 76),Z651,Z651⟩,⟨(R u1 Z1675 1),Z5600,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2500,Z7050,Z2500,Z2500⟩,⟨Z3613,Z7705,Z3613,Z3613⟩⟩,⟨⟨(R Z808 u72 72),Z4960,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R u117 Z1905 117),Z6713,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7196,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R Z4995 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1959,Z6743,Z1959,Z1959⟩,⟨(R u62 Z2786 62),(R Z7250 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z269,(R (R Z4163 u20 20) u84 84),Z269,Z269⟩,⟨(R Z1205 u20 20),(R (R (R Z5132 u20 20) u84 84) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6849 u31 31),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u108 Z3107 108),Z7415,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z461 u26 26),Z4524,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5418,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2362 62),Z6941,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3441,Z7571,Z3441,Z3441⟩⟩,⟨⟨Z696,(R Z4777 u76 76),Z696,Z696⟩,⟨Z1746,(R Z5682 u100 100),Z1746,Z1746⟩,⟨Z2598,(R Z7084 u82 82),Z2598,Z2598⟩,⟨Z3663,(R Z7743 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3974 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,Z5036,Z1054,Z1054⟩,⟨(R u7 Z1984 7),(R Z6769 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2848 u53 53),Z7276,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z308 7),Z4211,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1276 121),(R (R Z5155 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2175 108),Z6869,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3302 126),(R Z7450 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4579 u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1604 u127 127),(R Z5491 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2401,Z6986,Z2401,Z2401⟩,⟨Z3498,Z7607,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z740 71),(R Z4887 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,Z5727,Z1788,Z1788⟩,⟨Z2643,(R Z7131 u28 28),Z2643,Z2643⟩,⟨Z3733,(R Z7773 u31 31),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4038 u76 76) u120 120),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1092,(R (R Z5089 u20 20) u84 84),Z1092,Z1092⟩,⟨(R u71 Z2021 71),Z6791,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z7325,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4339,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1368,Z5209,Z1368,Z1368⟩,⟨(R u107 Z2241 107),(R Z6892 u31 31),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3339,Z7477,Z3339,Z3339⟩⟩,⟨⟨Z625,(R Z4662 u120 120),Z625,Z625⟩,⟨Z1650,Z5543,Z1650,Z1650⟩,⟨(R (R Z2480 u44 44) u64 64),Z7016,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3547,(R Z7657 u31 31),Z3547,Z3547⟩⟩,⟨⟨Z776,Z4924,Z776,Z776⟩,⟨Z1834,Z6245,Z1834,Z1834⟩,⟨Z2667,Z7162,Z2667,Z2667⟩,⟨Z3782,Z7810,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4116,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1145 7),(R (R Z5110 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2055,(R Z6830 u31 31),Z2055,Z2055⟩,⟨(R u57 Z3022 57),(R Z7359 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4439,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1393,Z5245,Z1393,Z1393⟩,⟨Z2325,Z6920,Z2325,Z2325⟩,⟨Z3385,(R (R (R Z7522 u28 28) u31 31) u82 82),Z3385,Z3385⟩⟩,⟨⟨Z656,(R (R Z4748 u76 76) u120 120),Z656,Z656⟩,⟨(R u65 Z1694 65),Z5636,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),(R Z7059 u31 31),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3617,Z7710,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z814 1),Z4968,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R Z6721 u28 28),Z1924,Z1924⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7208 u82 82),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R Z5000 u100 100),Z958,Z958⟩,⟨Z1965,Z6749,Z1965,Z1965⟩,⟨(R u62 Z2792 62),(R Z7258 u31 31),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z292,(R (R (R Z4177 u20 20) u84 84) u120 120),Z292,Z292⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5138 u20 20) u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u121 Z2128 121),(R Z6854 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3117 108),Z7421,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u90 Z472 90),Z4530,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1504 62),Z5437,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2368 62),(R Z6957 u82 82),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3449,Z7582,Z3449,Z3449⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4826 u76 76) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,(R Z5688 u100 100),Z1758,Z1758⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z7092 u82 82),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3672,(R Z7749 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3983 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1064 117),(R (R Z5059 u20 20) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1992 7),Z6774,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2882,Z7284,Z2882,Z2882⟩⟩,⟨⟨(R u7 Z315 7),Z4224,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1317 90),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6875,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3317,(R Z7459 u31 31),Z3317,Z3317⟩⟩,⟨⟨Z547,Z4624,Z547,Z547⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5513,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2415 63),(R Z6993 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3505,Z7613,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4908 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1802 107),(R Z5740 u120 120),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2651,(R Z7143 u31 31),Z2651,Z2651⟩,⟨Z3750,(R Z7780 u31 31),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4052 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R (R Z5094 u20 20) u84 84),Z1112,Z1112⟩,⟨Z2035,(R Z6803 u82 82),Z2035,Z2035⟩,⟨(R u121 Z2956 121),(R Z7334 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4348,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,(R Z5223 u100 100),Z1373,Z1373⟩,⟨(R u108 Z2280 108),Z6896,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3353,Z7482,Z3353,Z3353⟩⟩,⟨⟨Z632,(R Z4683 u120 120),Z632,Z632⟩,⟨(R Z1655 u94 94),(R Z5574 u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u108 Z2487 108),Z7024,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3575,Z7668,Z3575,Z3575⟩⟩,⟨⟨Z783,Z4929,Z783,Z783⟩,⟨Z1876,Z6329,Z1876,Z1876⟩,⟨Z2672,Z7180,Z2672,Z2672⟩,⟨Z3823,Z7825,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4135 u20 20) u84 84),Z194,Z194⟩,⟨(R u71 Z1163 71),(R (R Z5116 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2080 u72 72) u120 120),Z6834,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u121 Z3046 121),Z7372,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4470 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1433 90),(R Z5251 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2339,Z6925,Z2339,Z2339⟩,⟨Z3412,(R Z7539 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z663,(R (R (R Z4754 u20 20) u76 76) u84 84),Z663,Z663⟩,⟨(R u65 Z1701 65),(R Z5657 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z7065,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3623,Z7718,Z3623,Z3623⟩⟩,⟨⟨(R u1 Z827 1),Z4973,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1936,Z6726,Z1936,Z1936⟩,⟨(R u117 Z2752 117),(R Z7217 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31355 ok31355)
