import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s24803 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822239228152575868956) (lf 155653) (lf 155653)) (node (lf 7449485359) (lf 1116998268758081600) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 999876089398689804) (lf 53332287348821) (lf 53332287348821)) (lf 3178765)) (node (node (lf 42334217805837) (lf 864791188308672552) (lf 42334217805837) (lf 42334217805837)) (node (lf 136902151184567) (lf 1117004865827848268) (lf 136902151184567) (lf 136902151184567)) (node (lf 17248821471) (lf 1044946174157078548) (lf 17248821471) (lf 17248821471)) (lf 3227975)) (node (node (lf 1745045) (lf 8486421102795223040044) (lf 1745045) (lf 1745045)) (node (lf 125908377247941) (lf 1117018059967381604) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315742797) (lf 972886377069330464) (lf 7315742797) (lf 7315742797)) (lf 3187075)) (node (node (lf 14966841503) (lf 116560447045686) (lf 14966841503) (lf 14966841503)) (node (lf 7449862223) (lf 891787497707929608) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 1071964475802632260) (lf 2023543) (lf 2023543)) (lf 589835))) (node (node (node (lf 1597575) (lf 9150449837458353291292) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 116555346772040) (lf 1450033) (lf 1450033)) (node (lf 15101272279) (lf 8191210129628363997196) (lf 15101272279) (lf 15101272279)) (lf 3211543)) (node (node (lf 647215) (lf 14227767336) (lf 647215) (lf 647215)) (node (lf 12953575607) (lf 1008922871877861460) (lf 12953575607) (lf 12953575607)) (node (lf 1603345245797105732) (lf 7305703369191469744150) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3473749)) (node (node (lf 14563860617) (lf 1026915279752085548) (lf 14563860617) (lf 14563860617)) (node (lf 98531217821732469624815622) (lf 101166210834470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856929895) (lf 1071957877524906022) (lf 62129856929895) (lf 62129856929895)) (lf 85771235688476)) (node (node (lf 1876131) (lf 1035927976967716918) (lf 1876131) (lf 1876131)) (node (lf 14295916691) (lf 7305676339897124077576) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161204) (lf 8191246185913173721150) (lf 206716307161204) (lf 206716307161204)) (lf 1117010364392734806))) (node (node (node (lf 13221568645) (lf 918820093004709916) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607917) (lf 15435874376) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510321749) (lf 891794094777696276) (lf 6510321749) (lf 6510321749)) (lf 3277089)) (node (node (lf 2214731785) (lf 16107044904) (lf 2214731785) (lf 2214731785)) (node (lf 140750441922744) (lf 14362034262) (lf 140750441922744) (lf 140750441922744)) (node (lf 131407277777063) (lf 891797393312579610) (lf 131407277777063) (lf 131407277777063)) (lf 3490145)) (node (node (lf 1286173) (lf 11543593004) (lf 1286173) (lf 1286173)) (node (lf 58829979639883) (lf 7453115184498247565320) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657386792662171696) (lf 891813892698193962) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 136347495235595)) (node (node (lf 1035923583015338118) (lf 8265060184905422045248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510330671253) (lf 7231979435594699227144) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007709) (lf 1044953874362466378) (lf 1007709) (lf 1007709)) (lf 15301640203))) (node (node (node (lf 1122313) (lf 1116978477548650524) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 1008918473160212556) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690001951) (lf 891813891221798932) (lf 53332690001951) (lf 53332690001951)) (lf 3178801)) (node (node (lf 10403111059) (lf 8265006130714777223212) (lf 10403111059) (lf 10403111059)) (node (lf 14161633475) (lf 15435874394) (lf 14161633475) (lf 14161633475)) (node (lf 1117024664621465828) (lf 127554489204768) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3285391)) (node (node (lf 120956816408716) (lf 1008906378532159542) (lf 120956816408716) (lf 120956816408716)) (node (lf 15906480331) (lf 828744803935240200) (lf 15906480331) (lf 15906480331)) (node (lf 958547) (lf 7453376415266868084784) (lf 958547) (lf 958547)) (lf 105562444988480)) (node (node (lf 11068532865974057410602) (lf 963875880487796800) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 135804250415303) (lf 1071984263790706696) (lf 135804250415303) (lf 135804250415303)) (lf 3162371) (lf 7084324429206577840156)))) (node (node (node (node (lf 286731) (lf 8412535038512355262492) (lf 286731) (lf 286731)) (node (lf 7449468967) (lf 136352327729216) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 7305658327697637818380) (lf 66526963769431) (lf 66526963769431)) (lf 3293453)) (node (node (lf 81000834017453136398098442) (lf 123151745351720) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 2039993) (lf 136353133035596) (lf 2039993) (lf 2039993)) (node (lf 1859683) (lf 1071984264596013076) (lf 1859683) (lf 1859683)) (lf 3408201)) (node (node (lf 10256632915856606773254) (lf 112161729380396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 954875284410613892) (lf 136354743648356) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584194605) (lf 127557845057568) (lf 7584194605) (lf 7584194605)) (lf 3416479)) (node (node (lf 10625756950164884652048) (lf 963870382929657910) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 16175079569) (lf 127552475889672) (lf 16175079569) (lf 16175079569)) (node (lf 7986798679) (lf 127556637884486) (lf 7986798679) (lf 7986798679)) (lf 112159515033676))) (node (node (node (lf 1597587) (lf 85767947354140) (lf 1597587) (lf 1597587)) (node (lf 62125695688745) (lf 1026938369496236104) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711950553) (lf 7969885229540465754124) (lf 16711950553) (lf 16711950553)) (lf 3326231)) (node (node (lf 1302673) (lf 136347495645224) (lf 1302673) (lf 1302673)) (node (lf 12819292319) (lf 1026937270387376212) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 999900282413105174) (lf 15906709733) (lf 15906709733)) (lf 3359067)) (node (node (lf 101165137297544) (lf 11543461932) (lf 101165137297544) (lf 101165137297544)) (node (lf 126457193447558) (lf 107764488511556) (lf 126457193447558) (lf 126457193447558)) (node (lf 110620845065368920025317422) (lf 8781532975879558823974) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 85770967400476)) (node (node (lf 125355869618308) (lf 954868679756546112) (lf 125355869618308) (lf 125355869618308)) (node (lf 1744981) (lf 7231916385199915925512) (lf 1744981) (lf 1744981)) (node (lf 136905775456473) (lf 1044943978355015748) (lf 136905775456473) (lf 136905775456473)) (lf 136348502523994))) (node (node (node (lf 1220741) (lf 954848888949997596) (lf 1220741) (lf 1220741)) (node (lf 1080969475564880044) (lf 16107044936) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6241820701) (lf 828753600833699860) (lf 6241820701) (lf 6241820701)) (lf 3424553)) (node (node (lf 11879456909) (lf 7822239236948668891180) (lf 11879456909) (lf 11879456909)) (node (lf 4765294659) (lf 123159664394326) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 828759098794573850) (lf 135805726941383) (lf 135805726941383)) (lf 3424613)) (node (node (lf 33537051025429) (lf 864791188845625398) (lf 33537051025429) (lf 33537051025429)) (node (lf 112163810721930) (lf 666607513789169672) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507192074417) (lf 855785096081817648) (lf 132507192074417) (lf 132507192074417)) (lf 94564040146955)) (node (node (lf 162730942472230) (lf 9150503900445091135552) (lf 162730942472230) (lf 162730942472230)) (node (lf 990909030104334484) (lf 7305793433487435923464) (lf 990909030104334484) (lf 990909030104334484)) (lf 14020074998952721350716) (lf 136348502524010))) (node (node (node (lf 79791760605864921497911300) (lf 9150593952646429409308) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015777091735) (lf 13690945612) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913148743045081579550) (lf 7305793440084505690132) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309885)) (node (node (lf 1243008891726479364) (lf 9150449846254446313516) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 42336097181763) (lf 16107044954) (lf 42336097181763) (lf 42336097181763)) (node (lf 136355549880548) (lf 891809487940616224) (lf 136355549880548) (lf 136355549880548)) (lf 3457393)) (node (node (lf 2214846487) (lf 7896125297933001785398) (lf 2214846487) (lf 2214846487)) (node (lf 15906480325) (lf 1044917586049024008) (lf 15906480325) (lf 15906480325)) (node (lf 1007715) (lf 8781541988576371720240) (lf 1007715) (lf 1007715)) (lf 954868679756480523)) (node (node (lf 11879686315) (lf 1008911876090445888) (lf 11879686315) (lf 11879686315)) (node (lf 118211661586583) (lf 8191020978444014092300) (lf 118211661586583) (lf 118211661586583)) (lf 3227907) (lf 7895981168451274506268)))) (node (node (node (node (lf 548899) (lf 7822284264148849655836) (lf 548899) (lf 548899)) (node (lf 12819243183) (lf 1026932871938015304) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865737) (lf 7231916387398939181068) (lf 66526426865737) (lf 66526426865737)) (lf 3244303)) (node (node (lf 112711552966797) (lf 112157300195368) (lf 112711552966797) (lf 112711552966797)) (node (lf 1392794) (lf 9150548947436481200212) (lf 1392794) (lf 1392794)) (node (lf 15504023779) (lf 882787994900365334) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 14429642899) (lf 954857686116761644) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276964839556) (lf 16107044970) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177957) (lf 7305703377987562766374) (lf 16175177957) (lf 16175177957)) (lf 3539325)) (node (node (lf 3422871587) (lf 12214550582) (lf 3422871587) (lf 3422871587)) (node (lf 131956429389968) (lf 7010510420318724866056) (lf 131956429389968) (lf 131956429389968)) (node (lf 16712130775) (lf 999917876880851032) (lf 16712130775) (lf 16712130775)) (lf 1035944471588290644))) (node (node (node (lf 1409359877) (lf 85769021095964) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446957) (lf 136347495645256) (lf 62126769446957) (lf 62126769446957)) (node (lf 104576584825608357357961242) (lf 7231799298206673846292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3277083)) (node (node (lf 1302663) (lf 15033172008) (lf 1302663) (lf 1302663)) (node (lf 35738221944865) (lf 126458065109076) (lf 35738221944865) (lf 35738221944865)) (node (lf 1892455) (lf 7969876227838769135638) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 118759605059720) (lf 123156845821996) (lf 118759605059720) (lf 118759605059720)) (node (lf 40136939708425) (lf 5534653800828964536328) (lf 40136939708425) (lf 40136939708425)) (node (lf 16108085478) (lf 1044943976341749798) (lf 16108085478) (lf 16108085478)) (lf 1080949679992307723)) (node (node (lf 56628540153895) (lf 1026926274868215872) (lf 56628540153895) (lf 56628540153895)) (node (lf 102762974726248130400632900) (lf 855785093397463048) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315186392) (lf 1071984267817238596) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 1026943869671735392))) (node (node (node (lf 73735) (lf 9150539909450900865052) (lf 73735) (lf 73735)) (node (lf 1080969475564863632) (lf 8412670172889455689804) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101304989) (lf 1044926382947483668) (lf 15101304989) (lf 15101304989)) (lf 3195179)) (node (node (lf 1450129) (lf 819749697295401004) (lf 1450129) (lf 1450129)) (node (lf 6644359235) (lf 1117010363385987158) (lf 6644359235) (lf 6644359235)) (node (lf 8781695141208057757862) (lf 999900282681540634) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359079)) (node (node (lf 85837127663781805736280076) (lf 8265006136212335362102) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 42336231399437) (lf 7305577260705321746440) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057856689) (lf 972878686393663536) (lf 132507057856689) (lf 132507057856689)) (lf 963870384875814966)) (node (node (lf 10994736874783047434250) (lf 8412670166292385923136) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232775720983) (lf 7969885227341442498568) (lf 52232775720983) (lf 52232775720983)) (lf 17181802716) (lf 16643981319))) (node (node (node (lf 221195) (lf 126454307012636) (lf 221195) (lf 221195)) (node (lf 855785096552431766) (lf 123158993305676) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15034212510) (lf 1044942875622146068) (lf 15034212510) (lf 15034212510)) (lf 3440961)) (node (node (lf 10537312403) (lf 1080958476085690412) (lf 10537312403) (lf 10537312403)) (node (lf 55531042054213) (lf 125359358771296) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288176133265261609034) (lf 122058139484192) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3252619)) (node (node (lf 6375596059) (lf 8855355989767643299894) (lf 6375596059) (lf 6375596059)) (node (lf 121509793800333) (lf 7453178234893030866952) (lf 121509793800333) (lf 121509793800333)) (node (lf 111830139851395718072385586) (lf 891817192172601406) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1116998269764829248)) (node (node (lf 15906250925) (lf 12885639232) (lf 15906250925) (lf 15906250925)) (node (lf 135804116066455) (lf 7305604284502109274124) (lf 135804116066455) (lf 135804116066455)) (lf 3482023) (lf 8486276978811053899804)))) (node (node (node (node (lf 1335429) (lf 8412580074508629049372) (lf 1335429) (lf 1335429)) (node (lf 16040452267) (lf 963886874261880904) (lf 16040452267) (lf 16040452267)) (node (lf 123709622509781) (lf 882806691430170636) (lf 123709622509781) (lf 123709622509781)) (lf 3178773)) (node (node (lf 7527046286980976582794) (lf 1008922871206674472) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1423172670715166748) (lf 116555346821204) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 15504007331) (lf 7231871356900223533078) (lf 15504007331) (lf 15504007331)) (lf 3490125)) (node (node (lf 7896026205551422750854) (lf 8412679162496524402732) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 56630687899719) (lf 792710508083281932) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676909) (lf 909828290939273254) (lf 15906676909) (lf 15906676909)) (lf 123154362793995)) (node (node (lf 1859747) (lf 123157516910646) (lf 1859747) (lf 1859747)) (node (lf 6107603027) (lf 8191102041038283653128) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 7305793463174249873470) (lf 16577650871) (lf 16577650871)) (lf 1008923973335646294))) (node (node (node (lf 4630683653) (lf 7896125283639350624284) (lf 4630683653) (lf 4630683653)) (node (lf 91882494582086001678942224) (lf 15033172040) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510321755) (lf 1044917586854330388) (lf 6510321755) (lf 6510321755)) (lf 3522845)) (node (node (lf 1187857) (lf 15435874344) (lf 1187857) (lf 1187857)) (node (lf 106115691389105) (lf 131955623329876) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400238163494748198) (lf 8191246163922941165590) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 125355869110316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1477229061188665352) (lf 6493884492663606050824) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16040902830) (lf 1044953871946547238) (lf 16040902830) (lf 16040902830)) (lf 117656804573224)) (node (node (lf 88859811120685952352403462) (lf 12885491776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311307530437) (lf 972878683709308936) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058409375531192) (lf 8781560015069509140550) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 15033171979))) (node (node (node (lf 1122439) (lf 963856089278496796) (lf 1122439) (lf 1122439)) (node (lf 1507476) (lf 963882476483821644) (lf 1507476) (lf 1507476)) (node (lf 1826911) (lf 7231916391796985692180) (lf 1826911) (lf 1826911)) (lf 3440941)) (node (node (lf 1812127763) (lf 7527136367765052981292) (lf 1812127763) (lf 1812127763)) (node (lf 15235326147) (lf 1117015860944044122) (lf 15235326147) (lf 15235326147)) (node (lf 132506789404901) (lf 7969885237237047148570) (lf 132506789404901) (lf 132506789404901)) (lf 3391851)) (node (node (lf 121506572230797) (lf 918834384642572342) (lf 121506572230797) (lf 121506572230797)) (node (lf 100344827939107644646129676) (lf 1044916486537379848) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145137) (lf 7453367408067613327408) (lf 16175145137) (lf 16175145137)) (lf 1080963973643681803)) (node (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (node (lf 103367511405016791359471638) (lf 1044946173351772168) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17248952545) (lf 819740897712603164))) (node (node (node (lf 1269899) (lf 136349911810076) (lf 1269899) (lf 1269899)) (node (lf 12953526455) (lf 9150611993433217990732) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401457348696) (lf 8191246162823429537812) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)) (node (node (lf 1286293) (lf 7896125292435443646508) (lf 1286293) (lf 1286293)) (node (lf 97926681079912863791333380) (lf 136354475212896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288176132714901618730) (lf 891820483057057824) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3449251)) (node (node (lf 12819095707) (lf 8265096208204882935862) (lf 12819095707) (lf 12819095707)) (node (lf 6375989323) (lf 792708304429383688) (lf 6375989323) (lf 6375989323)) (node (lf 16510632146) (lf 909834889216999492) (lf 16510632146) (lf 16510632146)) (lf 123154362794056)) (node (node (lf 1433647) (lf 1026926275271098432) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 792710503452639244) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227913) (lf 94568469331996))))) (node (node (node (node (node (lf 286725) (lf 7896026204447548293148) (lf 286725) (lf 286725)) (node (lf 3154468903) (lf 12885770304) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603593) (lf 127552744325132) (lf 48934106603593) (lf 48934106603593)) (lf 3195149)) (node (node (lf 80999653353768227677749252) (lf 1008906378532012072) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711622839) (lf 13691076684) (lf 16711622839) (lf 16711622839)) (node (lf 15101305049) (lf 8191327227616722354196) (lf 15101305049) (lf 15101305049)) (lf 3260743)) (node (node (lf 10537312389) (lf 918828889097732140) (lf 10537312389) (lf 10537312389)) (node (lf 117111747289221) (lf 15301689444) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315742765) (lf 999907975236206624) (lf 7315742765) (lf 7315742765)) (lf 3219847)) (node (node (lf 35736342749213) (lf 963870381855916086) (lf 35736342749213) (lf 35736342749213)) (node (lf 16175079629) (lf 909801896485847048) (lf 16175079629) (lf 16175079629)) (node (lf 8121147495) (lf 909835988728627270) (lf 8121147495) (lf 8121147495)) (lf 1138760))) (node (node (node (lf 1335435) (lf 105563585773596) (lf 1335435) (lf 1335435)) (node (lf 26941189365801) (lf 1117009263874179144) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711885015) (lf 7305793435686459179020) (lf 16711885015) (lf 16711885015)) (lf 3227927)) (node (node (lf 81605370723245044590002182) (lf 1008923970718318632) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953575599) (lf 9150593983432754987092) (lf 12953575599) (lf 12953575599)) (node (lf 1603345246266892356) (lf 882806692101259286) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3490133)) (node (node (lf 14564139159) (lf 94565114265644) (lf 14564139159) (lf 14564139159)) (node (lf 98531217821735768159698950) (lf 101166881873968) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929871) (lf 7305793449980110340134) (lf 62129856929871) (lf 62129856929871)) (lf 954848891969896476)) (node (node (lf 1417349) (lf 126456051843126) (lf 1417349) (lf 1417349)) (node (lf 14430134467) (lf 7453250292487068925960) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264583256) (lf 8781541996272953114686) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 14362402902))) (node (node (node (lf 10000375941) (lf 9150503880653881835548) (lf 10000375941) (lf 10000375941)) (node (lf 132503030833297) (lf 131948912394312) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510321741) (lf 972858889278324756) (lf 6510321741) (lf 6510321741)) (lf 3162407)) (node (node (lf 3288473609) (lf 16643981352) (lf 3288473609) (lf 3288473609)) (node (lf 140750441922736) (lf 8412724221582542372950) (lf 140750441922736) (lf 140750441922736)) (node (lf 135805324288199) (lf 972862187813208090) (lf 135805324288199) (lf 135805324288199)) (lf 3514795)) (node (node (lf 18143888236565) (lf 9150666019036560490540) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829979607107) (lf 8190984947447971807240) (lf 58829979607107) (lf 58829979607107)) (node (lf 202317723713584) (lf 7453376411968333201450) (lf 202317723713584) (lf 202317723713584)) (lf 1105960)) (node (node (lf 1035927981061849222) (lf 8412634137495366893632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990910679573217476) (lf 7305766411889671651336) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 893021) (lf 1071984268219891786) (lf 893021) (lf 893021)) (lf 1117019160485757030))) (node (node (node (lf 40134925950981) (lf 10469720092) (lf 40134925950981) (lf 40134925950981)) (node (lf 11437512784544503578646) (lf 1026932871938129996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105784551419033653416149022) (lf 972878684514615316) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244337)) (node (node (lf 14161240211) (lf 8486367059599694495788) (lf 14161240211) (lf 14161240211)) (node (lf 15235375299) (lf 131948912394330) (lf 15235375299) (lf 15235375299)) (node (lf 131957033582820) (lf 891806189405683744) (lf 131957033582820) (lf 131957033582820)) (lf 3309935)) (node (node (lf 990878240020267148) (lf 1116992771199664182) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13758980237) (lf 7305586267904576503816) (lf 13758980237) (lf 13758980237)) (node (lf 1007735) (lf 7969885249331675054128) (lf 1007735) (lf 1007735)) (lf 918839882200645639)) (node (node (lf 90673421238059478307651596) (lf 8855401031261475225664) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311441649815) (lf 7231790286609372577804) (lf 119311441649815) (lf 119311441649815)) (lf 3187075) (lf 774704902646890524)))) (node (node (node (node (lf 548875) (lf 100066027552796) (lf 548875) (lf 548875)) (node (lf 7449600047) (lf 963882476215304264) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882121) (lf 8191102043237306908684) (lf 66526426882121) (lf 66526426882121)) (lf 3326221)) (node (node (lf 112710479126669) (lf 136347495497768) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819194011) (lf 8265105231896812109908) (lf 12819194011) (lf 12819194011)) (node (lf 6913040483) (lf 828747003898052630) (lf 6913040483) (lf 6913040483)) (lf 3457353)) (node (node (lf 10256777031044682629126) (lf 7896161321232462676012) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1026932878448541828) (lf 15435907174) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693645) (lf 828755801064947750) (lf 7315693645) (lf 7315693645)) (lf 3441021)) (node (node (lf 10625756967207516225552) (lf 117659958689846) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 16107962572) (lf 1071931485487104008) (lf 16107962572) (lf 16107962572)) (node (lf 7986798647) (lf 1071965575314260038) (lf 7986798647) (lf 7986798647)) (lf 13690830859))) (node (node (node (lf 1597603) (lf 1008892084880998428) (lf 1597603) (lf 1597603)) (node (lf 62126769446959) (lf 117654858416200) (lf 62126769446959) (lf 62126769446959)) (node (lf 1117015867454570708) (lf 1044943974596919308) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162395)) (node (node (lf 1433745) (lf 737320) (lf 1433745) (lf 1433745)) (node (lf 864796144030826654) (lf 9150611997831264501844) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638241477) (lf 127555698081814) (lf 15638241477) (lf 15638241477)) (lf 3391835)) (node (node (lf 118757323341960) (lf 8486511174787770613804) (lf 118757323341960) (lf 118757323341960)) (node (lf 126458200121478) (lf 107764488560708) (lf 126458200121478) (lf 126458200121478)) (node (lf 13503521126143666798638) (lf 7453376409769309945894) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 1026906486007955484)) (node (node (lf 1368103) (lf 963875879145504832) (lf 1368103) (lf 1368103)) (node (lf 46734814781461) (lf 7305703361494888349704) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956185305) (lf 8781541999571487998020) (lf 141303956185305) (lf 141303956185305)) (lf 1106010))) (node (node (node (lf 13221666949) (lf 8265096193911231774748) (lf 13221666949) (lf 13221666949)) (node (lf 1080961229026328720) (lf 16643981384) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6241755165) (lf 7231871355800711905300) (lf 6241755165) (lf 6241755165)) (lf 3457321)) (node (node (lf 1187981) (lf 7896026213243641315372) (lf 1187981) (lf 1187981)) (node (lf 5033730115) (lf 1026938369899003990) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 7305703371390492999706) (lf 135805189808295) (lf 135805189808295)) (lf 3457381)) (node (node (lf 18143888187405) (lf 7527136373262611120182) (lf 18143888187405) (lf 18143888187405)) (node (lf 13691871370) (lf 6124985639985762959368) (lf 13691871370) (lf 13691871370)) (node (lf 17248952559) (lf 882806693846089776) (lf 17248952559) (lf 17248952559)) (lf 11543085063)) (node (node (lf 162730472685576) (lf 112163071557696) (lf 162730472685576) (lf 162730472685576)) (node (lf 990910679573102740) (lf 7453367386077380771848) (lf 990910679573102740) (lf 990910679573102740)) (lf 2105581) (lf 868363))) (node (node (node (lf 79174032212100) (lf 123155772080156) (lf 79174032212100) (lf 79174032212100)) (node (lf 105015642742935) (lf 8412724216084984234060) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025162911) (lf 7453367392674450538516) (lf 123710025162911) (lf 123710025162911)) (lf 3309887)) (node (node (lf 10182981046450943836164) (lf 105564659515436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 46734143692867) (lf 16643981402) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030211084363) (lf 127555160375328) (lf 61030211084363) (lf 61030211084363)) (lf 3482023)) (node (node (lf 4228128799) (lf 918834385582129206) (lf 4228128799) (lf 4228128799)) (node (lf 13758931085) (lf 693629111553441800) (lf 13758931085) (lf 13758931085)) (node (lf 811091) (lf 7969903263730184568880) (lf 811091) (lf 811091)) (lf 963875882433953856)) (node (node (lf 11611234445) (lf 1026926274868363328) (lf 11611234445) (lf 11611234445)) (node (lf 135804653068487) (lf 1044916486805815308) (lf 135804653068487) (lf 135804653068487)) (lf 3252619) (lf 774704903854850076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896071240443822080028) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040468655) (lf 112157300195400) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 7305703363693911605260) (lf 66526963769417) (lf 66526963769417)) (lf 3260687)) (node (node (lf 6346382602072256233604) (lf 1117004865827602472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362575917) (lf 117661971955796) (lf 4362575917) (lf 4362575917)) (node (lf 15369789635) (lf 891795194289324054) (lf 15369789635) (lf 15369789635)) (lf 3293515)) (node (node (lf 14429708439) (lf 8855392013067104190508) (lf 14429708439) (lf 14429708439)) (node (lf 1630279) (lf 16643981418) (lf 1630279) (lf 1630279)) (node (lf 16175177933) (lf 855785095410728998) (lf 16175177933) (lf 16175177933)) (lf 3383707)) (node (node (lf 6644097059) (lf 8412724203990356328502) (lf 6644097059) (lf 6644097059)) (node (lf 16107962512) (lf 7231871349203642138632) (lf 16107962512) (lf 16107962512)) (node (lf 16712130743) (lf 127557845844056) (lf 16712130743) (lf 16712130743)) (lf 116557561544788))) (node (node (node (lf 4630585349) (lf 1116978477548503068) (lf 4630585349) (lf 4630585349)) (node (lf 35737416572945) (lf 737352) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584825608357357895706) (lf 7305586274501646270484) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375389)) (node (node (lf 1433735) (lf 125351439925288) (lf 1433735) (lf 1433735)) (node (lf 1441187619047702576) (lf 1080980466318524500) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 61029808136231) (lf 8191237156723686408214) (lf 61029808136231) (lf 61029808136231)) (lf 3539291)) (node (node (lf 118759605043336) (lf 1026915280154820652) (lf 118759605043336) (lf 118759605043336)) (node (lf 48933166964745) (lf 5682227753418909384712) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957436235950) (lf 8781541983078813581350) (lf 131957436235950) (lf 131957436235950)) (lf 1116978478555529244)) (node (node (lf 30239724199971) (lf 105560230395968) (lf 30239724199971) (lf 30239724199971)) (node (lf 102762974726248130400632852) (lf 882806691161735176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410315186360) (lf 7969903275824812474438) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 1080987063388209163))) (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (node (lf 3691405347) (lf 954875278302806092) (lf 3691405347) (lf 3691405347)) (node (lf 14832804045) (lf 8781397857995132813332) (lf 14832804045) (lf 14832804045)) (lf 3244331)) (node (node (lf 1204243) (lf 8855256905078282829868) (lf 1204243) (lf 1204243)) (node (lf 13356277955) (lf 136353804124246) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 127555698114586) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408231)) (node (node (lf 85837127663780156267462668) (lf 8412580088802280210486) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 51132458688525) (lf 7453151213295266594824) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177905) (lf 999900284157935664) (lf 16175177905) (lf 16175177905)) (lf 1008906378532012043)) (node (node (lf 11745468587) (lf 8486457142587358347328) (lf 11745468587) (lf 11745468587)) (node (lf 48934106488855) (lf 8191246156226359771144) (lf 48934106488855) (lf 48934106488855)) (lf 17249018097) (lf 16644104312))) (node (node (node (lf 352267) (lf 1116978477548781596) (lf 352267) (lf 352267)) (node (lf 1107989974287311014) (lf 8486529206778466173004) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 123160269340830) (lf 8781532965983954173972) (lf 123160269340830) (lf 123160269340830)) (lf 3473729)) (node (node (lf 1220755) (lf 1116987273641525292) (lf 1220755) (lf 1220755)) (node (lf 55531042086981) (lf 126458870415456) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176133265261609002) (lf 15570763808) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375481)) (node (node (lf 4228112407) (lf 112162400469046) (lf 4228112407) (lf 4228112407)) (node (lf 130305886822541) (lf 1044919785072312328) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 999903583229689918) (lf 2023651) (lf 2023651)) (lf 12885426187)) (node (node (lf 130304007577741) (lf 8412724209487914467392) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061571270) (lf 7453178237092054122508) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3514795) (lf 774704904928591900)))) (node (node (node (node (lf 1597573) (lf 8486367050803601473564) (lf 1597573) (lf 1597573)) (node (lf 12819226791) (lf 1008922871206674504) (lf 12819226791) (lf 12819226791)) (node (lf 136903762043093) (lf 891813890684928012) (lf 136903762043093) (lf 136903762043093)) (lf 3195157)) (node (node (lf 385041) (lf 1026937269984591912) (lf 385041) (lf 385041)) (node (lf 1564735) (lf 1117009263874228308) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 7305658333195195957270) (lf 1876069) (lf 1876069)) (lf 3375445)) (node (node (lf 10134659209) (lf 963864885371519020) (lf 10134659209) (lf 10134659209)) (node (lf 56630687883331) (lf 792710508485935116) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906480301) (lf 972878685722574886) (lf 15906480301) (lf 15906480301)) (lf 136348502523915)) (node (node (lf 11476983971) (lf 8486529194683838267446) (lf 11476983971) (lf 11476983971)) (node (lf 6107619411) (lf 1044926382142177288) (lf 6107619411) (lf 6107619411)) (node (lf 1117028512710705334) (lf 8191237178713918963774) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1026938372113596502))) (node (node (node (lf 9463472261) (lf 918820091930968092) (lf 9463472261) (lf 9463472261)) (node (lf 91882494649641645491159056) (lf 125351439925320) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6241869909) (lf 7231817312605183361044) (lf 6241869909) (lf 6241869909)) (lf 3178785)) (node (node (lf 1140957193) (lf 131948912394280) (lf 1140957193) (lf 1140957193)) (node (lf 141300197695665) (lf 136353669906516) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608643271) (lf 1044943975268007958) (lf 128108608643271) (lf 128108608643271)) (lf 3342687)) (node (node (lf 10671595675) (lf 126455380754476) (lf 10671595675) (lf 10671595675)) (node (lf 1477229061188648968) (lf 828739306377019400) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1974385) (lf 1044957170481479718) (lf 1974385) (lf 1974385)) (lf 123154362794024)) (node (node (lf 127005875298467) (lf 7822338327135587500096) (lf 127005875298467) (lf 127005875298467)) (node (lf 117112149942421) (lf 999900281473581064) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007723) (lf 1044953874094030918) (lf 1007723) (lf 1007723)) (lf 1035953267681312868))) (node (node (node (lf 1237127) (lf 1008892084881145884) (lf 1237127) (lf 1237127)) (node (lf 1499191) (lf 8265105227498765598796) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 7305703368091958116372) (lf 53332690034775) (lf 53332690034775)) (lf 3457325)) (node (node (lf 10134659219) (lf 7822284272944942678060) (lf 10134659219) (lf 10134659219)) (node (lf 13624729795) (lf 15033172058) (lf 13624729795) (lf 13624729795)) (node (lf 136904835916005) (lf 101166210138144) (lf 136904835916005) (lf 136904835916005)) (lf 3441003)) (node (node (lf 121506572181645) (lf 954863182198407222) (lf 121506572181645) (lf 121506572181645)) (node (lf 12249124504285601103884) (lf 8781316786604770230280) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17248952497) (lf 7969876242132420296752) (lf 17248952497) (lf 17248952497)) (lf 1116992772206690358)) (node (node (lf 26941055131661) (lf 963875879414054976) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441748167) (lf 8781559980984648679432) (lf 119311441748167) (lf 119311441748167)) (lf 17248952513) (lf 864776894657396764))) (node (node (node (lf 1400971) (lf 864785690750451752) (lf 1400971) (lf 1400971)) (node (lf 1515703) (lf 125358016593996) (lf 1515703) (lf 1515703)) (node (lf 1585320401323098144) (lf 1044943975133790228) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3195205)) (node (node (lf 14295474325) (lf 918828888023990316) (lf 14295474325) (lf 14295474325)) (node (lf 117111747289283) (lf 9150621013826612281444) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941613) (lf 999906875724562464) (lf 1941613) (lf 1941613)) (lf 3473785)) (node (node (lf 14966579355) (lf 8412670160794827784246) (lf 14966579355) (lf 14966579355)) (node (lf 7449731147) (lf 101164196823048) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 972885284000301124) (lf 991349) (lf 991349)) (lf 125353386082376)) (node (node (lf 3288719403) (lf 125357211287616) (lf 3288719403) (lf 3288719403)) (node (lf 9076798002144061472918) (lf 101164465258508) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260681) (lf 7084369465202851627036))))) (node (node (node (node (node (lf 548869) (lf 819740900128636956) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 9150666030031676768320) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882133) (lf 828753600296828940) (lf 66526426882133) (lf 66526426882133)) (lf 3244301)) (node (node (lf 81000833945388945089052676) (lf 954868679756480552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1581241) (lf 9150666036628746534988) (lf 1581241) (lf 1581241)) (node (lf 17248821465) (lf 1044953870738587668) (lf 17248821465) (lf 17248821465)) (lf 3293511)) (node (node (lf 14295474325) (lf 8855355984270085161004) (lf 14295474325) (lf 14295474325)) (node (lf 125908377182341) (lf 9150666049822886068324) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584194661) (lf 127556636950560) (lf 7584194661) (lf 7584194661)) (lf 3375485)) (node (node (lf 53330676293661) (lf 8265105215404137693238) (lf 53330676293661) (lf 53330676293661)) (node (lf 15101173905) (lf 972852292208558088) (lf 15101173905) (lf 15101173905)) (node (lf 8121147479) (lf 972886383511928902) (lf 8121147479) (lf 8121147479)) (lf 954875280248963148))) (node (node (node (lf 1597579) (lf 918820090991411228) (lf 1597579) (lf 1597579)) (node (lf 35737416622125) (lf 14227767368) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101272277) (lf 1044942875085275148) (lf 15101272277) (lf 15101272277)) (lf 3277079)) (node (node (lf 1187979) (lf 125351037190184) (lf 1187979) (lf 1187979)) (node (lf 12953575583) (lf 123159530176596) (lf 12953575583) (lf 12953575583)) (node (lf 15638241507) (lf 891813891356016662) (lf 15638241507) (lf 15638241507)) (lf 3359063)) (node (node (lf 14563844233) (lf 1080958476085837868) (lf 14563844233) (lf 14563844233)) (node (lf 127008023044291) (lf 972874284387729456) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929839) (lf 8191237165519779430438) (lf 62129856929839) (lf 62129856929839)) (lf 963856091224653852)) (node (node (lf 1876141) (lf 12214681654) (lf 1876141) (lf 1876141)) (node (lf 14430134419) (lf 828759097586614280) (lf 14430134419) (lf 14430134419)) (node (lf 206716307144792) (lf 7453376426261984362564) (lf 206716307144792) (lf 206716307144792)) (lf 14362001419))) (node (node (node (lf 1155205) (lf 112160655638556) (lf 1155205) (lf 1155205)) (node (lf 132504104607889) (lf 136347495776328) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510321693) (lf 999880487445200916) (lf 6510321693) (lf 6510321693)) (lf 3211559)) (node (node (lf 3288604689) (lf 7084369473998944649260) (lf 3288604689) (lf 3288604689)) (node (lf 140750441873584) (lf 1008923971389489238) (lf 140750441873584) (lf 140750441873584)) (node (lf 131407143526599) (lf 127553683849242) (lf 131407143526599) (lf 131407143526599)) (lf 3375461)) (node (node (lf 18143888236557) (lf 131952938975276) (lf 18143888236557) (lf 18143888236557)) (node (lf 99739700883462732043010058) (lf 1044912088490803208) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202317723697200) (lf 8781541985277836836906) (lf 202317723697200) (lf 202317723697200)) (lf 327691)) (node (node (lf 1035927981531652230) (lf 918839884214009920) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 990910679573217428) (lf 7453340364479616499720) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 892989) (lf 1071984269159415896) (lf 892989) (lf 892989)) (lf 15436144742))) (node (node (node (lf 9740061023700435124228) (lf 8412724189696705167388) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11437512780695877238806) (lf 112157300310092) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913153249393756454942) (lf 127555698065428) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309873)) (node (node (lf 945840594210685075) (lf 864785693569187884) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 8338874188302428700867) (lf 136347495776346) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355080093924) (lf 127554757672992) (lf 136355080093924) (lf 136355080093924)) (lf 3375473)) (node (node (lf 120956816359564) (lf 12214403126) (lf 120956816359564) (lf 120956816359564)) (node (lf 112713566560397) (lf 7969669054559328321544) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 8191246178216592326704) (lf 974947) (lf 974947)) (lf 918839882200645643)) (node (node (lf 11068532865973856059404) (lf 9150548936441364922432) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 122609976631495) (lf 7305577262904345001996) (lf 122609976631495) (lf 122609976631495)) (lf 3195139) (lf 7527046286976412385308)))) (node (node (node (node (lf 286739) (lf 864776895194464284) (lf 286739) (lf 286739)) (node (lf 11879702699) (lf 112156226453576) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 1044926382410612748) (lf 53332287332425) (lf 53332287332425)) (lf 3162383)) (node (node (lf 95118293049477) (lf 589864) (lf 95118293049477) (lf 95118293049477)) (node (lf 1556650) (lf 8412679184486756958292) (lf 1556650) (lf 1556650)) (node (lf 7181475939) (lf 7231817313704694988822) (lf 7181475939) (lf 7181475939)) (lf 3490121)) (node (node (lf 10256777044239291965446) (lf 8265096202707324796972) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1026937276495052932) (lf 136354877866086) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693613) (lf 828759099599880230) (lf 7315693613) (lf 7315693613)) (lf 3473789)) (node (node (lf 1335331) (lf 1008906378532306998) (lf 1335331) (lf 1335331)) (node (lf 15034056848) (lf 6494001586253917896712) (lf 15034056848) (lf 15034056848)) (node (lf 7986667575) (lf 999910180299456586) (lf 7986667575) (lf 7986667575)) (lf 963886877550231636))) (node (node (node (lf 7158066364012550996100) (lf 1026906483658915868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416605737) (lf 1117010363385823304) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909840411) (lf 1044946173620207628) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 1302667) (lf 123152416636968) (lf 1302667) (lf 1302667)) (node (lf 1581121) (lf 125358553464916) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 7305793441184017317910) (lf 15906676933) (lf 15906676933)) (lf 3440987)) (node (node (lf 118759605059732) (lf 1008900881645305900) (lf 118759605059732) (lf 118759605059732)) (node (lf 1035945575395639430) (lf 118759604789336) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503521126143398363182) (lf 7969885243834116915238) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1026906486276390940)) (node (node (lf 30239321546787) (lf 105559156654144) (lf 30239321546787) (lf 30239321546787)) (node (lf 51133264076869) (lf 7453277314084833198088) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956054201) (lf 1044953873959813188) (lf 141303956054201) (lf 141303956054201)) (lf 737291))) (node (node (node (lf 1613957) (lf 8412670146501176623132) (lf 1613957) (lf 1613957)) (node (lf 8855301943827497320592) (lf 954875277229064268) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101305045) (lf 7305658332095684329492) (lf 15101305045) (lf 15101305045)) (lf 3522857)) (node (node (lf 11879456905) (lf 8264961094718503436332) (lf 11879456905) (lf 11879456905)) (node (lf 5033746499) (lf 125358687682646) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394310) (lf 882806692369694746) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506533)) (node (node (lf 51129505521677) (lf 7822284278442500816950) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624688778) (lf 6493920521460625080328) (lf 13624688778) (lf 13624688778)) (node (lf 16175194289) (lf 891813893100847152) (lf 16175194289) (lf 16175194289)) (lf 11543830572)) (node (node (lf 1400875) (lf 7896161332227578953792) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 1044942874816839688) (lf 1761367) (lf 1761367)) (lf 2105565) (lf 1117024658043895920))) (node (node (node (lf 1138699) (lf 1026906484061798428) (lf 1138699) (lf 1138699)) (node (lf 135802505322663) (lf 1008918473831350348) (lf 135802505322663) (lf 135802505322663)) (node (lf 15034212566) (lf 7969876226739257507860) (lf 15034212566) (lf 15034212566)) (lf 3350935)) (node (node (lf 1243039678052057092) (lf 918828887084433452) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 46734412161093) (lf 8486529217773582450784) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076801099) (lf 107764488110112) (lf 61030076801099) (lf 61030076801099)) (lf 3359091)) (node (node (lf 6375612447) (lf 8265060179407863906358) (lf 6375612447) (lf 6375612447)) (node (lf 14832738445) (lf 828747002958528520) (lf 14832738445) (lf 14832738445)) (node (lf 811059) (lf 1044953872617635888) (lf 811059) (lf 811059)) (lf 963875879145439243)) (node (node (lf 15906218155) (lf 105560230543424) (lf 15906218155) (lf 15906218155)) (node (lf 122609976533143) (lf 7231799293808627335180) (lf 122609976533143) (lf 122609976533143)) (lf 3285391) (lf 8264916049926136627228)))) (node (node (node (node (lf 1106053) (lf 864776896402423836) (lf 1106053) (lf 1106053)) (node (lf 11745452199) (lf 1117004865827602504) (lf 11745452199) (lf 11745452199)) (node (lf 12691792317210438565960) (lf 8191147079233580695564) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3293455)) (node (node (lf 7526974222789667537028) (lf 13690830888) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362575901) (lf 1008922871206723668) (lf 4362575901) (lf 4362575901)) (node (lf 15369789603) (lf 127553415413782) (lf 15369789603) (lf 15369789603)) (lf 3391821)) (node (node (lf 14429905047) (lf 116559775957036) (lf 14429905047) (lf 14429905047)) (node (lf 47833655337027) (lf 136355548954736) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175177901) (lf 882806693175001126) (lf 16175177901) (lf 16175177901)) (lf 85770966892555)) (node (node (lf 1368227) (lf 8486511180285328752694) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 7305658325498614562824) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1071978769453793374) (lf 16577781975) (lf 16577781975)) (lf 1117009264881107028))) (node (node (node (lf 1409392645) (lf 10469572636) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446953) (lf 123152416637000) (lf 62126769446953) (lf 62126769446953)) (node (lf 104576584816600607743361050) (lf 7969669061156398088212) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3391773)) (node (node (lf 1433759) (lf 1117018059967332392) (lf 1433759) (lf 1433759)) (node (lf 1441187619047702560) (lf 1117009263874359380) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 13208400242012121219142) (lf 1044942875756363798) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3211615)) (node (node (lf 1269787) (lf 8855464070661142249516) (lf 1269787) (lf 1269787)) (node (lf 48933166948361) (lf 630578716770140168) (lf 48933166948361) (lf 48933166948361)) (node (lf 16108085422) (lf 7969903258232626429990) (lf 16108085422) (lf 16108085422)) (lf 10469212171)) (node (node (lf 88858040197222780681601030) (lf 1080969471201968192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102762974726246480931749908) (lf 891813890416492552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153058410315055288) (lf 8191264204709729747014) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 1117015861950873696))) (node (node (node (lf 319495) (lf 8265105201110486532124) (lf 319495) (lf 319495)) (node (lf 3691405331) (lf 9150539935839179931724) (lf 3691405331) (lf 3691405331)) (node (lf 14832803997) (lf 7231889370199221420052) (lf 14832803997) (lf 14832803997)) (lf 3309867)) (node (node (lf 1543675923) (lf 100067101294636) (lf 1543675923) (lf 1543675923)) (node (lf 13624713411) (lf 1026943867054456922) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266164902) (lf 7305793443383040573466) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457383)) (node (node (lf 86322065875085) (lf 8486367065097252634678) (lf 86322065875085) (lf 86322065875085)) (node (lf 59928551710733) (lf 7969660047360073564168) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248952553) (lf 127555698294832) (lf 17248952553) (lf 17248952553)) (lf 1008906381418037302)) (node (node (lf 11611234467) (lf 954868681233039424) (lf 11611234467) (lf 11611234467)) (node (lf 52232641372183) (lf 1044943974328483848) (lf 52232641372183) (lf 52232641372183)) (lf 17249018081) (lf 16643981323))) (node (node (node (lf 614411) (lf 10469851164) (lf 614411) (lf 614411)) (node (lf 1107989974287310998) (lf 1026932872340865100) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1843297) (lf 7453376399873705295892) (lf 1843297) (lf 1843297)) (lf 3506497)) (node (node (lf 14295408787) (lf 11543314476) (lf 14295408787) (lf 14295408787)) (node (lf 55531042021381) (lf 15033253984) (lf 55531042021381) (lf 55531042021381)) (node (lf 109412288176133265261412394) (lf 891817184522125344) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3408249)) (node (node (lf 6375596055) (lf 7896161326730020814902) (lf 6375596055) (lf 6375596055)) (node (lf 8707854107422429315212) (lf 747672307484590088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 127556101013566) (lf 2023635) (lf 2023635)) (lf 112159246352456)) (node (node (lf 15906218125) (lf 1008911876761583680) (lf 15906218125) (lf 15906218125)) (node (lf 8191327264458147414166) (lf 7969687071156861091852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178761) (lf 8855211860285916020764)))) (node (node (node (node (lf 1204359) (lf 864776897476165660) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 1026937269984591944) (lf 16040452263) (lf 16040452263)) (node (lf 14564384981) (lf 999900281742016524) (lf 14564384981) (lf 14564384981)) (lf 3227925)) (node (node (lf 385055) (lf 116555346772008) (lf 385055) (lf 385055)) (node (lf 35738356211759) (lf 14227816532) (lf 35738356211759) (lf 35738356211759)) (node (lf 13134604257418382426180) (lf 1044926383081701398) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391829)) (node (node (lf 12416376981) (lf 8855401020266358947884) (lf 12416376981) (lf 12416376981)) (node (lf 98530627489893313900199942) (lf 891789700288266252) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080994217999302828) (lf 999900283486847014) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 85770966990876)) (node (node (lf 15235080355) (lf 1026920777712959542) (lf 15235080355) (lf 15235080355)) (node (lf 14430150867) (lf 6494019600652427411464) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 7453376422963449479230) (lf 2039929) (lf 2039929)) (lf 1035945571099918422))) (node (node (node (lf 10000343173) (lf 8265060165114212745244) (lf 10000343173) (lf 10000343173)) (node (lf 132503030849709) (lf 1117018059967332424) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241869901) (lf 7969687075554907602964) (lf 6241869901) (lf 6241869901)) (lf 3211553)) (node (node (lf 2214731789) (lf 136347495776296) (lf 2214731789) (lf 2214731789)) (node (lf 106115624272048) (lf 1026938369496268886) (lf 106115624272048) (lf 106115624272048)) (node (lf 128108608643239) (lf 1044953870872805398) (lf 128108608643239) (lf 128108608643239)) (lf 3408225)) (node (node (lf 10537361555) (lf 1080958476085968940) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 7231754255613330292744) (lf 1663051) (lf 1663051)) (node (lf 202317723713644) (lf 828759099868315690) (lf 202317723713644) (lf 202317723713644)) (lf 125351036780555)) (node (node (lf 127005875364007) (lf 7896125303430559924288) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510599237829) (lf 127555697967112) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007707) (lf 8781650087062056714310) (lf 1007707) (lf 1007707)) (lf 125353654567012))) (node (node (node (lf 1368199) (lf 1026906483659063324) (lf 1368199) (lf 1368199)) (node (lf 30239992635415) (lf 8412679180088710447180) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690034719) (lf 1044931880505704468) (lf 53332690034719) (lf 53332690034719)) (lf 3506477)) (node (node (lf 10403094675) (lf 7896071249239915102252) (lf 10403094675) (lf 10403094675)) (node (lf 14161600707) (lf 125351439925338) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803303) (lf 882796790993436704) (lf 136905372803303) (lf 136905372803303)) (lf 3457387)) (node (node (lf 86321998758028) (lf 963870381587365942) (lf 86321998758028) (lf 86321998758028)) (node (lf 13758980293) (lf 5682272789415183171592) (lf 13758980293) (lf 13758980293)) (node (lf 9445818464107210014896) (lf 8191237171017337569328) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 105557948628999)) (node (node (lf 59926672416781) (lf 8265105220901695832128) (lf 59926672416781) (lf 59926672416781)) (node (lf 122610110881991) (lf 1044953869933281288) (lf 122610110881991) (lf 122610110881991)) (lf 17248821441) (lf 85769020833820))) (node (node (node (lf 1663115) (lf 1008900880973791272) (lf 1663115) (lf 1663115)) (node (lf 16711622839) (lf 126457528238156) (lf 16711622839) (lf 16711622839)) (node (lf 15101321437) (lf 8781541973183208931348) (lf 15101321437) (lf 15101321437)) (lf 3162439)) (node (node (lf 1220741) (lf 8265060173910305767468) (lf 1220741) (lf 1220741)) (node (lf 125907840311491) (lf 126459138850916) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584194667) (lf 127556502716448) (lf 7584194667) (lf 7584194667)) (lf 3506553)) (node (node (lf 12819095703) (lf 8486457137089800208438) (lf 12819095703) (lf 12819095703)) (node (lf 6375989319) (lf 855758700152094728) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 999906881764573252) (lf 958565) (lf 958565)) (lf 126452897726536)) (node (node (lf 3288719399) (lf 1035933474525855808) (lf 3288719399) (lf 3288719399)) (node (lf 9076798001593970114710) (lf 891789696731185164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449) (lf 819740898920677404))))) (node (node (node (node (node (lf 155659) (lf 8264961085922410414108) (lf 155659) (lf 155659)) (node (lf 4228243495) (lf 131954281152576) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348809) (lf 7231871351402665394188) (lf 53332287348809) (lf 53332287348809)) (lf 3260685)) (node (node (lf 81000834017446539126980612) (lf 1116998268757737512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711688377) (lf 131955086458956) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564942040) (lf 1044957169273520148) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342663)) (node (node (lf 1237015) (lf 9150503889449974857772) (lf 1237015) (lf 1237015)) (node (lf 1026937276964839618) (lf 131956697071716) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584194637) (lf 1071965570347876384) (lf 7584194637) (lf 7584194637)) (lf 3391869)) (node (node (lf 10625612834976808796176) (lf 8412679167994082541622) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 16174915729) (lf 999873890375434248) (lf 16174915729) (lf 16174915729)) (node (lf 8121147447) (lf 999907981276201030) (lf 8121147447) (lf 8121147447)) (lf 1026932874287022156))) (node (node (node (lf 1335443) (lf 954848888547246108) (lf 1335443) (lf 1335443)) (node (lf 35737416622121) (lf 1008923970718318664) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711885013) (lf 7453376395475658784780) (lf 16711885013) (lf 16711885013)) (lf 3293463)) (node (node (lf 1187975) (lf 7114276904) (lf 1187975) (lf 1187975)) (node (lf 12819292335) (lf 8486529211176512684116) (lf 12819292335) (lf 12819292335)) (node (lf 15369789637) (lf 972878684648833046) (lf 15369789637) (lf 15369789637)) (lf 3277145)) (node (node (lf 14564139157) (lf 1116987273641672748) (lf 14564139157) (lf 14564139157)) (node (lf 117661100425350) (lf 972874284790382640) (lf 117661100425350) (lf 117661100425350)) (node (lf 62129856897071) (lf 1044942876830105638) (lf 62129856897071) (lf 62129856897071)) (lf 963856091493089308)) (node (node (lf 1876101) (lf 918839882200711232) (lf 1876101) (lf 1876101)) (node (lf 963886882651390098) (lf 7010555456314998652936) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 141303956299993) (lf 8191246189211708604484) (lf 141303956299993) (lf 141303956299993)) (lf 9329000538))) (node (node (node (lf 13221601413) (lf 7896161312436369653788) (lf 13221601413) (lf 13221601413)) (node (lf 864788446912544912) (lf 868424) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241820749) (lf 127553281196052) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 9731940489) (lf 7527091331768779194412) (lf 9731940489) (lf 9731940489)) (node (lf 1597507) (lf 9150593984532266614870) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 828753601236353050) (lf 127008828350631) (lf 127008828350631)) (lf 3391845)) (node (node (lf 15944730714125) (lf 136350985551916) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291179273090748661770) (lf 5534689829625983565832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194345) (lf 1044946175633473578) (lf 16175194345) (lf 16175194345)) (lf 864785695783780396)) (node (node (lf 26940786663433) (lf 8855355995265201438784) (lf 26940786663433) (lf 26940786663433)) (node (lf 972894631594852500) (lf 8191210127429340741640) (lf 972894631594852500) (lf 972894631594852500)) (lf 761917) (lf 15435874315))) (node (node (node (lf 9740205138888510980100) (lf 1008892085552283676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015777091751) (lf 1117004865827717196) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913153249393488019486) (lf 7305766418486741418004) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3359031)) (node (node (lf 1220629) (lf 8855301941074556616748) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 868442) (lf 1613893) (lf 1613893)) (node (lf 136355549880550) (lf 882802288551657504) (lf 136355549880550) (lf 136355549880550)) (lf 3408241)) (node (node (lf 2214846491) (lf 7822338321638029361206) (lf 2214846491) (lf 2214846491)) (node (lf 14832738501) (lf 8191029983444245594120) (lf 14832738501) (lf 14832738501)) (node (lf 974931) (lf 1044943977012838448) (lf 974931) (lf 974931)) (lf 954868679756480519)) (node (node (lf 11068532865974057410572) (lf 117660629778496) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 122609976631447) (lf 7969660049559096819724) (lf 122609976631447) (lf 122609976631447)) (lf 3219847) (lf 7822194192156302082076)))) (node (node (node (node (lf 548883) (lf 7527136358968959959068) (lf 548883) (lf 548883)) (node (lf 11879702695) (lf 1008918473160097864) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 828759097855049740) (lf 66526963769429) (lf 66526963769429)) (lf 3211535)) (node (node (lf 112710479093893) (lf 1026932871938015272) (lf 112710479093893) (lf 112710479093893)) (node (lf 1556634) (lf 963886875604074580) (lf 1556634) (lf 1556634)) (node (lf 7181492323) (lf 7305604289999667413014) (lf 7181492323) (lf 7181492323)) (lf 3162443)) (node (node (lf 84023517546408279781031942) (lf 8412670155297269645356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8412670172895966150788) (lf 1117024657037197418) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315497005) (lf 7231916401692590342182) (lf 7315497005) (lf 7315497005)) (lf 3506557)) (node (node (lf 2886000675) (lf 1026920777310224438) (lf 2886000675) (lf 2886000675)) (node (lf 16107798672) (lf 828753600028393480) (lf 16107798672) (lf 16107798672)) (node (lf 16712130791) (lf 127556906319946) (lf 16712130791) (lf 16712130791)) (lf 1026937272333533268))) (node (node (node (lf 872488965) (lf 1035913683047874588) (lf 872488965) (lf 872488965)) (node (lf 62125695672361) (lf 14362001480) (lf 62125695672361) (lf 62125695672361)) (node (lf 104576584825608357357961290) (lf 1044957168736649228) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244315)) (node (node (lf 1433739) (lf 1117015860944044072) (lf 1433739) (lf 1433739)) (node (lf 35738356162593) (lf 1035944469642133588) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062977070778040516) (lf 7453367393773962166294) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3473755)) (node (node (lf 972878684649324680) (lf 8855446056262632734764) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 48933166964805) (lf 5460866824533992112136) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192058031) (lf 8191246172719034187814) (lf 132507192058031) (lf 132507192058031)) (lf 1035913685262712860)) (node (node (lf 30239724216359) (lf 1008911876090298432) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933972254741) (lf 1044931879700398088) (lf 48933972254741) (lf 48933972254741)) (node (lf 136904835801273) (lf 1044957172494745668) (lf 136904835801273) (lf 136904835801273)) (lf 1138778))) (node (node (node (lf 1105927) (lf 954848890023739420) (lf 1105927) (lf 1105927)) (node (lf 1080969475564880016) (lf 8265096220299510841420) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101305037) (lf 8191102047635353419796) (lf 15101305037) (lf 15101305037)) (lf 3162411)) (node (node (lf 1187977) (lf 8412535047308448284716) (lf 1187977) (lf 1187977)) (node (lf 5570617411) (lf 126458199326806) (lf 5570617411) (lf 5570617411)) (node (lf 9076870068535266394278) (lf 891813891624452122) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539301)) (node (node (lf 85837127663781805736280084) (lf 7896071254737473241142) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1679437) (lf 828743704423596040) (lf 1679437) (lf 1679437)) (node (lf 16175177961) (lf 909828291610361904) (lf 16175177961) (lf 16175177961)) (lf 11543085067)) (node (node (lf 10994466657705893576714) (lf 8265096213702441074752) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 52232775721031) (lf 7453376393276635529224) (lf 52232775721031) (lf 52232775721031)) (lf 1941725) (lf 16107044875))) (node (node (node (lf 106507) (lf 125354795368476) (lf 106507) (lf 106507)) (node (lf 135802505322647) (lf 9150593979034708475980) (lf 135802505322647) (lf 135802505322647)) (node (lf 123160269340830) (lf 8191237155624174780436) (lf 123160269340830) (lf 123160269340830)) (lf 3408193)) (node (node (lf 1243039678521843716) (lf 94565114118188) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 55530505183301) (lf 1026943867457142880) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 108863999754272) (lf 61030076604459) (lf 61030076604459)) (lf 3391859)) (node (node (lf 2080595991) (lf 8412634131997808754742) (lf 2080595991) (lf 2080595991)) (node (lf 15906480269) (lf 7305604282303086018568) (lf 15906480269) (lf 15906480269)) (node (lf 679987) (lf 882809992917844030) (lf 679987) (lf 679987)) (lf 105562445267008)) (node (node (lf 11879686285) (lf 1116998268757950528) (lf 11879686285) (lf 11879686285)) (node (lf 135804653068439) (lf 1044917586317459468) (lf 135804653068439) (lf 135804653068439)) (lf 3318163) (lf 8412490002516081475612)))) (node (node (node (node (lf 1204357) (lf 8265006121918684200988) (lf 1204357) (lf 1204357)) (node (lf 12819226795) (lf 13690830920) (lf 12819226795) (lf 12819226795)) (node (lf 12691900407449987498056) (lf 1044931879968833548) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3326223)) (node (node (lf 7527046280383705464964) (lf 963886874261880872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094009373) (lf 1026937269984641108) (lf 4094009373) (lf 4094009373)) (node (lf 15504007363) (lf 828753600967917590) (lf 15504007363) (lf 15504007363)) (lf 3457357)) (node (node (lf 118209782145171) (lf 8265105209906579554348) (lf 118209782145171) (lf 118209782145171)) (node (lf 47834058006599) (lf 76974068596748) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676941) (lf 891813892429758502) (lf 15906676941) (lf 15906676941)) (lf 117656804573195)) (node (node (lf 1400995) (lf 9150593966940080570422) (lf 1400995) (lf 1400995)) (node (lf 5839167571) (lf 7453232278088559411208) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 130857454469230) (lf 16577781943) (lf 16577781943)) (lf 14227767307))) (node (node (node (lf 4630618117) (lf 7822338307344378200092) (lf 4630618117) (lf 4630618117)) (node (lf 62125695639569) (lf 1117015860944044104) (lf 62125695639569) (lf 62125695639569)) (node (lf 1810525) (lf 8191029990041315360788) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 783713206245867654) (lf 15301640232) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1441187618913386528) (lf 14227947604) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 13208400242012121219110) (lf 7969885235038023893014) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277151)) (node (node (lf 10404098780955983101962) (lf 9150611975841031946284) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1477229061188665412) (lf 6124949611188743929864) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 131957436235950) (lf 1044946175365038118) (lf 131957436235950) (lf 131957436235950)) (lf 116557292929064)) (node (node (lf 88859811084653856798556166) (lf 1116998268757803072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762974726248130400518164) (lf 909828288926007304) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1121531562716496056) (lf 1044946177512521798) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 15033491552))) (node (node (node (lf 581639) (lf 8412679153700431380508) (lf 581639) (lf 581639)) (node (lf 1515669) (lf 116561923440716) (lf 1515669) (lf 1515669)) (node (lf 14832738461) (lf 1044928581970771988) (lf 14832738461) (lf 14832738461)) (lf 3391789)) (node (node (lf 1812111379) (lf 864785691287486508) (lf 1812111379) (lf 1812111379)) (node (lf 14161584323) (lf 123152416637018) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 7453376403172240179226) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083)) (node (node (lf 121506572230805) (lf 105565330604086) (lf 121506572230805) (lf 121506572230805)) (node (lf 12249124504285601153092) (lf 8191020976244990836744) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 141303419314353) (lf 7305793455477668479024) (lf 141303419314353) (lf 141303419314353)) (lf 1026920777309929483)) (node (node (lf 783720904639398026) (lf 8855392024062220468288) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 103367511432038939215151174) (lf 7969903241739952013320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249018049) (lf 16644137080))) (node (node (node (lf 1155211) (lf 131951865233436) (lf 1155211) (lf 1155211)) (node (lf 1107986675685179542) (lf 8855464088253328293964) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332690018337) (lf 7969885233938512265236) (lf 53332690018337) (lf 53332690018337)) (lf 3522881)) (node (node (lf 14295408787) (lf 7822338316140471222316) (lf 14295408787) (lf 14295408787)) (node (lf 97926090784102505085681668) (lf 131956428636256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288167125515646877738) (lf 127556100014112) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3424633)) (node (node (lf 10671579287) (lf 954863182601158710) (lf 10671579287) (lf 10671579287)) (node (lf 5302214727) (lf 765686706262507528) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 891820490707484740) (lf 1859795) (lf 1859795)) (lf 117656804573256)) (node (node (lf 1062946280693907596) (lf 123158187999296) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571222) (lf 747674506507845644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211529) (lf 9150359765465805717532)))) (node (node (node (node (lf 1335431) (lf 8855301932278463594524) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 1035944469373550664) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930391) (lf 127555697999884) (lf 136904298930391) (lf 136904298930391)) (lf 3162391)) (node (node (lf 647199) (lf 1117009263874179112) (lf 647199) (lf 647199)) (node (lf 11732417495893667069982) (lf 8412724220483030745172) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1603345246266892386) (lf 7231916392896497319958) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3424597)) (node (node (lf 14563860629) (lf 9150548925446248644652) (lf 14563860629) (lf 14563860629)) (node (lf 98531217785703672605851654) (lf 101166210785318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 127555698212902) (lf 1957999) (lf 1957999)) (lf 819740903416971292)) (node (node (lf 1417379) (lf 125356540198966) (lf 1417379) (lf 1417379)) (node (lf 14295916739) (lf 828755799051681800) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 7969885257028256448574) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1080981567373705302))) (node (node (node (lf 1122437) (lf 8412634117704157593628) (lf 1122437) (lf 1122437)) (node (lf 132504104607919) (lf 15301640264) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241869853) (lf 8191048004439824875540) (lf 6241869853) (lf 6241869853)) (lf 3244321)) (node (node (lf 3288473613) (lf 1117024657037197352) (lf 3288473613) (lf 3288473613)) (node (lf 1153027620231119024) (lf 1117010363385856086) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777095) (lf 1071984264730230806) (lf 131407277777095) (lf 131407277777095)) (lf 3440993)) (node (node (lf 711654513434574986) (lf 1116987273641803820) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 58829979623499) (lf 7305541231908302716936) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792662171696) (lf 7305703380186586021930) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 136348502523944)) (node (node (lf 819750800901554310) (lf 918839883140268096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311307415701) (lf 1071957875511640072) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007725) (lf 1071984267951456326) (lf 1007725) (lf 1007725)) (lf 1117018060974129252))) (node (node (node (lf 1630343) (lf 85769021243420) (lf 1630343) (lf 1630343)) (node (lf 34638307581975) (lf 9150548943038434689100) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690001999) (lf 882806691967041556) (lf 53332690001999) (lf 53332690001999)) (lf 3522861)) (node (node (lf 14161191059) (lf 864785692495446060) (lf 14161191059) (lf 14161191059)) (node (lf 15235342531) (lf 15301640282) (lf 15235342531) (lf 15235342531)) (node (lf 136905372803301) (lf 891803990382395424) (lf 136905372803301) (lf 136905372803301)) (lf 3506539)) (node (node (lf 120956816408724) (lf 100061598515254) (lf 120956816408724) (lf 120956816408724)) (node (lf 14832738507) (lf 675614713043927048) (lf 14832738507) (lf 14832738507)) (node (lf 958563) (lf 1044942877501194288) (lf 958563) (lf 958563)) (lf 105557948629003)) (node (node (lf 11068316686594672508940) (lf 8412679173491640680512) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 122610110881943) (lf 1044957168468213768) (lf 122610110881943) (lf 122610110881943)) (lf 1157561459784024256) (lf 6715389547731715719196))) (node (node (node (lf 1155085) (lf 1116987273641295912) (lf 1155085) (lf 1155085)) (node (lf 12953526455) (lf 1080976068272013388) (lf 12953526455) (lf 12953526455)) (node (lf 15101321433) (lf 8191264177221939052564) (lf 15101321433) (lf 15101321433)) (lf 3211591)) (node (node (lf 14295408773) (lf 8412634126500250615852) (lf 14295408773) (lf 14295408773)) (node (lf 125908377182403) (lf 1080989262411546724) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315742821) (lf 909835981346619424) (lf 7315742821) (lf 7315742821)) (lf 3539321)) (node (node (lf 14966579351) (lf 9150539923744552026166) (lf 14966579351) (lf 14966579351)) (node (lf 7449731143) (lf 882780298318970888) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 127556503666756) (lf 958549) (lf 958549)) (lf 1105992)) (node (node (lf 4228259887) (lf 126456722931776) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 972854491231813644) (lf 1777753) (lf 1777753)) (lf 3326217) (lf 7527091322972686172188))))))
set_option maxRecDepth 524288 in
private def p24803 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x375c6ea46c985263722251c57d094512762be849c893f15f424f46498df21922361c6f90d911a5638487048d1f1c2434a46578e12195a31ac7090c69004e37880128c3b1bc430e460d8e0218322f0c7010bc119e6380868e8cef19e433b465f8cf2197a326c6790c9918e633c86388d831b0c36046b18d861ac2351c6c30d451a6636186988d1b1b0c34646378d8618da36ac6eb0db91b4637586d48d2f1bac34b468b8dd61a2a365c6eb0d9515c638985708d771c4c36b46b98e261b42336c66d0d750a6635c82988dc31ae437146b78dc21ada353c6e10d4d190637086408bcb1c0c2f2467b8e0619ea2e4c7110b911c1e38785c88e0b1c1c2e446ed8e0a1722334c70d0b9117a638585c88ae31bb42b842998cd20a62009c5e9002517962f280128bc317840094e7181b2014c7384ebf82ce3afa746c5bd1d1939262c88e489c4701ec7114ec7819e0e4a04bc077012d06fe02e81be838701740e141c180ba07020e2c05d0389075e03d81d68653017c194411980b6046204ac0770129024e03b8092813301dc04c40e380f2038a09fc079027d0cae02f832a9c4f163c7134ec585b6381a035c03f00d53b0e10f80b69d83145c2e84ebf80e2035c0a181369cf700c4061861b1cf5196e375865a9d7b030c73d4ebb8bba378a75cc5910b613ade255830a9d6b0504074432d80be0cb2335c6b90cd53ace08d82588c571c043154eb181aa0422757c19503513ab610c85389d57033c73a4613818e00ec70040a38c26028a2f1c5e3010d3aa612f85ec9d4f19f42fa4ea5869e0e3a348c7030d210d2e03e834a9caf028c72b810a869b01f41a64ea381a202da750c25f00193a7674e834c9d3f00bc0434e9d804202da74dc4750719185e30b80a29d330144085460d8c1a028a377c7090dde15c2331c5f90cc539de1ee8e6588fe11b2323c0c1038e07f400641b584f609d2006c0511cee1ae432381b5001a000c7324e7780a217f43138e769d2f15641254e958ab2093a749c1d9048d39b600980a31cda179232ac6b90ca93a4610985388d0f19b434345e38bc6028a307c60f0145186e30d80e89d1f17e43024e8d88720e6c22d84309ca7017472941cf80e6073a745c293045a0ada744c0c903de091a73cc077019207bc73c4e878dee19c2742c5a11d07172437a87090e0d192e375864a9d030a1412c45f38be61a8a729c20f1ca51aae38486aa8def1be437b46158c2a028a34ec7090d3939fe07c82588c37186c38185f68c9f1c043274e7d8c7e17e637885f89cf701540e38e7a821f014c0518e57021d39ee01880648c071c0c30146618cc208e273cc0450125194638186508c87015473c45ef82ce051405180850bc718343808600800b190c32385e30bde17d434280048c2318440514005800a01a2340c6f10d0139e60c781b69cbf01dc72f4e7780ca00040844e75807e3802133c21b00ba099c7294e739cae028a2f6c5ed0145188e37886229caf188c37886108bdb17b430946658bde1992002c005063d187e380861e8bcf014c2f3463180ca028c72b85f48c4b1b8431845ed8bda18940844e7182de0422737c7010c8518b6381862c8cfb1c0433e4e6d8e06183a735c63b031139a60628e67830e028c72b863a8bd702a412345e781b2028c306860f0c22178c2f385eb0c7618b431181890272116c0854e658212019430f87010be9398e31e8e618e06186a72fc363069539762f786468db31c2436c4e5b8c0a39662f5861d01d1198605186611caf1c043064e5580ba086c729c195037d394613e85b28dd3017410d8195038117c62f886e89c9f01046fc4e4d88263882725c4530785392620d85b4833b06742bc45f38be61bf2723c11504ed391613e85b49c87164c2eb82810b69389e2e98e269c8338240164e3f832e01140d44e3d81f238ea333c7130ccd38ee14482589c7311e434e87090d7938de1ce841d1c6b1154719c0fb078938c61428e2f82020962354c5910846175c143c2870b691a7e37c869e8c671aa438986329c5b01240d44e2b8d3638a638986a89c4f13742d846a58e261a92712c245047e02da711c21503ad38862cf8e1f88f21bdc37c86be9c3b15fc20183970761386e0cb82909c330a3c70bc29100f6065c10b81d69c2b0b6c1a445b98baa16e2709c5d50bb213a2193c05f065216541934e118d06383e37086249c1b0ca425dc4bb098615e2705c5c90d921be43854e09833215e2703c05f064d38162eb85b89c07146c2e840cd89d2138c2c7857880d70164066806a9c03016403543fb81e6067c016434980fa0d221fac3fb0aea0fd2240c48108fa17426ffc0a908e137f61fb83f50b2a37ea6fbc07d05aa37da6fdc05f05a60ca26fcc059019e01aa6fbc35d069137d61d183a51be137ce2e482b30e0e1c243374df1834e06840164def88ae17426f6c57b0b42127c6f5c6f50d8f1c243634de983c2379e2e4865b0dd61c326f2c51b1bc7113c2e84de18aea05dc0bc82749bbf16f421e833f086937762ea82831bb710a42da40e381c604fa6ecc57b082616922d1c57b0b0e168a6ebc295052e239a6eac81f05261fd26e9c39f074200b26e8c5091b9f08c42a24dcd887216f422d839b085d26be6e68409081626ba6e6c9ab082627726e5cdcb12ba104c4c24dcb8812102c4b04dc9846214240f04dc7836207222cfc57b0b3d) (q (ReplayFast.packedGroup 6 0x1eec18682f11af91f1614490150162108c23987c520254056059805f00ba163c2d984d50ba614d23e2c77f0f8a0c643d1501380be361a808c1e9048d403e02f805d201b1244269500b80be01645da81c71a993f8e0538fe28d0b00841af8348836f07f43424005800a06da804c2c9065e0c72803c0ab0a71401610080bf0c211a4e1a385290dc21a4a801c2e30af106e610181b8a0031b54357463380b6016409541518c6605427ffc5990af13fde2858ff69ffb0e7c1854ffb85e23e927fcc27b04b13fde177849c8587172c1614ff58a0a110420682f11eb13fce2e7816102be010c04b4ff18d321b327f7c51b012207da7f6c50d052608b40f34d819b022efc1988d8a9fd72e3c68a83311a2d3fa66858d1909de34827f3c5d70b653f962c785b29fc7151c1c94fe1883e3efa7efc6a307613f7628885d09fb71a5437a85a49fb3161c6f64fd78b9e07da7eac07700f23c127e9c44d08323d427e8c48d093d3f3e19f842e9f9b0e641d94fcb867e13da279c6d509e53f260fb80af014a093a2a0c6690be215027e3c06b05893f1601780671d1e1b727e1c5cf02c13f0603b807908a205827dfc5910b691a7e34f85e89f7b3d741d84fbb8d8e1a542b4849e9f731bfc2d04bff828e2ffa7dbc215033607027dac047012d3ece0ca81c0872311cc05483909f630dec16684b306453ebe03a83790c193eb605f80c516693eae2468dec9f53128c7d3cdeb0b413e6e02d8f9a9c67114420c839d1c653e96246849c8f0f013476d477b9f1202dc03c82908eeb1dec3ba82f10f0d1dee17982ed0ef53e8e2bd8e838b460a4c7414fa1852608c46f94f9f8a7e3e762f886fa9f37017c1fa4c5383fa08046294f99885a0d127cbc1db1e393e56312860701093e4e0b780d9026d3e4610882469f1f08441554f8d9d1e020a389c0390e253e2e277852a9f1301ec10b80b69caf014c72b4f8783b6063c0e74f85809a00b27c1c4971f03165c2bc4f7f82ee038408c4f7d87ba0caa739c1691ce60432128c4410d7e11e2124c251015609227bdc2a105193de622b809102c93dde75182c48b7310a42dc4f758916127a7b9c39708020eca7b8c451090d3dbe22685d09edb11341e14f6b8b26137c7b4c5d30b651af631a86bc9ecf085c1554f6585b60ca27b1c6c30db50c462e985d0860f0c1c00d83109ec319a42f885449ebf032c04b4f5d8d461c1a7adc5d50ba13ce627f8f389eb31a74363849d0ad60ec27abc30107910ff608a859907f93d562cc8274878f0e741e34f538cd21b5427b4f51873a0f127a7c599022a09d27a6c5dd05813d2e31b87069e931af423c469f8d3e0eca7a3c5db0ba11afe35e86bf0d3a1bdc1d985670b3d3cde2228f369d0f103c1d980e702c9397621d8e5c856b3a1c15a4f458dee168a7a1c23103c53d06093815e9e7f3a0c2cf4f3d8d2e1aba79dc19703ad3ce603a80731e5d3cde038806f1e6b0a540c281509e673a343568f318dee167a797c48d09ed3cb62ee85d09cbb0e6421a468580aa1a143408e5d0013184400481b69e5701d41bd860c9e530b4c7034f27808e0252792c31f1d4e01a2791c61f0c013c860a580829e3f02fc1a88037010d3c7605f8351006e178a78dc45102c93c660198331063e3a9c0334d5b9ab6358c19a8d569ab70cc41998d5a9e2f00ec04a4f158a9a14ca789c51b06e93c4605585349dbb020c76e8188808301047004f0f82e6097c0844ecf85a63b3a786c4850ba13c2e0c08472898b131426485789e1301dc0b14f0785be0b742bc4f0588aa0582387c1f30e1d3c0e15d85d09e030ae41088e949dff092c77ec5db05813a560688e949df705140c34ef980b605f405b4ef780ce3bd674780849d370d3c74d45578aae1742735c61f1cd53bce10982469de315641c74eef8ab6154c2e84eed9d360622775c4530ba1396609b8e590c5d3ba62ad85d09d4708447514ee78a2637ba761c1811d853b96164831c9d4706047514ee381b60462770c17d00b63b0a76fc189010a3b76301863c9db70b5c1864ed9888e172276bc61d0c093b56067838c9da712942bc4dd59baa03a237cc5f90c3a188c37c80669da300bc0324ecf87da381a766c5550a9e1742765c5f51d793b260fa85d09d63032c0ad836d01293a7e01c80e89d330b4c1844e0d80560c2a6ebce090351375630f86189b9318347354713875e03aa388c21f0a6d1c3e1b780968e1b12ac186470b8c3203a2384c0d902ce180431581368e0b0b4c185470381960dac04b470185a60c3237cc0eb0806042a16cc5c90cee0ad216bc2d905ae15e21b9c04503ea0dcc04b45e782e2179a2f1c06f0bc517be05e85ee8de3017c706400580ae00121fdc0fd07f51bae0b48eb08dc705a474c464782d2191a36ec06f1d3d01a6028806880cb0144032406780a2019a27cc5bb09f113d62dd84f489ef16ec27b44f38b7613ca278c5bb09e110ce2de8432885f16f421744a18afa128209bc071026d021e0378086827301c409c432180ae0c8218fc057063d020e0378082868f01d41a3431d80ae0c72191c057064506e602a81b8836f01540db410b80a6042a086c053021904260298108868b01d41a2408580de0212044c06f01110ede2bf83b6876b15fc1da43b38afe0eca0e8c07303a116862bd85a0886b16f421a44318b7a10c22d2c57b0b490ec62bf83b08daf) (ReplayFast.packedGroup 6 0x17c02e87990ea211dc66f4be98ef2017c15d819308b23e6c02e805b17d236146538d1b1aa21ce61ea81c70e712fa602f819308b23e6c02e805b0666329468b900b0f7f0f4439c477980b60164098819308b23e6c02e80590ef230fc5f483cf0f7e1e643a8847716e92fa602f805b00b22fa261fc0590e6e2f723bcc19308b2017c02d80590ef22f445b283d5186f3e6c3d1477983260aec22c87790bb2121a3bcc4591f36017c02d8059186e2eac5b183d10ef2121a61bc4591f360f3c3d147798bba1de439c4751814e0e4c3cc853b08261e84141875097d32d8c5c083d108ee1e623dfc059079e1e6423b8b888577016c02c813103261efc15d8bc78166029c777824e970b36a419a8dba96af0cc41998dac8f7f11642e8848716cd1e56053836920420e3a3c8c40b08061e523a1c1c70e85094622783088327094402d8059032604c23c7cbd5065e2f323c2c0151ebe1dd628a85d08327095c0c9473b82d2062a167c021002a0d9c1e0830884a309440c98059059e11fc0938bba8e3702cc053824e8d271dd43c282ef0f1d15c621d8fcc859f09440c98571059d1a36053854f06c20e3a2b8c33100be11fc2b842cf84a211fc1674571824e361a167c483090a109416745299b363c046ae42cf814e0b3c6d78d7d0b5e3b342e884d5871e145c27442cf804200541868ec10611094612887b68327016402f819318f2016c13082510326135402c805f16a2017462680a70726156419d8c5a8327064c19982cf190a321c23f8bc6859f064c19882cf0cc10cee0e3873a859f064c1988333059e017402d804f1906313c61b8c6f090a3114294836906763c9461f4529804200542128308867703640b480c1069e0d741b58c7f17d20ddc168c145204d0b3e02c805b04c311fc095419380b22d6419d819300b60164210812a83270f3402c800b169106460c981910ae1043e25982090c221a04191800f05a20b3c087826104ba167c2b886f2867701645ab805b025611fc02c8fe716ad0946058805908ea1a4c1288b57169211bc02c8475079a2d64005c05b00b22d1c0b480a7072601745a5805f16a2013c2ac8fe3169a2d6c62980c506fe12cc00383230016003c72b40078d061a047078611000e042a128c33b08ea1a4c02f805904a22ed40938bd0867711d43be80b100be016c1ff8413080e1e8423883f484a31df43c88693014e016412b8393177a3b3412884371c3d09463be8693170a095c02c80a707262ef42ac8ba5018a01745c78fe3177e12cc1bf801100b62d840b48bbb0162013c12885a50d9a1c6c346833b059218443409025064509463be8693170a029c02e805b00b2013c5c78b61072605a429d85a5177a1c6c7f1855900222efc5d2837f0966031430a82510dc2136429487bf18e7123427f849e970b01645bd8127170931ae2298ecc98cb1a3437e4c618166029c2a884e90a32092a39bcecd0e6d1f0e245849c8e6f029c1c946938d26095c39b479188261034080879484a31f0c12885a50f221bf407d86c10e5e111423c46938d262f1c6434c3b809e05a431844d580be31ea268c4d50ae61342349c77d014e1a4c1c9838d18760ffc209840d080e1e543d08c5f88a63d4262ac36317c930ee02e805f189a156462d81c70e7e169437e86c108f210dc766469386621986053838d072615642aa8fe300ba40b46258c7318b2030c0e3866118be31aa330c05d189612cc104837f00b630c4053838d069e0e4c29d8b67016602c4027801d003e01d4166869309de31540eb81d90cc217440b78457027e30ea62fc35f1d991cde053805f0e6e31841c9838d0662317c632902d86ce3b3239bc05b00b204c439b877d00be10ac1df902d205f35fc1988d88a05b029c1c9805d0ab240b48148331205d40b602c805f1fc6360405383930ab214ec1c680b1205611cc6be502b869e017c02e805b009e0cc40198d17194a33bc6a68209018205a403285f50bee17f479586030cca360c11d8363030a021460d473787fe10748158331014e01741c9838d0e6e40b42ac870d205f34540e38d4a8e1b008400a870ca05b017468f8d7f038e0d9c7778d548e6f1df439f82510e6d06de0db800b064540ae02f8bc71b0d40a602f805d1a2e402c2ac8d88a04f01bc01780850c0a18042fc86230c1a01940d781089daf052c76b4bf197e233040a38bfc97e3052c0a18bf09eaf0e742298f56a01f13642ca900e9ce7097c1038e72a04b0f3423950238962139a810c021002a144c288830aa03f0b341a24f25816200746f7813e81d30e641d8869b1c5210c40a180e896672ccc59a814716d52cce0a5814316653b5e0428ed701d5004610481fd177e15245d240038022000c792501d88e62e1a80dc03300ce0be433d85f6a03309041624fe7816211ca3a8c79f09ba1d42140c59305023f9a80bc5190ba140561cb83b0a02708d415b4f1985923c623bcc76b046a1e7a3bbc779080210343bb47798ef2100c3cc479d8cc608e23bec28900b22f1c5dd877d178e016c02f83f51b22361c654833307a61dda3a8c79d0ea206c439c4bc7816211c25b3c0a70726144c1c647c5838e354a3ddc05b00b22d9c12f8bc68efb108c3e285af016201742398d1d0f8a1df405884730b5e017c7f18d87096636523bec7c50b5e02c4213842308e6029c01080150726137426f877d0f22))) (q (ReplayFast.packedGroup 6 0x2d3c5da8b8f16c22ecc1be8bbd02ea0f541648fe30ab236045d284b306461a1c38b8b3b1d623b32008c10f001a004430580590a862e2238bc06f03fa02fc30b460b8022043c02c8b7a80231c5c08782bb001a064c02f805902da1ddc5da8bb306fa2ef416484830ef200443c28b3a8023182c0538059009e01bc05e80370c2e00441038203071e2ec45cf834f010a05141458b6c8ef3016402f8bb500b62d841ea837d01661a1c19184b109661de45df4785890a1e142e8478d8166029c02f8059009e007c1c7834f0a360d840eb8bcf17420de410185e303b6092c5d547858b96029c1b78785071d1dde006810f09061e7c02c877716b210a426a473980b2013c39c86171f5a02f459c473983fa1e3229bc37d016601643438323096212cc39c853717c11a4e053838f0a221a4a3cfcf0d00191e660938b588f1b080c5ce47798a8e14da39cc0a70b9e3b341c7851709c11c6602d80590a862da238bc10f001a017402c8b8f1736150e24184850b5e17ba087c00d00be017408785431a2e049c62645ef89aa17422a1c00d0bde150c35fc485090617422a1c10f001a150c35f805f024e310235fc10f00be33ba2a1c0a7072614ec1c685430066043c15d800d0326017c02780c102da1afc81790291fc615640328d8b205617d41c082090e32183235fc16d0182029c1c9838d00be013c0938c7b0ef23f8c2ac8c7d18b60e040e380650bea3ebc3068c7500de3152330c25f0c8d17be087800d0bde1ddc02f8c7b0b5e13522f7c5430066043c15d81930166029c02f805b009e007c8178ca50a9e1a340ba838f1b0633bc1a7851b06de0de406081d71836350410185e303b6092c6a644d5814e153c26a4543821e0aec006805f1aee049c6344459892212ba0dbc1fd0bdd043e22c833103260df415d800d014e017c02e8059009e1e340ba83d50cc240bc68a810f07263f8c2ac8d811a9612cc06181c7036e1d42087c05d1a2a2cac59483d502ea0df41ff804f070633b4210842901821e7c38b87390f42043c2d28f9d0a8519860c9800d05760cc422c878d00ba049c6258c710cc216bc22784210d7e1ce462c46618cc231c2314c4630cda18a23c6c05b1946049c61844598326003415d833108b21e3409387988f1b016c61883d50f191e663cc845906620aec0c980a700ba016c6518d15071e1ce42ac8d4a8f330034053879188420e323c6c37d014e017402d804f1862312c330838f0aaa05d424185590f0a31645f1806f0ea11c6e2418ecc88b30cc415d800d00be40bc0938c7086cb0d9418442bb801a008400a82bb0612029c1b2c42507190aee15d800d024e003422c83648d7f31842ab4459889e1afa1b2c05908b20b9c0c9805b06ca0f545a3866118710d960c9845905ce0d94330878c8aaf3c0c2ab871a8f1b0d941a7837d014e017402d8c5118720d741b5839302ea32045f58075005e02ec3c68fb11912153462e81c703fa30ec623478d817601d402e8c510166013c00f867f0d02180c30886dd040607640eb8c5686cb01641be805b168e0d941ae836b02ea2d4c5978b59014e0e4c02c805d1696013c7f1855916b62d347d8868120090d960378075165e0d945a942cf859e185a3bcc05d00be31340fe82070412316c6338c7d0572152438d4777824e003222cc00d08b2120c35f44598f6e00340c982bb00be016c053838d024e30cc0ba835d18ea0de422c879506ce1ddc20e82e707fe1de43d485a518ca0cda3bcc45b0f451dde2d685d088b3017c053838d024e0dac5f2806f06ce1e542e8805f00b630cc02e8c4d00b22d440538393009e16b42ad842b18b60f343a842bb801a029c02f82bb0f2a116478683931d9a362222cc4590eee01643868bbc8eef064c1be8021002a1164184836b06ba0aec00680a700ba016c02787771b1e32ac68f8c1f00ea05d41ea80bb0d7e0e4c3bc87511aa91de602e8d1f00b632ac010801506120d746c7804f0a9a365c10480071f611dde22c870c8d7f1e547864459801a0efc1dec05b00b204a2167c66d08cd0aee0068021002a0ef41b38308801b029c0108015001a0aec167845906ce0c24226838c88b3017c02c82d185a22ed419a8d7685a30ccc1978bb2859f0aec006805f00b2318c5dc8d85059e0cc46bd42bb832611647cd800d0576113c2268021002a0c2435f825705a11dae2c2859e8d7f0a243c8878d08221e82168c05f00b22d5463b833118d90aee00685cf014e0e342e68f2506be0db422b845306ce0d3c21b819308b23e6c02d805905120a1416882bb0d7e0f545b2833119611afe3cc878d0e4a1e843b586bf0677061423d42d18eee1e443c642bb80be017402d8059009e2f4465b8d2d1a0230a46d98cd902ea03041bc80d905a1003602d877917d2003419982bb04ae30d215dc193001a0f5422c8c36801b064c22c8f9b00be017402d800d1a5a0cec64d400d97d2017c02d800d04ae30ca006c193057611647cd805f001a358c19dc3d10f4500360fe8779038e030c0c9817505762fa419d84591f360034750825b0f7e017c6cf8487016602c42ee82aa86771cdc19d47518186071c0fe860d1cae17d40008064867711647cd833b00ba016c3a88d6d1a721ce465e475188b23e6c19d805f04ae31da19dc05f06660cec3cc875108ee341219dc33300be017402d83d1080e328419d8c9a8ea3) (q (ReplayFast.packedGroup 6 0x2406a80b1053e1b8c1e68315062e004c2398c2f0ab23052294c169018200c406a80b30042005423a847f090a10942d6852906120d3c1c180110c660a7c7878c2f18423c0460a4633818202cc05386230c7e062c156824f0e1a305a294c16901aa14a4311863f0312062c0a582ad184a3a5460845ad88ea05a406080a7002a043c3198529853e3c3c2948dae81d305a4060800d0662002c01882eb01aa0174074847f090a10942d68643053e043c692464388ea030405380150c67188c31f81890282189e76480928b5b0bac23f847502d2002c06a800d00ba16b46038d25029639ac14f45ad85d611fc005800d00ba008400a8309069e1c3406a8c0d1a76150c791829e81d305a4060803107fe0354053805d071a0d3c2d6861b06ba1cdc6068d370296150c76b8377059a181430086070c3a188c33c8641053e0d140c4843901d1186e053838d069e0e4c02e804f1a4e301c7f1855900de150c6948d0f0c020dfc304c2010c1916b60538393071a01741b58ecd1a4d06be30480ea801305a406080d51d7a071c0fe85f50bf2187c73786e306320c5c00441ad829601bc060803101aa013c2d680651baa05a4060803101aa1bac37181af035a0c5418b8e6c8c130ea421545ad829600c406a861a877b02ec0188021002a007c25580ed061606a430e834f03b2181436e42eb8016039c31942e98296050c5fa41b3856e11ec3608674802700d403780d502d2150c05e86050c02188c009860d03660422087c795014e0dac1c6838f0bb2043c2e842b98f2a02cc05385591d2a0e3c1c983671e590a7e0ba83d5021503b638683a901d907ce0ba8108803b08c414982b6801b0034005805f003a33bc1de8ce9053e0ae40f982e905d634122a8c68b07190bae0538015012a155c228838c85d30ae40f9805f1a0a0db42ab42b980be02cc05380150126025c22b8d050aae1544125429f80be00c45fe80bb053e0ae4302808303b202cc05382ea8573017c02d8c9301aa017466f86231e1e33d47808d04853f017c5fe805b1926035402e8cdf006202cc0538bf1057233d40b9820704be3c3c313866b053e0ab412381d903d20ba467142b98166029c02f82b90516338c74982e980ba017c66f818f040602ec037804f004200540e786530caa004c30486dd069e0ba46828eb719f10ef6005805f00b6007464980d500ba337c0068ebd03fa17d4327861f1e1e33d41de85ad17fa2fc41458f8719c516b6005800d003a017c67783bd0282039c02e8cdf1d7a17d42fe86651cde07f40e380c3014e005404981d90472341429d805d00be337c02c805b03d6338c09586430b5e408a1dec05f00b6324c06a805d1cf6337a175c285048d098600580e70779007600e816900b6017c0b68cb902ce323c005805901ce098402d805f014e0e345b38393197609462aa8f24803b003400580310162029c02f801d04a20e341c9834f0b5a1be439f845308ae0d9c09f8bf10e2a1c8c38482eb0eb618142a18c2b0ab2304c0e3871c8eb70304018805f00b6013c2fc80651d7a1d6c65d855919411d6e31180d50dd606b4009470980be016c6118cad19aa1c242a1473f869e017c7668eef006230ac6b385431d1e3af237cc0a707262d9c1c6836306da017c2e88ecd1dde152c6df82090182017c0278db71ace3cac76545ad814e0e4c1c6800d00be002c02e8d170b5a30241b68ecd1a6116b602d805f00ba326c06a80a7071a0d3c5b380c10062052c2a18ed70c0a181c1d486230df219043718d2d03120f34215877d0b5a116c2e884570e51182e0a58e5b0a850946005860b04a20164073805b02561a2e241878484a3003400580310c7a180c073805f00ba016c02c804f1e36094438a812b07fe109421084290e461c94399857f072e16142cf86fb0de61a2c352833707b20bb417580d50a8617946048b1d0321182e23a800d01820624128c0b10282007402f800b04a204fc5f842518282029c00a8095089e039c02d80590f0a04aa006c05f00b2002c02d8b6301aa00341288bd1170205a408586230c7e182c241875b017a1cfa3adc48308ea016402f805b16c605a40c4814b0e7f1e1459f460b80b2017c02d8b63001600345c0816901aa042c310805900be2e04053838d0c161cfc01a8039167e0dac5e4473f869e180c02c805f00b62d8c06a805d172a013c2a18b3f06d62f241b1871b179e2e8416587168a87052c2a1471b814e00540f580928c170d3c730860300b2017c02d8b63170203540a0860b167e0dac74f8bc88e2f01cc0c785e48c1700d42a1c0bd0109094602c805b07fe039c09541938c3a18ba087c021002a1134128401182963b7a006c0110016016402f805b001a2e04073810f032604aa19cc035057702f476b41938016016402f8bb501660ffc2d783390d161bec2d287cd032609fc39f8e950ee208d45d5419380b2017c23f8bd30b5e1214053838f089e016c5b1816900ba2e543ad825f17863c045d580c50f0a174459f80350f19043e005800d01ce1c6c319400d879a016402f805b16c62ed4053800d17a20e341c980110b5e31ac215401180b2017c5ea400d87a2101c205877d0f69002e02f80590326003408780110576002c0938b508017002c02c87988017016c02c8127168e2d241ea800a857700440538393021e0aec0c9805f00ba016c02c804f002a) (ReplayFast.packedGroup 6 0xe4c2e88ecd0a962fbc64e8cbf09a2052c259872e809f0d3c02d805d009e173c2e68f2506ce0d7c64c8cb517da323465780e900de0ddc0db8c9e81db02841b6833100b6029c1c9810f1d9a32d2050c0a70719008600880a7071a002c004805b00b20284598814b006a0044053834f0a8618043158b67072600842e68f2516ba035c0b381368043016402d80208163115c0b240a18012004402c805b014e0e4c1c6836d00433b345b44011801200340058021066200c4241847f090a11d402d80a70ba21a2c3ca8c91196632d45f680c102da153c75280108043002438c8260803f114c1e4401588760e641d84013806a0042004c2eb00160034004801f014205cc0108015061a109420e8013032203540588059021e2d0459a807506ee03b459c81fd01660f542378b428323017402c810f166d004e00a802106160d3c18683a901aa017402c803500260aec5ba401380fe0054010830b069e02c40538059009e004c5c1839306ee0b340c881ad16f23eb41038175203906b602c82b9171106460fe820916f215345c54173832208e41a78367060206b401a80d500ba01640b9860b16e905ce01a807f01aa0164027801316f22e0c7d681fd06ee0b34103817502de05cc5c38b6b16fa11fc3be842b079a094433f8fb117163f8c5c4425180b2013c38b828b16ed081e0278013006a01fc03780d500b217b418b825f0c061c5c5be808516ee0a2c5994013806a01bc06a8169017a004c2a1419181aa02c402e8059021e2d0459a8b3700ea0ddc0768b3903fa02cc1e683d5035e2d0a076c23906ce06b2050c01f01da0baa009c6050c06188c18b810b01420c5400940ed86ba08e200fc01f00420d3200fc00d05d600241de80ed0016035402e8059009e007c0c88377059a081c5c98b7f17522f040fe8169018a3aa2103c0d500ba01640278039040e2dd45bc8b7d03fa05cc787825f0bda18847d68e610e2e0d945bb42078072035402e8059009e05a41288ba7171a3c3c12f82070c4217b47308717017a2e7459c83659d6a1c6a128c16901aa02c402e8059009e03141288b91055e07fc0598365079a0f540c58b9908ea11ba128c0c502d20354058804f03fa17b405983cd07aa1eec0d7c47f08e5064602e8059009e2e0c5cb8bad178a05a406281fd055e097c5ec8365031617b423a837f1fc62f6a00fc00d05d600241de80ed0016035402e8059009e007c5c18b9717962eb40b482c9007203140fe83170c5a1c5c5d1828b16e2050c7c940b382d2031472b401f801a0b341bb826105d600241de80ed0016029c02c8251003e0e345b38393069e0dd42a885cd08ae114c01c8f2516661c8c39483ab05e216f439580b30322108c3be83d50e4906460b487230afe002417583ff0016035402e8059009e10ac39983cd201e1694085872f0de618842c186030bca150c0c88b3681670164599805d009e2dd45bc8b8916d63eb40fe85af02de06ba00fc3bd00b2120c23f8485084a10a400f816902ea2e1a00fc5d10166016400f8529069e3c4c1c181d70a6e13545c4453780ba016429b85ef173514de166837700b2013c009873916860f5429b455180ba01640278b9316fe004c59e4529814e01641c786931d9a2f32128c37701aa14a434580a700b20e345b3839306da154c0b485570aa203141288bae8aaf3b3402e8059175e07f45cd455380b209445c44551814e0e341c98b6706ee02c402c8e57079a0f54237825117bd14a634580a7071a0e4c1b680b100ba01647668baf17122dcc5cd8471018a07f40a185e717bd0ef61de8075014e0164294836d06c60dbc2e8868b072615545ec4529814e15421dec07500de029c02c8b410d0a2d14766868d1e1a0e4a18bc621062e183a0d7c0d51cae18341e68619035d0d9631f863b0c46183418bc317021503b600482eb04c2003400580a700be017402c80e901da154c2a6855b09a22f840d68483071a3c9422b836d16661cbc2598b9a835b3bbc076c0a7071e0e4c07681478906121470140ed8166029c12540e98166029c0a3400985d60984006800b014e0054198800901d2043c67e80ed19ce1c3c2ac855709060e4a076c05d021e337406a80a71d7a17d430f829f19f611fc1c6839306da3b32074c009001a0cc400580d500ba03a46708cdd077a2fda074c009001a0cc417582610166029c07480ed19fa051e2d785591d2a31841c984831e0503b63ca823906ce3c0c5e340e980120bac006800b01d203b405d80c317f103b611c834f01aa029c0d68ebd0bea187c14f814701da300429d847f072508e60538021002a0d920a3cebd0bee180c0188147010d06b606a8bf9077a33aa076c03101aa3af40e381fd0bee17f473086650472051c0768c02828f035475e85f50c3e3c3c2fb8e610c0600c404281db028e03b46628cf705163392074c009001a0cc43a18ce680130034198800b00620bac06a80a7009e03040b480e909060e341c9834f06ce0db41af861b001218cc6088d5902960ddc81340e9801a0cc400582eb04c2029c02780e9001214a45b38393035a3ba4053810f07263b346af41ad814e0e341a78393009e002419885ad0c6606b4608463382d2030406a85590a9a30946d8814b06fe409a2d6c0a7071a0d3c1c9804f001200c406a85ad0c42180c73085431dde03b460b45ad814e0e341a78393009e)))) (q (q (ReplayFast.packedGroup 6 0x1c761cb8b308d0b1e7c342871d0f311c5e21d87168f3f289c4d1879e951710e454d4a2795162a8c2058a1a934710142088a26804701e40118b82814f10e4053479f946e100c56347999522101c511478d8b0e160c4d1408b81160c1417f830108aa04140d08bd8814f3a3422d878c811711540538b8508aa2ea428b879906ea022c1c940a7820a1154053879f172a38c42ef479f8f3e11545c2c0fb014f0f245e8839f0742069c6f880a7012e05923cfc455170a04143cf83c897b700b409e8b8297b32f440b2815f1f6a04f4053802c97a301e47844bcd82ca031c0954bcb8b0e16144a74bc78b7a16ec57249ed8b7a16ec4f64bc5888610e44b5434d869a0dd25e1c20d03ad2f060758e6303112b8e57185010a062422571c9410a1e2a0a53fca7f0a0613f44a2493d88b61e346e64905927a140428184fd120924965e08ae30a0624925e0c4fd0a12248a587cb0f0a0613f44a148d38a0613f44694bad9246143c5324b858a2211541ba8ecd095e15dc5c28e1897531444188492f89fa140c4974ba79c0e134a5cac5171bdd1e6622a851706022e542e884af0b561e625d1c98d087a25b2338c6590ce20acc14d828d02ca073403f81e2974308c432c81e700fe05925cfc5bd15cd2e7658182f315052e6e2de8b54972f1a5433782b685c70b8c2574b0f961e142449f4a7f962214244a0493d972e29fc287893c973311142218840972f141c284890295ff2bfc284850512652bfe57f850d12792e56171834c9727010c0494b91888a10e442f4b8d92821434581414f888a053a345c4450d152e2e107855c970f165c24c8578968b2d1406e8290970b05541e44b8385220a3c10b81d693832e0c4e0843d13d12e0e21c8443137d2dfe40a8439102d2df62bd8f3e96f30b9c5b14b779bd6167a5bac511092213642574b738b2a15e25b5cb6b0886111441f4b7196e22704225881696e3110c222880e96d729ac225886496d32da4538844b10d52da6221844510892d9e54e843d14ad2d9628084ff14a12d8e27f8fa71f492d7e1788b5d9f4a1b367ef86cc96b311245ac4b5b85e62cc25acc43b0882216a5abc43b088e29a25aac39916612d4e2c18ae0969f0bcc7ac4b4d85261c1a530c43b088e11045304b4b8876110456d4b4987060d2a5a3c40f13252d1614887a9027d2cf60e6875a967311044034b378916160c6f64b358b2e09da599c4231d712cc62bf8fbc85470a8c3bd4b2f89ba16ca1acc3591fe2127258ecb1d0bd12cae1709002965310142078ac291ff13fc47f424781a2091a58ec6c305d52ace150828e945b28b4286850b120528b6499850f14e923fe281850111fd286604087070d320d6242ac855143220dc221884a943311142258a4e90ab111c2208449107920ee02280948f9b21442258a5485b3061416c47bf89fe270a3ddcf5d076d1ede09f82908f6b101442a47a985520a323d1c5bb091a13fc3d0ce0b093d1e7e170834c8f33114c1ae83c3073e0d323cac59509ad1dfe004877e8cd71614335478d8d563d223c2c5051fb51cfe207873f0b491df620785a48ef304d40b047778b0e3a123b8c3a300591d6e27f8f2e8e87161c2d0473f88ae1bd434e8e868ac316ec24785830dde1caa2afc6a30d9914a6294855f0ac213dc80084348a531bb43758e290a511ce62bb857307e51cde0bb80e1027d1cce2028f3e8e5f1b0423d472b8dea1682391c4db09221c8a22cc4db08b11ca636c87258dce14f2127c0d1049d1c8e2c784cc8e3b10242098a188e3700b438cc3a50af11c5e1cc8e5d1c560ec238ac31502611c3e27f8faa896b0c6425a470d85e23872384c6fd1bb11be6206840114550ad615a85a28dd716ec7a946e38a0a172236ec4fd16091af6206840f14891a4e37a859e829f06140a7468d880e2a3a345c18508f61af40a74685881a103c2008a2c8ceb2c3c2828b008cd7102479f4665809a3ada32ac0bd1db9004e05e80128ca701bc802464f81820622175c4ff05d50ae62c282b88c872d5c5c2463389fe3fea30dc0d11de118660688e968c1700d479045fd82f611c22f7c17b027d150e01a85428bcf176c80c45e589fe3e922d6c4411ee5156e065870e8aaf02ec36e45538baa3f822a8c0f91ff1153e0bd80e28a9b010c758454b80360d2229bc48f09ed000e25980028a5315ac21a44d587ba3ca21ecc195037d0ef62868f748757083c0e2436581b6005c014830d18be0c2a0e1c19503850c5e2a28f9d0b490c567718132800b032c04c4003800600120dcc18108e1063e0c781b884c310ec13042eb85e63e92174c2e905d6141c2828a7485d70ba457f850b14fd0ba627e850109fe29da15dc9110a122aca15cc405072e0f62130c449088e20ea128c2e917fe330a11cc44d0789081e2c48585161906de2cc8597065906b65208521148d06462cb8491099905ce14881e91c3101660178058826f031c78b410f8fca1fbc17987e681db065c0d440e9893200b2050c4bf0651017e0cd8e2280b712ac02681a909d207b42d586bf0ba20d9c1c5405981763e34032404f8ba6008614485b280231144006c5d90ee9002e285849c80130bac02d805900120034008800b16be029c1c683310042016c1b38c908043016c05383931d9a3252005c01100120984006800b01ce00840188331014203b4058804f00b6029c02f805d16ce) (q (ReplayFast.packedGroup 6 0x40e1a18e19026a040c2de843904aa154471b85e11236232c334c4ff091a3f622f0c57d0a1a17844f0898905261dda2f0c50d091a3f642be8895129d0956204874c8207041422a80091156095449489f117ca2b9c11681028867179419f86c51c5210ca1a1c10504b20a1471e8e19178e2fdc09a857d06862b94500893f08720a4c3768e291d1a38dc56843439c7a0d0c21c8aea8687123471e8bf71c3204d42be849f0f461b1471482f51d1a38dc4f28293123d0bd64f78293124d095627f8b8c84a7008c334800917d62cbc2a8840f173e15ec1298941140626945c68e8284a7103c5cf84ff0f3e386409a848d081e2e7c2bd814117ca0e645f782930e961d3c46a85870b463cc437a86ad0d3a1bbc72e83b3002a094c12a834305ea17843854bef881e13fc4ab858717d12fae4ec857b17d62e7c597891505261a5437a874317dd19a63348bfd9c7a002458446699c7a2be4011866896e70e8c24b8b728cd338f45fb866897f30e8c7c14bf78a1a13fc49f46699c7a251c71e8bf716262f1c220857d14120a4c33486cb0bca0bc45254bf79c7a2aea5fac2930a1a15f434a86e71b9d2fc633c8600969b2d342d24b1d8afa16ec58e4beb8a1a13fc4884be98b3e2d366f58fd096971b1c7e843579e7a0d5a338cb4b1549040e5a686708163040c047c08f01612f8e03e8e9c945b13ec6f78a2c965f110421c8a9c95ff174c2c9827d165d1b260248eae84530a4c2be85c90cbe1b242778228926b2bfc27e850309fe24d25d6c51306212e862dd8e0b1f4907960f28b538cbe1b3a54bc44108722a5a5a6c6c31fa12cf61788b9a8e4b3fd439244f38cd21234279458b8d862e8225bc48f0b1614840d884b6966327ac149892095ef40042784ac780560e9a559c33f06ad1c5e7148e8c8dab0cfc17980150e2e1a8409a86d5167a0a4254ac2d706152a1e2068b5e8e3b0bcc38e48ff91fe28b2489ce290d8923ee783832c916315f43d148a185e600542afc55f0945225614987a28fa716ec2818b4c8f3f15fc2208fda8e9b16147994709845a17246f9865f03c30a6c18b81e08d7b0e8c6f84555846208bc442454185360c5e0e6828c846f08d446b422984620a4c2a0408b9c7a2be2011c2851cfd00260118ae7046e008c71e8009173e022c57a8ab7148e08a435e8a8305da00543518708846f008c71e8b128047002411b831712522b6c28188ab1466104c494877d00462ba218bc2371c7a2baa11bce3d00122e7c04585550f3e2e542ed8a7f045222c44988a39154a2bdc1178411062d08a65ca85db14fe0ab404581410fa608dc450822915710a661d18578846f0e640458b950bb61f4c21c874c8453104c21c857b0b4a0c5c37a86fb0dfa08a411782370d2a17c4360874f0e960a6429e84790702117430a474d88261d342d247d394fe289447a888d1492103c3be479f9c7a00242aa808b0f3e29c451c8aa5067e0bb420880150e2e1a8c09a86fd1566168c4cc479f95c6022c5268e3d001215543cf802308261f4c5ed88a1122a1df455c47d388262254484877d150d1e7e5718a2511ea285c446840f0efa29242ed85110ba238640ab813504b226fc13c86ad1e8a25923bec22f062d15560458af91496251c55d879f118610e45ed8399081a2a245ca85db162a08bc2a285550dcd1d3637a85558d3a0ecc0738e808047176c28885d11c32055c7404009801238f43be8b950bbe2a5451c40098116008c55b80231c7a1df45cf808b153a2e542ef808b08722aec48a8a2513b200242818413052613645638b7c804738f43be8023172a177c54a8a468047110471e877d172a177c5cf802315d627c45198929081e0024281829309b22d4c5be4023972a008c281874d0aaa244a011c441172a069c01187d3081e23ec54ac55500130024489c5171c3204f40d38023122612bc17e8df091f715fc5f585e917363cc4173858316ea29023e9c4410a2e115c5048a4b128e1f4c206829312262e6c1738ecd095d1df6045877d154a1df447e8e3d15f224c44fb829317591df60458a4d1c7a2e7c5f8808b149a2e7c3be8ae707322b8c5418a4717d22a542168be28efb022c5268e3d173e1df447d8a6915d627c4519892905da104c1498b3116f91df62bf808b149a38f45718bf517b6272c544890905261df25fac57f14962fac3be4bf191ee2aec48a8a2513b215ec2098e8317df15444c04bed84fa0962218ce2908612fae4dc829311e92fa61cc857f069e0bb420683b10e2e1a8c571833f0e0e280c149894097cb27c4149892897c70bb42068e3900292f8614185b68dcb0a447b3828e8d731ae43724bdf85da38725e1c5671e7d29860cb8bc28e6716143994a4d94c229325edc399067e2a5620682ed07620d5c34b86a0949f0bb400a48f791ee143c280891091ef294c28188f6937f0e646ef49ad935a0bb44df4a4d949e110c21c8a4c949f293c21e8a949663159c598477d94c22e7c571877c97b312447c0477d8d2a2eb437a877c973f16ec5cf4bad94c228e456d8bd908222e6a47dcbad0a02140c47d48fd97b6140428188fc97b729b4287892c97b329c41768a38922712542498bda85770aec27e850312252ea61178f60970b2a942098a24932f265c206896295b3110421d8ad8958f160c5584a27845a0aca4d1c979082225823cfcb130a06251a3ccc0a50725) (ReplayFast.packedGroup 6 0x9961c0847880ab014c02a82648f3b2ab42128af0838b08740e2476b822a04c2034c0c30f3a01a22f9c5f30ed52ff601680f304b12a6e13e8f688d6b09ec5fe8a9a88c7118c09c862d0d69318e14d81ab04e5318613c825898bb1234365849e8e5315ec22582951fb513c639484f0953709ec54d44f38afa13ca62cc42d198d315e2598d8898ab074c0044c538062035c0a180c10272300c0334c5186fa4022627c377059a0c72626c0d702ce04e2625c33506a23bda623c47702da193a622c0e10bdd3106067847f07191c9628287248d131a743444c3f888611e21ebc39707ad30ee1ea8d1c98732e3c2598bb4829f0a540a7460b817a182a61bc5931bb930d602a8e728bdb014c2f6400780a6001a619c16916cd30c62be8fba985f10f42f44c2b892e381a614c6c70945309611a8df297bf111c5ef4c2180960c2260bc4250471304e03b807d06e930463218bdc981b045c13b4bff80f201ec14840f1805a03c409e83a517fd031e0638096980f124c17f84ae980718b42fb49618b2e134a48cc96112313006016813d051d2ffe08880e48533166414c4bfd832a2512484c909080a10444d54bf79c0204aa49ec43912792fd617f839f07912fbe287850313891c662ca871897d706041474be581f205925edc44108f52f5e054838c9787401c1c64b9d809a12ba2f5c0b50bd52e6e068838c971b401c7794abf81560e3238ecabf0e3a2b425c2cd3517ae071c6b54b5b95762d6c57c4b6781aa042a5adcb1314962a244cb8aea96af115408283c9073e2cf61d089a38efe37c24b0c9a30826258235ec6bd1ffd2cc60d28511123d1af650386bc944f0a4c5134b2f977235440e38d1a963b05fc0954a9b822a25147aa8a9784360702548c21f0a71258e2bd8fda92c3256c4b0840f12c528b628781e68ce32cbc3384a078b321c62381c0470e0527960bf81308ac315ec2b049df843a07023a8c0550ea12686221847a932f14045ed4989995234746a98bbb1ae61984678497f977a35543e9c1c71a3d1e163e98785170925162cc8e4687fb0ff42154919932e25fa3e9ca4b1576103457c47858822103c51c458b81be15e22b6c5850b062b3a1c2c4511e59098e5ab8b6680bf008c2a880091232017a058cb790795017e004858b0b3a02c4114893507fe11441c280f902be3c6c274861300be06a409d812b0332065c3c28107051a0a6c10f87d30f1a16846f686f30ada1234245866704c6268248dc91b08221014515491b9442102c54749099352102c4e6436186c21742465c2f11741162e71e8b13126a38f4004845101f2162a3e9c595099d0e161ff800908a20e1405880f902be38043e4cf7f02551e161558f3b05191dee2468ff68eef3dfc0af474d815602a4155432d85a60cb236ac3890ef508a611485510da91c7619f8a5e8b17251c5048293128e2c542c58a088dab1b540828e19001238cc7bf84510796393c09546d5884a002220fc78d0b3d08a6011822885eb10ec223896a84530bd4114841f156d12d621d844714c9107e00485d91dce28b44a08a0305262d5c5738b9d173508a617a822900121764773841f096a13fc14986d50e3a10ec5cd82f1142d1c761498a690dab13fc2238b1c883f00242ec8ee7083e27c2114c2f5045200244ec8a9d122a17647738b6705261764773848d09fe16ec2be87d30d62295c19f86eb039a0a4409a8bc3086919ae2cb84ce8a3b16ec55b42f5926a0bd411444b592521b54484441f8daa272a17ac41f05ea2d3448542f5896a0bd44658ae885eb14744a08b9f05e914765cf8bf512520e645af88f4896b2d34501441f969a2ada17ac2930afa1e12161c2f30eed0a8e29084b48453002422882f5045223fc20f871d0cd624fc3e48ae507320b0c2ee82a30a390b0e5e388950e990a8e1c485dd08a217447778ff3058604ec151466b85ea08a420f866b0e3b0bd4114841f1575147628e85d0883f002422885d5083e3d6c28e85911d9a16c2114ce3d00462fdc55d8229127e2804572829308762e6c1788a448453002448c8abb15d60e6411446ed81820ddc78c466b95d61b5454442f58dda23fc71e8023178e2aec44a82f50cd62f1c54486d50e9a24fa17ac2f50e391bb671e8023123510c621886ec9237246c589492796a6079a48fc0090d471764351491b80122b4c55d8397045224662ec8ee68d4711442e84229928e28245e38bf70afa00242288b1515d610ec3e986a30d620ecc073815f026a08a421a490b95ce10ec55b458b8b163f42465ca07128a29241498b3c912b225421d843d14a9225654d844714cd1dde1788a148e9b2ad45008a8105262d6a38ecabf0e3a299a335c39907362a42045c385016d0026045800915e20024045866b1605017e72a805f051919ae011866b0e9a38dc0458009152d1d363a68e370cd51d363a6808b001216ec49c85030aa21ddc4cf85870af63cfc2078aac8eef27ec14989388cd7022c004866b08722b7a335c74d0b76022c0048e19026a1ddc3d1866b15991e8e28189388f3f1024546466b8af619aa3bbcb3104aa277c14989188e9b022c5fe474b8bb63894162470b8b2a15e4074c49701d1040e5c3802c8117040c57a808b0206154433489988ddf0bec1e446ad805606a2045c1030115178627f8dec84a71024207890a8207094c0828259050a040a1a1c4ff17d1))) (q (q (ReplayFast.packedGroup 6 0x205a4c5c035017e178a1abc587131503fe22d835681eb03d407f802c98d7059c6354b4f8a162d3a629c16718a504360b4810c98f310f463c4c8780e6321a02fc49b00bd08a624d82289d13111479a4e8786ee407a143c5d7050d3a0e2ee8f709c7f07ac71f4e4181a23bca377c4530ddd2bee05d8afa98a30f3c6284c4d8286313263dc39d18f5016e0cb805a8e6715fc39945298b7a14a25afc4ff16bd2a1e2208a8696bb13fc5ae468b852a1a2a1acc50b06b1228628588a08efb14243be49978876265a314c62916cd33560248e4098d702f466a41ef82de31aa064c1ef019131b60ed8c6c9cff05e47c44e7b82f603740ab813e8433086479d4e498aea09da64dc57311f52b2622182f3081e326a20dc101159106ce0c281b28787106c1e18e489c8b33740044427884e391273cc58f0e46403410e83d89ce7161420784411c4139be283853c8d3f15fc34f4119986e0462736c5dd1eee3d32731c4251c6939867cf85a0969f111c5a74a4f8822293a143c58f050d309614a8c249cb70c045ba4e51836234c2723cb0d162a14845894de784f611e45fe4db3852e02042258de703cd33162be857f14390fe60258cc4833b09d413b821b0339066e0cd828d0522086c0bc82aa87870e747a883c300960c2c169811d07f11b26364825885070a0c2118fbe97d310245f44be59b66133a0dcc1b917c938e60b48188837311440dc48cb89fe232a049c1eb0125238614b829511c11eee2bf87ba9c67012c76d4e2b86f23e62711c051038e07f43184e1f8bd215a424e477181be1dc2548cead15220a32081cf830205383628585011605382e06e813e9be7010c04a4df18526079c118822d118137be2078b7c827300dc05e81451f2a04e269bc5151a6d249e493849e9bd7144c2ec8de289e713fc2794ddd85e6002a6ecc303003d1eae2b48dec825f09ec7a7411595b600fe3d7858315c2161c4c8858515821eac2c08115084225140dd803f07460c941fc403f84f6373c024803f025d373e01680f31ff1251613d89449b9b124435e446f82f611ba6e1c57504e936be28a851b071d0d5e21e8501067e0d5c63c405d80ba36ba6dfc0d1072531de1ce8c8c959310747a84a19852e143c50c43b1880a0ec2551c2e709450ec61cb82f3088e0ec2538cdbf0dea1a7436385750b2a2b245518dcd1b9e31dc1738a71095a3762538c5750b2a2b245518dbf0dea1a746e68dcf18ee0b9c6e1858f00461b1c2e885df1bba29c45988af10a16128a6eec57518ee0b9c1808dd995e2179457a4dcf8b1e2b6c6df85750b2a2b2455186f50d3a008c4fb8dc30d8e16f42cb89990ce22a9480a82e71b9e17442ef8b7515e21c3451c4dcf8af613ec74189310a32146c5788af505d629c26e6cadb01ce04143388fcd1549370e22b845514e22a945ef8a389b7f16545648597133215d42d18aa387fe101471a8aa490a32144224844515452b660168dd305f631da545cad915162a8a6dbc5cd0b960dd4049c0cb012536ce2b982728193032402280971cf2115c7448f470495363e0628d8e9b6317340b2415d82f2057204cc363013136be0ca8d3a9b53102420789cc9aeb0e3c6ba83930a363cb26cfc20d2021366e2558306833b06740e04d8f84021842050c2d3014135d61c7844f072533ee1bd8cfa9ae705b47d744cb879a381a263c4c7099615e26b5c20d1ad535b606080669ad707a430c4d6386ba38520c0c181035d357e0be8118868f0b2c1a34d5d82d607fc3064d599e0e381a69dc2d71f0934e60f787029a6f144c7f94d3593e6103c4e84d2d87c20f6c2bc4d2993b227dc2078a089a4f0fc42bc4d2582d20f4c08645ed81aa17b2687c0bb1f8933ee1028f8a83670a5422281b299ef003c18e4cf5852205e41464955855e2552675c5931ca11f8e14982950fc5339e214842308d93396207833a8f7b142c28087bc99c30e5c20283b29827145c6094be78bb23dba128c25117cd304e22983011825317e20e810118bd2bde19f850115ee10ba66ec51b1bdd33662848fa09537164c54d4cd5828a0622662c3bf0619330e28b84ae972316ec280844b0d2921a62c2886896ef273c222881090d32ddc2f2485190a211044344b7f888a110442649e996fe111421f89e895af2e44433843f15ad32fe2dd84fd16f932ee14b84450d292d4e28681e716a6127265bce8f0aad32d606a8175021532ce209889899633a9c6274caf8c06150a656c0cb06d63c9a5d0c4ff17410eae309812a838b07141d5855c995709f47b54ca79a3e32ac12f8d74993f03742f74c9d87ba3b1264dcf590d2532660ea8290992b00647064c9185260aca647c1a50491323622983010785281e503802c97d705ec5f54c89866e1a2400a4c8780a2030c0fd80a29907161422d8e20990310941e54bc181aa05a45e040c78076031a63fc0451ebd31f6319841116ed31ee7e9844d0832012c1e14c7987363f3a63bc4550791000e1bf800298eb114c1e54c438afe112434a44b39a6e36dc2598dc2987b381c00d8e0097cf2f9c61e8145188531c612b82c498df087c29a4c6d805e020a219c43d086531ae06c810a81df18740774c698b3a13a2633c3d308290c7e1668377063d2bee017806695db02a41c74215802e00a418541bf9a2e097c6b8419b833608540df4aa795da2a9c2078afa98cb09e423cc04904b1) (ReplayFast.packedGroup 6 0x112421d880492ef25dc21f88009abf202421f898e973325ec220899294cb1f7c22288cc94c727346218812930f261c42f843d1081261e21f844b14c91d565cc8f4f089629b2361c3571d0912762bd85e91d0a1b0c2b285850b0e12744c3471f8e3e11143aa4a5785262452521ce8d15bd27ce4e18295107d2196432829513e503de07b839f13450c5e14d81e3862e078a4c2c1311ea6357a4bcca630896290a424c849130a25e2424c40f081225d22e0c26114ae170241bc837109e111c42048378892112c52945c18b82171c1308849106d3d6e4c9844510113d6621f8ad49ea704cc06d813098ab0a3467a82aa96530a3c146813b18aa02da4cdc58313352616202898494a3142c52948918fba0204448474b8e9625ea4cacf5313291e7e594879e932b294442647f191c61fc4149881a91c70a5414b88e292fb2654207897c9333266420789809eab3d54429844710893d562248a578896295a59ccb3912f211144004f538892111c41f499d852a0a4c3fc48d1933a233c27f88d0933b140c286899c9e9f2e644334f179e2e259c22588009e2f112422387fe96ff2dfc78b8a9e9e9b061474549fd93fa140c4714a13889a106a477c455020a2fd459e83c491db284c476850111dd284e281850f14253bae28d8eea9e97032c41d496b889610fc4b54a6390ba10f441f4a43887e298a478cf4b1486140c4784f4b89fa14244774f4792ee10f44b3487b852e0a5443d4b3988922ce27a2c51503ee004441d4a8d8816104454649b193a210444d84f11801221923a5c43b131d0a9614282a50e95330e09382c085fb0bf46614da9808a01240b24b8b8b762c4207acdd301e9277e14d8a26912f03441254887910e225a46fcf11072503d607a8c16902b0e2477c452f91be0a5c40a41c18382277c5c544cf8b2e14bc0de84ce939f36a44ee8405139d3cfe47e840f11ed1ed63da884a9e7b20ec0fb4f358342379a799c2770dd209d2798c41d18ed3cbe5eb84708fdf0a4c14a87ee9e5b00ac00d81a894a3112c5284df9825a04c401e8df89857144c2ae4849887a212244cc0a908e51e7e3cf8a9e912f225c2048898969f0a9c15480b69477114c1cf8dd301ea0c0c1e54a1194222d3c51d4041808204aa268c4d11856133a793ca29080a2872508cb4f0a0228426d9c5cf0b9a15724b0c57707d225825f2c50f1b65084e2cb821104262f92792c5bb16053c5e5bf844910c9376614a8c42941b0e8c3854829941a37644144c5d947e292478b86fb18ba291a791c2f309453a7e20c8e9e9e43024422b81609d07167c37a86c718e6291a736cfc11cda3a0a78bc5a10b0e259263cd00118f13c3e78386f09e1b09ec717415182a210d2506c43f089628326ecc43d104903960728dd900592b663fe843f12bd20ae415844b088a283a415c82b088620921e4c3c907420e7c0d1819f0059058e22a809102c604f45e881a3033e2b62784c1051d9608e40268ffc990710e46414f03898a0ca2724c5771c9124360bc815e877b0ef411686cf0c9a371a3bfc77f12190a663bf829885c31dfc1704cd58efe335207ac77f01e939fe3bf8e7e9bcf1dfc6f34e6d8efe39b26e6c77f1b99373e3bf8dce8ee31dfc3b840e98efe03a2385c77f0e15040e3bf81029a771dfc69d4ad98efe2b6238dc77f0e352ff63bf8bfc98031dfc60040f18efe03c235ec77f0d79022e3bf808a8dab1dfc36a474b8efe1d2a761c77f1d853a8e3bf8ea29c4b1dfc71243fb8efe0fea6fac77f1be902de3bf80b6805b1dfc0164dd38efe374a780c4ff0a0a290a406c7e3101a0a5c46b4b4f8a1613fc50946cd81f23de2005c44705e62b242b285670d9a002a349cb4f0d2531762828c5c9c97161c7424b5d872e2d72563c027158d28f62dd8a469447289c4dc466b8e9a0e3a161ca23058628f217dc2fb1c9506ee0dd866a8547123c1514eff850a3d3275dc5171d753bde2ee82c49de7144c7a34ef18102079a774c5d91fb939862c184fd0a423982617c5bd185d1cbe37e81850e5d2b262858ac88be710142f98edd88923b72773c10504b12d2e27f8b4a9d7b13f475e4edd880a405276bc06b02513b4627484d28943122c25044278b26109a29fc4b70d7214fa291c5230a793b2e22a83ca9d7b148429e490d8b160eec66a425384a6245c202890c874f11341d34d458d0a364a102cd451ad2081469f4d4583f608046a24bf380de01d45f94de19bc2382a75cccf1183a05146684a07845a08d44a143618afa15fc55543578b0a0d5a14cc299140d0d7e1af8360836b165c0da4eb782363fe25f4c58517d10b8603e82e11bcd228e228815e85c30b847c14837906e210c41c82610e65221e202840f114521fe14282bc8d9722fc43f8231110d128636584a086e30dc47934c03989a300c7534e858af63a1275ac0a907253ac622d8a2e98af365c62b8d1e8f9b1f34224844710853aa605a80a902fa3bfc2f54ea7806203040324ea580e607ec308414f829e11147a549278526143411689269227244c6ef434d8122146c1a646898d1229e428789368d1314342858906866f100c70e8689066d39266ac84d6974315f45d04dc39d4a18fa10dcdc304363922752c62303dd3a8605d8ed09d3f0e747b64e9d873a37f47b642d9888a0b6274bcb15118608d45044e93817a021a747c44515492dde5bb84490882)) (q (ReplayFast.packedGroup 6 0x1542c385a10dea1aac12883b90b36069437e86c10b762da474285030a02199e47e833b0fc9166e0d2829505261fa43f68e19026a3a343f543b9834a0022128c59b0ed2388c12887a300aa166c3b486671c4609442dd83b88873277c14643b98872392a128c10108a61bbc71183b918ea0f1418183a1033e00b403c807704a21cb21dcce230b0e168408086ef08a60ea45ff8e2f0792048c0cf83b901ca04d456686f50d56290c3ce47698b36015433387678b0e16ec7118b6b1d0a1d962808a7a8ccf0a54333886e8b37166c0b180088b3711547ea810100120f242cd8c950ec9166e2c383430b362b323b2ce350ec7068c6e9459b88aa3f5408085870b421bd435583c905ce2d8c22a8fd502020f242ce8ee71e822a5409a859b148629c23aec5bb1eaa392a3a3c5870b421bdc37a85bb0af614045c88c2f1c96110c42d46d78dae104c2058a5a8daf282c2048a0e8ac31404394452f951a3c9a292cc5d0816215c21f8abc896f37ac4bc426584ca2b0c2098a2884cb102c51f40558b0e015429782650a4a1d1c2dd85a10dea0694473882313b23dac621446188c2239c2dd856118861b5c43d84b711c51d1e212844d020208e45fa83a10be72ffc4d1456193ae274c25b88848a4b161c29282651212167c37a80550ac22dd417389d913ce1a7476e88228ac3161c484859f0dea16ec41181a50be6237428185608be7161c2cf86f30d4a1bec36885bb0e8e11242f98b7d101a09743f845f38a0627f412e88d68a4b09942888be70a5d05263558449138614940a489be8a5f26bc02a85bb0b0e15ec2cf86f50df61bcc36886a504ca14bc5bb875d10262674742850311ce1f8446d88d70be609741738b7513f91d760d282648e8f26a44e98def110914be08089e90e8e069435585bb0af6204c2978f588e8f069428188d90e8e1cfe18086ef167a007a297c1a51022386409a8e8d0a5d15be4f489af0e7e16ec2b78f588e7f3d74333c5c5169915be27f89fa8aab16ec64145258b761a545c887be88c31f6c40f84b71035117e1488cf51c15015602a85bb0b0e1184132845f01f22cc42928f7911ce3a1421d89f08a7b0bf44d145258b0e01541328b3108c2117c2dd8d5d1396111c742404188a210947658bcd0081148e3bd89d088c3015422885870b4209941ad845f121203e40b2815f1efe184c09589e708c211ee28b86be88c3171c37a869d202a11440af81350d5626b44df89ca88bf27641adc45101f610940af8ecb1efe0c145e68bf684cb161c2d086f5169627ea02ac9f708f6161c1ad89cf0b760154132844115ee32fc22f84611662278a230c3970ebe2cc4473445f8b0e16ec3ae8af684cb273c2c3859f0df617c459889d709fa15142aa81a511b5015623d858706b6273c2cf86fd0d821bcc33386fb0be205042e2846104ca2cc400480910e7e15bc1cb80550eda278c291852484cb161c1ad89cf0b3e1bec2f886fd0d8211ec23085c70b8a09944d589bd132e276a132c59f0dfa1b0437d85f10dea1a740a08e7308be2cc41328bdf0eca1d8c4e385258a7a15142928bdb018a387a230c5c70b8a05044e687690ece26a4598846113ad1dee4dd877b13511d7e048873e88f70d6c4e7868e86b726bc1ad868f08f616ec2c3875d13822df23aecb311ab90d6e4fb84550b3a1a3c59885df1d820d6a347ce2313f511ee1808b5686b7161c2cf86fd0d821bec2f886f50d1e171c2e2814104ca0d6c3b289bd0ec6271c230c5231c9a14f42a2847b08c239821adc45501f6059403f835b05ce2d5a132c75d0ebe26d44d389a11cde30fc2a2816d04ca39862928e689c47161c1a14e219742267a07bcc13191a0c0407b8c748e4f1c9c4d14a5194a22aa23d9c50316991cc63d98f370e61387e2208bdb1c4205b47334def891e06c418c84b8921b04f448686e4925b00a45064903925a268448148e78a0613f447348d98a06140446c4d5d89fa14044e34a7394e6398453b4a6386622ef2529ca53185e2a6212ec3970b0e0972463c5bb1e2e1a54407c5030a02231a3f3c29505261f9a2b0c80f14c509762478561063212e412e82b893bb0a5414987de9027237440989dd1907140c65d482b901a20ac4768f58920337ac4804a879bd620e2109c0bb150d083e107821282c704140b1400b881e002a636c4191d3916fe05d8c6c8ac7158c2df4bf38812320a5abcfd516ad23be7ea88ee837712640dd42fd89260bf25adc07117e50d862bd83608ddf0e7c377473f88821cfa545ca8b16b5312e2be8e1e8c63014431843c38b220f0a5aec0c31c4528662258a1895ef11046f744f189fa13c2543c0371895118e0b884628f57136c73c44f38b7613ca2dfc5bf0f5523860628d5c90d310f457b4847881621a2001c2090005205e27f8a868547162415147b58f6a103c20488468ff71fec14b88c49023238440b480f91ba0a5c409410f901e043c5e5869311b60a5c408410f8936171c14982950fd2043c5ae87e6901f3db4407829711b13db614982950fc926764ce88231ed70a5c475481d9ed6239414b881c9ed70a4c14a87f29c9315d47244f69908a1a4c4294f678a2a2f9a7aec86f052a27ea54ac1a315293d665be8e4b1b952a4e5498a2f080a28927a7c86f087e2b7a788caa1088a213a549c40b08222a4a21cc0091e2210e4222885c9e233d64788497792ee) (ReplayFast.packedGroup 6 0x2a9a11cce370e1e2a7a0f1c0f5081e161c02a8e370e1e2ab20a4c1a50cd234d207ac0550b76161c07a814903c6267411c885515c62df211cc5a30dfa1b042dd8587083610dc3a38b7d0a06199a0f1c009029306940a48767029203d414a8e2310dd05260d280551c6e05240f18587068629ea114c5bb16ca09420f1c5bb0b0e140407b8e4b08860d0c54f414980aa161c1a18148829b223c53b823514e505262e3814914f605042d186f50d561a7456f8015873215c400a89bf067e10bc01c80d702e239620a4ce37155903de2dd8501088e392a07ac5bb0b0e03d446c80f716e226745be40f7801203d60d2868e81631a740a4857080ab03d41ff80b100aa03dc549410f81f23c6c0af8f7f0755031e2dd84ff16c60eb4742405580aa03d40588a93018e0ffc2dd8587020231d41738b63021e01043f7814d1c9605766f58934829b12dc292410f87fe08e41d0857518ea37ac62e819f1a76102c3cd40c787fe161c2d086ff0cee1bd432b85bb018e069407b82530526140c4438e4b144e08b4745829b00121ed40a681e2818f161c063870f0f3d031e1ff8587020231d45bc8264816303d41ff8055021e02c40ae80c704520974281850111ee101447c425d80aa03d408783ff02ba031c05882290eba0a5414987e7080a1fa2114c3ff020208e41cf83a104ba08a4281850111da102c47c425d852a0a4c3f1840b0fd108a62c385a10dea16ec2bd8e4b1052102c3938b91087e29620aec10f01ea01542dd815d04a63cfc1498e4b001221520aec0b101ea0ffc2c380550b421bd435588ef0b361d1c36b40b1821e03d41ff858700aa168437a85bb11fe057405880c704521ddc334899484531b1c2dd8dd904b9031e22880f91e36031c0af40b18b7604043b6844d0161057647f815c821f069407a858700aa168437a86c704520ba408782b506361d7414a876504bb101412e8838863716ec7d5876c856b043c39680f50b0e168437a86c718e614ba114c0f500aa167428a810f00222f9c11485c30b8108a62c385a10dea1b1c2dd857b0452101415a82951722376427f8a5c856b2a1c12ec2eb10ad08a62c385bb16ca3a1414a8fab109905762c38fab04c9043e07a85870e1e099207ac05502ba0ad4114810f01ea11242c385a10df617c43fc8dd110ed03d615a815d021e08a407a858700aa168437f86770dea195c0f3c853122a2ae42e185c7003a08c40a681e6821f08a40ae810f01ea37ac2e1859d0b8108a611482b502ba043c07a858700aa168437a869d04ba1dec22785170f3a140c27e82bb11e2247470e82e7034e174470c8db7026a0cf418d479d8b76161c7428fa3052a1fe23bdc5870b7624143bd877684bb08a415a815d021e03d402a8deb0b0e168437986a50df61b4437a869d0b761ddc3bd85030a0223b447c8e1d04ba0b9c5ba89008ef7161c2d086f50d3a3a147d18dd91eda1f8c5ef87e88eef23dc3f38e848ed331f462e42b5834a08a60ae80f50b0e08a415a8449068621ba15ac58706862ab2114c15d021e08a46f582b50aab13fc27e8b06856b161c2d086f50b760ad2114c15d01ea08a402a42b59d0a2d2c7ae42298452161c2d086f50d3a16ec2bd8555026a0a3c14d8769052a2e446ec82b509fe050c6708a5c8ed30d0c41f885717be20b22aac5870b421bd435585bb0af6155414a8b911bb217ce27f8a7a8aab0d0c41f89bf10b908a62c385bb16ca3a1414a834310990576087845101f23c6c0af8f7f02ba08a4309847b02550c6e2c385a10dea1aac2dd831b1cba24947d189288637161c15d8a571d0908a608780f902ba0e0c0478f7900aa03d42c385a10dfe19dc11480ed051a0a6c18d85550876248451388a48aab243c513889a863724d42dd8fa312710576087815d01f23c6c0d281a70467025c0558f3b03971d34146415d821e03e4228815f026a03d42c385a10dea1aac1a18a7b15be26fc556410f80aa03d40ae810f16b217cc0d285870b421bd42bd891510a61554552410f80aa03d4087815d0be606942c385bb133a3a1465f8503122a08cc0e587f50e5e24ba119c5870b421bf436087e90676245a0e5c5870b763a14281849b069e168437986a50df61b4432586f50d3a40541738b750ff21cbc43e892b091e06c412e8dc70972072c119831b20351cbe2c3872f0b4117ce2c385f306862dfa3b2c29510a517ce2c3834315e2161c2d086fd0d820cec437415d821e1b34004410f80aa03d4087815d034a21542c385a10dea1a742dd85f315c63a122f9c29505261f9c7b687e917be20aa0aec15d001109465268e4a82bb0694087c0f500aa16ec2c3815d11fe002442a8769021e3a120aec15d01ea015412888550b7617cc3b28e4a8be70a54437425181ea057442a858700aa16ec27f8e85052a3da20aec0f901ea161c2d086f50d560d0c1288135051e1b9414881eb02b90946128830086073004486802c86032a7c53589bf15a909465218acc81eb015412885f301ea04042f9844d084a0f2c180858705ce2d8c2dd8deb126a01043f78f4f1d09010622681010eee010207ac101089a10941e58303182e0e7c0cf8bff01e917ce2c38101089a10941e582e716c6305c1d0839f0b7617cc3b6c101182e15d4226842507961cb44bc8a950ed323fc3f78e848e5b109478440c7818e1f22128c10104a21cb4609873e8e5b))))) (q (q (q (ReplayFast.packedGroup 6 0x39404681e710ea2adc5818449052a37ac2c385a10dea1b1c37b8b110a0a312c1788c5c83cf146c0f38be700ef01ec03b8fc883cf04042128c17033e28ea072c08d00aa03d4072887515ea161c0c285a10dfa1b040f18ab681cb068c5ff8055011a031c07a84530202317c71786ef033e374c1e283ff0246039409a8ad703ce1cbc57a41e790ce216412a885e818f069406380551505031e70680551506031c02a80f50b0e168437a81e704720a5441b8e4b0ad21b1c5818ddd156d08e6363884110da213c2858f2283cf161c2d086f70af606940f38295047208a43c487a70f7a30ba11cc1a5047238345414239852a161c2d086f5047229b453a8445186108e614a85870b421bd437b857b089630bc6188adc83cf161c2d086f50d8e21040d2886d0a16128c1778830818f069402a89c513f2142c0f380c71426275417985871f51031e0f38055138a27e43b7858713c2031c114c44d02020f2460b839f03460c2a0f3c055138a27e4285858713ea2b244ea81e713c2107408083c705ce3ea20f3c0550b0e27d428584090b3e1bd436384a305de26ca07ac0f91ef203d20f1c40f17b503d602a8a830b0e168437a80f500aa1a740f1850703ce2cc458841e78a1613ec1748be714a228445278adc83c706942c385a101ea01543968ab70dea1b1c7918b0281eb069402a8a8301ea38dc02a85870b421bd436381e715de2a8428582f303c5079e02a81e70a162c0a0f3c0f500aa161c0f38e370b0e168437a86c7155238dc3c981a3033e3dd4078892d155d03d60d280551506161c2d086f50d3a03d402a8229158a0ec457742298b0e079e5648b0281eb069402a80f515422a3c5f98a9883c7128c57740f59faa115407d8055150638341e482e70b0e168437a86c709462c0a063c9d5080a1a4a046ca0300ab161c2dd8055011a03d42d086f50df617c4063822903c63cc411c81e704a213f46ec8dd10ff1094602a80f5018e08a40f1808d1e6208e40f385870b421bd42dd887714fe37620f3c5870b421bfc33b86f50cae16ec3f382bb03ce392a11cc055011a078c063859d029b0684047c45701f2023c0af8bd10299078e07a8229018e24d412885870b4208e40f142518452031c2c380f50b421bd432b808d01f2115c49a805f02ca01fc6f889388453069411442398dea1da411c42298452031c2c380f50b421bd40f187690aaa08e62dd8dd910dd078e04680550b0e168437a86c718be078a114c6cd0119031e063808d0b0e03d402a85bb045208e41c1825116b2267474285031262161c2dd8e850a06168437e86c1081e0cec3fc425184520e0c79885870b761f9c55282511d0a140c48a4251888a214a11cc1a5018d08ce3098b8e8453144c0d2891e818f03d40468055045208e41c180c709fe1e8a063cc5f0b7608cc06387ef16fe392a063c58718fa1f8c06383428467161c2d086f50d8e16ec3f382331c9508e61c18008846731cc5bf4229811a0e0c02a808d01ea03dc2c385a10dfa1b0411482330b8613fc4378ce515e108ce11485870b421bd42dd8dd904662bdc43542338cd23d72114cc5f045213fc556422998be16ec11482951d1e392a114cc5f10a503de04884570a26174407c8db081eb08a404680f501ee015462f823317fe161c2d086f50df61b44230859509221c642bc83a3134508ce11480f700aa02342c38c5f1bd62ddc2dd899d1d0a140c475422981ea03dc04680550342069c22b80f917a216740048deb1c320536078813d05fa28342734149889222c207bc1a501eb015404680f5070627ec2c38c5f0ed2276207ac055011a27ec2c3859d18be34a41a140b187321d7a022c0f91e360114119408d81ea0154509808d0162267413185bb15c6392a058c0f918fe3c6a046c1a50b0e02c42d086f50d8e015407a85bb142603dc174808d029a392c14a81491eba0bac422414d94263d52046c0f701ea015450985870162168437a86ab0d8e3f0407c88a31e3604d404681e30452161c2d086f50d8e04f40cf8c7301e228340a6422985d626fc56f41e398e62ab207bc0b101ea16ec00881e304c208a472580f70be508a613085870b421bd43638295045227cc319882484531aac34e86c705d620b442e84110029078e02a80f50022284c05885bb16ca05241318e4a82930a54334884c816306940f181490b0e1cac3638523016231f417589a681631b1c291857b103226c405889ea83c7069407a80110292161c3a186f50d8e31742918c7d13f5052607a8a1300a903d602a85bb01ea05240f1822904723cfc42a8e4a847308e420988fd1c9610dc20d4239883610dc4768e4a845308a414a82930fda104c3f142299022104c40641e38012052607a80550b76078c0a4822910aa392c27f8501047206945354239881e06945b2422987fe04040d2841b078e10dc3a382e7174229ea0a4c1e301ea01542c38149052a168437a86c7045208e4425883d05d606944324239852a103c33481a5109908a61ff8101034a0f1c1738b631eb905262c3814907fe04041e382e7034a2d8c4fd41e380aa03d471b81e3034a161c2d086f50d8e08a411c80c701ee29aa11ccc73153d08a6207822883c706942e285870b421bd436c86ab0d8e03d402a859d03c608e41288c7314d5094671b82eb0f62068c56a8301033e0cfc09a80f1052200a450681cd0a6e) (q (ReplayFast.packedGroup 6 0x138c2558a471af63aac195808d97720cc46c24041948e010414282590852175c14280e7058a0884588804583ba1aa40228ac515422bbc282805585e2157c38640458d5201142828aa9159616b456e869d08b63d22022c5450dce1a7402285ad156d01165478ff51595010671d85d719860a141628211034a186201fc853087e2a7200ac01500aa269200ac055011a00fc00a8976807f015401f808d008216ec00a81a502ba234c0584015807e005404780410b3a06940a680448163258c4c0841112c900fe00a80411662023402a857b01620e0c0ae88c70dea16ec2bd85a10f1a00fc46a897310162dd419f82e7143102c60d28040811f023c046805512ee023c02085bb00aa06940ae80b111a61b0a058c055002a0104046808f034a0e0c0ae85bb101e02c4399894f100625a44ae84110e5102c62dd894d12ea259c400895b08161582047c041002a114407c810f02ca06940d381a108f6025c05581d70395023602080150b76015404680f103c20694509880f0d8625ac3ff843d1009023671b835a8083005402a808d00821d2c02a8015011a01044bb82510d9a023a020c437084a284c08083cb05ce01046af8ad9108e260c21f88028083284c020408f85ea3d1a046c08f00aa02344cf80550af626044658964811b015400a808f011a039402a8015011e023406380f4811b02340588980811b267c04680f592ae0a54405408d88a203e4046815f0ace260409a897305d61b147148ddf007d03964a982950526202436688ce818f1b3402f408d891a02346f640b19c42267c1798972811f0054212844d02020f2c1738a130b76015404781e711a201040ae849c811f1094226810107960b9c50985bb011a1274396815d17fe08a200ac0b1011e005402a81e107722ce2058c01500aa031c02a8015011e02c40048f5b0f662992058c0b1018f266462f8dca816310dc2d280b10dea04040b186c71eb61c7c2f282e7079102c62e18b4d1731023e00a80550b3a023c0f0891900aa005404781a501ca07842dd85a512c61bf428188d30d82232446288cd1662094c3ef408f83c602c402a85bb018e03d427f808e818f02c402a85bb018d078e058801500aa16ec62f8dcb018f258c27f899e8163005402a859d01ca031c48c85a50dea1b1c0588c73132502c62d286f50d8e078c0588957052a2d2c40440b18ebe02c42b3870f131d078e639897a81cb00240ae40c7802a317c2e28163018d005602a80e504aa005402a8998802b015400a81e30b76258c0d2880e84ab078c00a80550b76095408081a5101e258c1ff86c3078e0b9c12e8959082625b212ec5bb0af6097440388cd131a0cfc50c425d8b7615ec28087070d32104c559895e84ab16ec71b8dcb12c613f42808b3112e1078e00a8055077203c60d2815c802b015400a80e5978a2e8a00ac5bb00aa023400a89631332015400a85bb011a258c1ff81010d860f1c1738e20802b005402a80f101ca05764ee87fa81e303c414a88070ffe2024005880081e325444a5895300162532072c01500aa023408080c7083a0f1c1738957052a20245b185811529031e02a80c7052a200c4038be91011031e5e5856e802b002402a808d018e2ffc0d1819f01ca03c40148a0d002a03d459b897c802b01542d286f50d8e1a743558c7313360052072c14101c903d65a3897a802b050402a8343002a25ba072c8490b4a1bd4363869d0d5600545a5896e802b31cc4bd8015131d031e07c8fd508aa0f241738e3700aa0d5c5b1899e811f26644b1408d89fe14044b74055811a039404781e100aa242a047c08d01ea039402a85870af6168437b898701f205742e185c7096a294a046c0c700aa023412a808f103a250453f85870b421bec2f886f70af617a46e88b8a811f095407281e301ea113c2ce81a1011e11ec087425583c60e0c07a41e3818e2b8c063805503c620742c385a10dee15ec5cf85e883c703d4063804482bb3f4c1ad40f581ca015407a815d0eaa07840eecf1108821124433415d818e015407a881d01ca05740468af503c2161c2d086ff0cee1bd431a82551c3204d40f1825d10ea061474481dd056d09762c385a10dfe19dc72585bd10ea061474588a683c7161c2d086fd0d821fcc0c281e284ab213c4888f4d1139078660981e0847310ac68d41e182021cfa0aec15d03c208e2129c18517b5078606388fd0b0e01542d086ff0cee1bf436086f50c6a03d470c88ed026a104c129850f03c22102129c7f3030a240a11cc58700aa05742d086ff0cee1bd432b80c701ea20744a0823910ce22b45368a27045a020418b42398b0e168437f86770dea18d470c8875026a07860c28e891d1622420aec0f500aa031c4728bef103a161c4f68e8481cb031c02a823904a62074072886d02ba10fc56e415d82ba3c9472540e5818e01541298239011a20742c385a10dfe19dc37a86570d8e0574072843704aa09741308a27045a0782130c7dd0892227212ec101084a2a8c1e542558fe610fc491415d82ba23fa129c2390b0e02342d086ff0cee031c02a80f91e36094c49988b31c7e10e2129c239018e094602f80448473161c04685a10dfe19dc063805501ea08e4436893315de061474588b281cb161c0724239903a161c2d086f504722b5c61842398a1a250207ac0c7001103962b18e84818f069406380f500aa) (ReplayFast.packedGroup 6 0x3fe218dc41d078d0c5e071873707ed0c0614a82d885eb37643694217940e2814503821685d703cc07e802c85d32e0c0eb80e285cb2724500833f13dd0b4619f8358842f08bc47440558a2a02ac11e821700aa3cf2162c2c510c210f442142c5889610fc53342c386323942143c287120e141c4a142c188ae0d3215fc67509fe1b7215dcb2b06e9095612a82c2856f0cfc29442878a1e1424542425d8aca090201fc03f08920a1a126c24d11d2093412e41d7816a075c67a42b5948a285419f8a30854b2fac73d86e4852f3cec62a42878876218a072c0e51286141449b428593ca1c52122cb7b048a33b20f8c49703e21332130c5750ae60b920a6c14d15e5097614a87f684ab095455582ed05e229e212ac2ef05e22952126c29705262082122c33119dd09062be87a0847f02d4054824c847705d4668414d95c2116c56740e58a121434582404595f22bac22d8ad280833aac0118045050a3bdc0728bff047e01142ee828500820b0421088150261039602282851dee03940f48045050a010421081310e6e0a42072c045050a3bdc12a8eff008b0104354828501ca179c02280e5033e010463287990d6a2fe46e740e58082011435a80450082319412280e51de605341b38b74829b3abc4a240e5808a3194142804101ca1e6412e40e598ca010475781a909d22cd44b08b86808b0a1407285db058a05340728241048a01142ac832905fa3cb20a6c0e504822ffc1428e251d523b5c072828504822ffc02280411c4a3aa42ca8049029a06a4130813081cb0114122828504763d946fd80e50726172c2e680cb06e908ee3cc828504b2010402283250092097475a83fb0b2a06a470480e31c35088625584e4808b0a140228bff054a3bf20a6cdf501e60532022c28504b22ffc11084e7048a0114079853c808b38c45ff82210386139c1428dbf12fe08ec14382b5083e1bd4363804518e622da15ac41119650a1e45f889f115e22d47238724844301042ca8285056a176c12c804904420a1c013819904ca134c2a482c4856b01042ca828504b2012414381a10332065476842878ee203cc38541ad8a6206b2122c245071509962ca80e909ad09161328245071909962ed82850589098e14b8081145903d607a88bc84c30664696415d82ba304212ec1a10922092e38c8a0d005908ee62e888a8083008c020422988aa115c18340419c6201020f8c57505c9079e23681e6811b0b4404641e783c636420eec1eb0521010674080410bb631c4142823f048a0b040ee817900f202da0eec0410bb60a1416085e71c2d072e195824b1c0d05360248e090af2335424981a881e302ec0608bfa816312ac05840658186071c11d866300c9023e6a68d4b06622e9202ac36d03ed01067558040808b22b445d889d1fea22ca020c08f00820a14130404181e2010402a8045050a364a020c055011e0a1402084e909ce08a41428c6117b2378470c404181e20ab42ce8040811f023c142805503ce03c40d284e90266039c0a685dd1bca0c1c0e5891b1625072e0e58a46829b14c427481dd008a3714723856d0b3e1bd434e8a4703960b9c1db8ab6811f01540f381a5033e07c40478dbf029907c6258828500aa03c42748133055a165c1708d591c6607c448d804083e32f746848dbb1b821bb46d641e7850a381414381a509c502c6356830c80ab0a1402a859d08563bdc77f8211112e0a140f88055850a0ffc078805503ce21cc5688ab5161e24fc1cb82970162096202ac0f1034a079c4398a4515a22ad45808675089201520f3c2850bae10a471d81e7058908867298e55057d072e1958c1081e33aac078414d850a3bdc43f842b130903c607881cb04c60884142825d1dee3aec0a6425d850a0972110c2630396069414280f10b3a08a413282211ded08a64c28229057909960e581a101e216742738285034e12ac0d282e104420b146db838a84c7072c0d2828501e2167421582619dee3bfc12ac211112d06b60d68d96839703c41428255026204cc02482611dee3bfc047821104de3b6c44b85dd18d237946ac8a931822072a130c28504aa03c4634825d8b3a351212ac0f1050a16742158ef71dfe084444b828503e316742158ef703e21afa128c1e914c1092e2618f06845304c47548714844313a40d2861904223bfc6df41e79d6a382c0b941e394663ac451c41cb944a28fc50b88a1146506b60d68a4882cb03040c5415d8c861e3a0a6c0d1071d043e6ba824a81eb224c19f88a8811b02346bd40f181e203d452580f5021e059455d410f850a3bdc07a810f029a088475d87cd157621e4569825901ce06940ae414d957605340b2c40315a505761cb83b30d42196c27e8a89128e0a5c778414d957621e4224814d16be2c220a6c39715a5043e58a80f5850a3bdc61b842900d6023a078c28501e2292c57c8b1509fa10ac3428b2d10a216ec43c80f5034a251c4618297175103d655d8ad316120e5c40b40f18bae0a14072cdbf0589031e2be88ca8163039c7188ab508922f1c34f40419406010458983ff1c620a142eb86a91c863f1c0478045808a28ac51084011469023e14289851dfd011602286f908062b12022c68d154101065898e310bae0a140208e0504b2330c16282111622291c02281a5112d01162eb82850082381412c82c50442039c214804480831aa41428041050e))) (q (ReplayFast.packedGroup 6 0x17dc30180b31a42033c5c78cdb019630140688d0d01520894070847518d6193c6638141027d08963e980a10a8e34541378a4881c3346c0598d21019e038468d8cdb026222241f684771a390386195810f145e13242db88890812222a02cc0b31a42033c5c78cdb019630140688d0d0302099462480e1044a346402c8314844b034468680cb180a336c0678b8f016634840c08265189203847628f6507b6131202cccdb016634840c080b901a234340658c05019e2e3c13285fb0c8217dc30185f500a235cc0ff81fb1a26342c02c8187028a0a2c663405981a234340ff8c4907fe033c5c78cdb0196301458f8b210562089c112822b06ae016478f8a4906a60d5416c8d150f760e241df8a1a84cb17dc301814b0c1616fc0ec82198432342a0c0c16d02d605a468e8d13192e0f7c0c040e19a2e17ec32085f50c3e033c5c7805119b6032c60280d11a1a02e4070844108fe09941e683df192e07bc2fe8cc684cb11fc0c0846f1a26331c1578efa81c317d433e806f11c2344c07083cd030234740ccc49d023e325a070c31d1dca313c1638d151a320d741a440b3819e2e3c0658c05005e02e407082651fd6019c1328d1706fe02cc68e80d11a1a08040678b8f00a2032c602806f19b602e42fa81990c1a059c663426584ca346c05983159a3a11fc1ee889884df08bc78f40b381a2343410080cf171e01440658c05005e01bc66d80b9070205b4307860d0c0618ec31880b31892052c305822d030d02ce66d816d0196301403780cf171e0e040688d0d0402099468d80e100a2194c2fc8d1f04de3fac0528049023e325c0e583cd07b60f840598e0901a63c1c016426f95f62e3a132c0e11a2a03446868201019e2e3c02880cb180a00bc0378cdb01720cd46b685f504ca34741c0816d0c19099605c80d1019e032c6028cdb01c234545c7802f066a35b42fb86031a1a02ac0cc8cc7028a16fc0418d0b03b23cea0ccc5f70c0617d40688d0d0402033c5c78051019630140378cdb01720664470860d1a2605a464b8c45028216fc1458d0a833302a405580a506fe0dec68b8d191c2a022c6ff40e181a2343410080cf171e01440658c05005e01bc66d80b9062e345c1bf82651a360ccc6b685f50cfa23843068d1302da059c0b48d1d198e325c067813301c202940cc83cd07de0f9c18e82c719a9066607080cf0152029418a826f1a760b5c0cc8e090efe2b1a132c3171a2e0dfc0688d0d0402033c5c7805101963014017806f19b602e413283270c1e180c318830b809a00bc3e984ab06163cb40ec80870c160d3c62483bf1b350c9e66d816d1a3a11fc44c426599b609940b681691a3a0f7c64b4265862e345c1bf80d11a1a080428f80cf171e01440658c05005e01bc05c860f0c0618c40678b8f0196301466d80d11a1a02943e984ab009a0c2c014826508461392185c30b07f20d3c2a18c48862f03446868201019630140378cdb014a0b4c7948327079a0c5c26a83e307b6347464b83810166034c7048404862f3ca4169832701a2343410080cb180a01bc66d83171d9e325c1f2837b0b0737dc68c43e5879a0b4c05280b301a60f942024317819e2e3c66d8d1b01a2343410080510196301403780b90152347423b838102da37240a08145062e331a2bdc5d31fc90e1e5ff8387169e2ca22b8c59304fa138c2d9456f82d618322a0c44d19010f262848cd90a8237a215ec455020a0f22150c1a509c907de0e981f684f30a847bd827904a20af22b1c0c11b91105e1e7832f18a21a0c35384168ac30b2c1a88e2b17e20212135cb6104d62e3a2aac145183d075e014802b123e075a25bc423096d15262ea8dda8a6f0a2477343c585122fb41e28bf907f514be144855288730a2471743d98b1e10e210ec49109b6163c5d383d9043a381c3914207945e081c5208a3f148e292c24585e08a53163c027c4dd009d130e21e84c283fb16842c18a4080d335bc6898d711762352401981fd0662071c03441f381aa07ca292cd6717aa071c69842e3869237dc171452380ae01d41bb86108a1f15441d5450b976e2eec2168b6c89a7002459884511b5203b2261c4fd1bbe1abc34b8ab281f703ec78d43eb81f632021f2c3eb07ca38220facc7f03ea120225bc5910b6d043e25f832a816b02a405a8559021e3a5205fc0bf1d4912d62e984e289470fb47bf449d8c3e19f41ea837d19ee0a7a23dc5d51bc90846146821118a9075e0eb813f1705118628b8de288a7306c59d83311831112602880571769110e1c0837f1b0d000e5dd8cf11a3a36546c380c10005110668b837d1a39045e12c80490342045c35e443989b616ca21bc9b7142a20cc479822d17c910be1e58258883f3edc54b828c822f15dc2498599022e00b220dc59918191016026802c865b326c19684ae8797164c2e98aff0b6a047c79943c58d9225121dccb2b06910a8e1518ebc876f3b14794837485471ae415143b595120bcc55d41d583aa0a321d8ce09005908ee1d8823b19150ec60b78171195109062868240875b27fc14a88708757010400a43a185e60ed21cfc0811fd90d6e080831a85f70e7c17d414f852a053a1acc0a91e89054621f81508273059c09c425d873621a20cec56304b9045e08b819c86af32dc750434d84f600521a1c27b0ed5097612e8e84867705d43144217842e1b2a192c277023e) (q (ReplayFast.packedGroup 6 0x2142108ec481b3016406f8daf0d7d027e02c80df00862e4c0a38df2810b345c06f812508fe34740428d15077e047c2148c9707aa09bc16c408581be336c23f8d1d024a2e3c0608d17066200cc03381990be9010e04f8d15010a301466d8155198e059c06f8451028211d402c8043171e00cc06081890c7e17e40338d1f066a3b3468d838f06de1afa021c085180a055466380430282037c02c81251a36046c64b80d9012e00441c740d981b211d41b1836f1a32120468e842d07a20de4231409f810a301466d8155198e059c021814101be01641b58181013e055e7278b8e813f11d406081890c82027a070c55b0d7d027e381836b1a7207ac0fa8d0d1a161104643408582ae331c66d80e1171e027c68a804b01be021468d83bf0d7e0da42568306810b01e405d814108ea016404281811a2e0ccc57d85f70bf6180c3208189188e05ac68e8d131cfe3a8c68585bf1a1906063828b31071d021601780bb069e0da404284810c0e34743208c4682af01fc06f84510ef1003e0b48e3907a6003c31d40e1813e08ac68a40cf9a420804686409f813e02f466d409f81be027c64b8037028211d402c8cdb02d238e432a863d0c06021468f834f071e186c0678d0c813f055c0708c97013e0604132ccc701be11d419a8afb0bf619040edcc6b19b5027e0708c970282027c68b832f03b60d3c1a8834b1a31076e01b815b0301027e66d807901c2325c01b814101be11d402c809f069e02143038641031205b40b58d1d1a262d3c251409f99b601e401b814101be11d402c82c9010a180430386790c82062404f816d02d634746898e151cfe3b0c68c8fe9068d03860ed83cd07a6345c06f8037028211d4070808504ca181a070c35101c1076e06f83ff1cda00dc0a082b10d06181c0ed80851a2e0d3c164c3511c2a3462158c14101be11d4132c6411c72336a0edc2c9065e00dc23a8321063a12c404f837f1a42336c32a81d91c8234340ed8ead1a15056e57d80bb1de9055e08f8d1a821f07e405b400f8cfa187c18e800f02150436030813081930dcc06440df99b60994092810d01be055c0ad810f1fd60ac468f84dd08460caa0adc0df1a2a01641a78df3062a3012087c265023e325c0868423145e037c68a83cd02b60b24087415b820209941e68125171e037c68a80330182019c2fb867b0bea055c1ff867101ce0bdc1cb83b30d361a940ad8d171d8a346418b8cc703c6345c1e683ff1a3a0f5c7be854f0b02131425d84d0862f19e430f8e711c5616341eb415b84ca04945c780df1a2a00cc06080670bea043424e8ce71a39055e086826500b204945c780c102ae0c5c0ad83931a6e0c4218bc15701be34541328125171e00cc0a0810d00b230147e18315010a18142fc8afb1a3e3fac15884dd071a3d9422b837482af055c68f8ecd05610c5602c834f06a22f5c55f8be31a31043613283ff01be3454080842b079a049408f8cdb171e325c0608033062a019c2fa861f021a07bc12d80e701f201041d589b7146e1a2c419431584ca0404092842b01be3fac0598d1e861713a468f4265820209943c28d1a84cb099418a830a84cb347413283159f7e174c158c059072509962ce8d1b01be345466d847704ca105c713832b1a2d099606f8d151d8e2e3c19a81e284330d141a7838c81bf016402582191a2e09941588d1b062a34741e780de862b0ac4132830b88e605fc6fc42b1820208e41b3805904ca10ac5d6839284cb0404132812505620b666cd8d1e856309941e682191a2e0404211826f86d630141ae8d191a3e0ddc166826f064612c4110426f971e0d3c025867f0c06155c0ec80b084cb0f3410c8d171a3608ac5c7823906d60d7460280d11a3108e602c838c8457012c112c0591c01037e517833301bd086602581010e0206e46fd84910e32162c2c78685047106e65ff804b0e020b4c4d1418182362e3a087cd17059603867628d1881bf38045c740d1866632c457d40cf83b2076c2698d0a817f314c66340b99c16331a059c3e107b63c3a050c14b1cd630ca043c16900b7048464b40598172034406580cf1a1a301466d8b8f00de00bc02880b31a4201640338ea101be02843e98b2f0a8e021c68b8feb0616016c3018d0b1bee07ec68c83770c1d021e0598d2101a234340678b8f0196301402c8ea10fa6151c05580be80b302cc69080cf171e336c0658c0501a2343405c80ab0bee17e4301805901be028468d8265189203840438d1f0a8e02fe25f8532810f2e3c028802f1fd611041df804b017e347c6858d9b09560d3c07681d9010d03865c780a11a3600bc23f80e11fd6012c68f854707160d3c04381d903b612ac0768d0a81c3028468d83dd021e347a050c3350666345468f80a11a2d037e0b681690302347464b8d1b066a0ccc06f8d1480b3032c66d805902da05ac0b381691a3a344c6638c970372311206fcecf1a2d01662fd86410bee180c2fa862b019e2e3c66d80cb180a034468680b900b231240a581870b7e0abc6858d1305163afc663405981a234340658c05019e2e3c0598d2100b2037c1a7834a81bf343c0ec81db0431016668c80591a2e02cc69080e10052037c781405980b2346c2fa867d016634840678b8f00a2032c602806f19b6034468680a906ee313c18f88e1079a0f3c2588d131a3a1c441c4847281c3346402c85fb0c82) (ReplayFast.packedGroup 6 0x4de0968d1b008600d468c80071892035c2168c53189a2e3c31786230242325c14f81339866345c1e68f28825b02d4021816d000e312423b8157006235b473e864e816b001c6248141029602d205ccc0501430d4419c4087995e183a035c06b1a19010e021807d800e3aac09940438086347401a8d191cee345c1bb805700ea001c624805908fe0e341c9834f00fa3fac0438d1f0ab2151c6868d21018a080430786030a8602163098c0480fb347423f8059071a0e4c1b38ecd1a3d010e0218d1c809702f406082331809010e7328e771a2e00d468c800718920f341ef8c4f0172325a01ec4dd0af500d601a803d010a327468e403d80fa301466d80071892052c0258d15007200d401e834f00862e3c7f5815a810b336c0b6807d180a001c62480bd006a016476283cd07c6033464b86210142180c23a808507190436029810b80a2325c06fc121171d01f61b1807c81733844619407d99b600d402c803d0f223b12025c0b9006b00d472f8c04806b346c0038c4900fe00d466d80bd0296037c68e804b198e37dc68a83af00fa325c5e084750bf901f66228f1b0bf9012e66d807d0c3a012a06fc007189200d468d80bd02da052c23b8edf03120d3c6fb863f1a2a1a046288e151a2d02fe0038c4902ee02fc66d40dd800e04ca06cccb100cd03360038c49079a0f8c65a8c968173358c1ae803d19b5029e0038c49029600d402c8c9701aa05a402d83cd0172187407580cd069e150c0098601080219e40538e8701a330f468b40cd992e016c0b48007189202ec68a8351002611d411c40bb879a325c0038f29025a345c6208c3a8173001c624814b017a0164302863f0a863a6c71c405b800e312406a814b006a37546194043869e001c624833d06ba0d8c0428d15180a1814303860300de02f4311864100b6331c02181211d8a325c1e68c3280b7001c62483ff01ae31ac09c893d03de016a021c0071892010c0bd81af079a0f7c04fcc33192d010e68b8057000e312402c8d1d088205b4007860f16ce07e464b817717c500f668b8059007a027c5c78c41071e0e3468e8043180a00ec04b8011026d027e0038c4900b2030404f85fb0c8202e40a0814b180a152c04a40b980b20e3423a847f031205b468e409f8182001c624803100c2019c7f582d50cca347a01ec007189200f45c780310182027c31f85f900ce37dc7f5409f807a2e3c06080071892331c0b3814300b23bb201eccc7000e01641c68483007a301401d815f0129012e0038c490286035c68d8713009502160038c49069e0d8c2a18c0480fb001c624862f1d7d012e6fb8d14808711d466d806f06fa015c0038c4900b205b405e814b1b9206240fc863f17c6188c0bb8c9707aa2d9a01ec007189211d466d8c6b0c7a18b475f400f879e0f5402d8d1a800f003c01e8c97000e34540428d1b02362e3c19a804b19b5003e0218d1f007a325c0078d171c0e0fa437840438bee19ec2fa800f1a2e00f464b80071a2a021468d804300b20b1c16f82db05ba346408d8b8f0082336c02883350182347c03e8df3071e186c60285471a1a0d441098d210402269c0c18f2a80fb001c68a803d192e037c042811b171e00cc68d8335069e0e0c17c849b019900f6083807d171e00f4112407d810a0432025c0331ad9003e02180df00b2003c0258c0517260e0c0d2847b0615012e0428d1b000e345419783130086037c23a804b192e0f4c51783f508d6382c66d807d198d003e02c80431be6301418980851a36037c23a804b192e0f4c007844119b601f464f8cc680fb370c635404b810a346c0038d15065e010c08d8b8f15f617d433e8c511a3a3114132400f80b2010c6f98c05010a346c0038d15065e0f4c77286870bfe2bec7558b8e800f003c68b804b000e160a025c07d001f037c025844f07820b4c6104007808601640258371180a037c0428d1b08ea0ddc166809f171e046c64b83d319b60c740b480bd001e1a0c00381451c1e19046638d250e76382c14e81791a25027e021805900960dc460280851a36037c06883cf08fa3472025c0851a36010c06f847500b2027c68b8057195a3014037804b1a320ddc06c80b9171e2bec05d80d10bea17ec1e683cf07a6190468e8c9702fe336c1428c6b198e01e405b8b4f03f215bc68940b981b2027c68b804b1a320ddc0218cad180a021468d80df08ea046c64b8cdb07a602f40078a2f028a0fd423580b881b3027c03ecd17010a346c19981568097027c68b80851a36393c5c78333010a393c5c782d506ba01f40218cad180a027c68b804b1a362bec2fa85fb0c3e190435380d907520c3c4d180db01ba325c66383d303dd03660428d1b0086037c23a8c67082a325c1e780db1a3a17bc0ed8cc6813f027c04280df1e52154c0dc83bb01b20e0c646830a81b3012c06f80590e0a3ba41c7409f8086027c05accad1809027e16980db192e0374663816f01a6037c23a84cb0216188c31f81da810b037c042809f016a345402583bf05a606e43808c21089e145c1db832909221c6205ac0d901be04945c7809f180a00bc05d8475090611fc66d8d1d02da051c68c8155198e02d40b282ad0086382c0bc8d13055e3434777823e816b02ec0178155198e01e41a8816d00a2016431f863d0c7617e43018faf1d423a4c0fc82231a3e02dc05a8d0c82ab05142b0414781be)))) (q (q (ReplayFast.packedGroup 6 0x2e04062807900d62e040308bd302da01dc2558bc90706176423a84870712114441d8b3f006e004c0aa8b5116de1cdc12b8130810b306c6c1844919de361c6a08d4d1aee0de40b68f96810714445f3407d90e6218419f884280ef01dc03cc5110d7d01de0d385110bb20184243844d070601dc25781a503ae0c2203bc06b0bb201842438451070614441c480950ae6124c24a85b109220ca4253815d00ee1ce4517848905c6070403c8b0d111628c45228a15067e12cc28f8e9104ba2e141e7852480f301041a640779ea604c401687370e42334c2aa8cf280d70e2473a40639a0e0abc6d1406188fa3ba202dca0915f2061443c40598362001a02bc59317c1014e2e98fbe8097367c1084001885e164c0d2804b0b6a16dc2e584e300ee0f14000404b8b26096408f8f3308462ffc000c1a304b203cc236851d01d210bc2c981a51c6635640258001144a3aac046400184b238f40cf81a301e6164c0818de105c20694719842f03b2096c33885ab024a047c2248275166a086c11d829b0356130402982451b023a541c58443011e0d3c70180c504020db45ad84531b1e178c311800100c604241354053943a33147808a4913523094413404b8b26237c266404398722efa01dc1c3000d00e622c87ab009a3a6201ac295174100c61448006803f148411a853e802f0bac12c400f8756292a003ccdb00fa016c0188d15008605b401a8d19000e312400f800f180a02f41a8854300261814300845b0c4635cc619810a801f01f402d8031008605b401a8d19000e312400b8d170096148c01c8623001d005e00b83a900fa016c01a8d1900860de40b6807500b200ec1f180cd192e383c0298083014500e602d8007189200c468a8039008605b401a8d190096148c34085f900d5007e00b83a900fa016c01a8d19006234541658007189200e4021837902da015c60280611a2e012c291801f0d0217e4348834505da01ae0338c4f00d62e3a030c0351a320de40038c4900b200ec1e683e3019a325c310833b0d2211d410c405785960d442a18bf1068900ee703801b00ae01841b6803a80c3015c1c6838f0d46025202bc36f1b5e3d7a01dc6bf0ba20e4c2e9842a803f016c01a8d1900860de40b6807500ae012c3074017800e31240188d150072010c01a8d19002e331c06b8143085a0184075401780fa00c468a804302da00d468c80071892005c23a8013180a007c06080c5171e343401d80e0803f005c03e801f192e048403c401386a2004a03cc47500b600d468c804306f205b403a8b8f00a2158c0a08736803f01f400b8483090a11d402d8007189200c468a8039006a3464021837902da01d402c80d51782028472b8141180a0f341ea8d171c0e006c313401780b2005c1c9400f9fd60484007809e802f00c468a80351a32001c624801702ee2f5c64b80d501423014041800718920354029834f00b600d468c80311a2a0b2c021837902da01d472b860f079a0f543488d17068a381c22d86ef1549005e03e805b000e31240188d15007200d468c804306f205b403a8079002e007c6028083010a2e3c02886110bf2188c0338feb1a3e033419584dd0855021600f808481070304119401f80fa016c0188d15006a3464021837902da01d40038c49017a0d440868086802f345401a8d19000e312402c80e3027e007c00b80d3012a02e203cc0790282016c0038c490062345401c80351a32010c1bc816d00ea2e3c02880c101de184203cc13500fa00d468c8613180a048405340618326313202dc05900b60f340308b8f01a201ae007804280c3018402d83cd006201ac7f581cb1a3d01ae018806100b60f340fc80071a2a010c02c80791a2e381c01280b700d604a203cc007189200e404d80670bea07e401a8d1906f23c6424e84b1192e020c6868f151a42149c68f8079149101ae01a8d1902ee316405f405b8136001c62480311a2a00e401a8d1900b6325c0358b8f01ba02d468b8feb01b102d60fc805907c6381c19580251df2347c68984bf04163482035c05b192e01ac041c05903fe07ec1008d131a16348403d8ee080b7001c6248c3301062e3c02d80848107383c2fd86230c7e026c0fc80071892010c0b680591d4e347c03c839308ea062c15682271d2a343203cc5590a8e033a018c0070062393c0944031816a00d468c804306f205b403a8e4f171e01440608031198e01e40bb8d1f01be346c04180bb1a2e0b3439b80c90ac6148c23a845b0d020c8c25882210b5639141c58ecd09be08a206fc051006a3464021837902da01d402c8477021e158a05dc0bb1c9e2e3c68f8031198e030402880b5006a3464021837902da01d40418d17025a0c6406f85630c1e185423a86910dc23a1c1a7838b0a76151c2968d20825b393c0188cc701be00d468c8e4f171e0304028804306f205b403a86170cda11a206fc177019301e402c810e81070f8c7944031971e03040038c490062014405a80351a32010c1bc816d00ea01642168c03189a18943158607014618ec0fc8187055a089c6868247019207640418c04817704b468d8137198e01e405d817701be00d468c8043000e312402c80510062030403385f5021e35ca05dc043000e312464b80bb171e00c406080670bea187c24e8132817704dc0968d1b006a34640538c05195a0dac05d8a2f083a10841838b310715) (q (ReplayFast.packedGroup 6 0x35c020853b0492038403a806f181e02646a7410b82120a5406b87d501c20104038806f00e6164c085853b04620214124865b0ce60acc14d827d19921cdc13a410b82120a543ea80e100de01cc08588c1045a077c32e8637186e1cc2085c7d50b26042414a806f00e609f46558aff0f8e042c286848b03ca127a085c06f00e61cf411681df0cb2196c32486730392318c159410981c21cd2075c7c70916249a06bc7d501c20104038807500de1eb439a8773087e0a5406b87971cba1acc31c815301ce38ea06bc7d502121ee42ea80e10e6a01043b982950f5a10fc038807500de113406b87a5073610d4359863902a6039c075410981c21cd40208109052a1dca084c7d5008201c403a806f0f5a1dcc0c28151073210e43cb40f580821dca077c57d0dc503ae22684250a82305c6568df7090e153c5ad40e19c7a1f5206ecf33023e0962001c0dd161a09f45f683cb000502fe0b3816d19a1000e06e8b0d1c7a037458680e101d615c42e68593033e2ffc5f6804904fa107c13b80db005a3c1c5958d3b04e630dc298811b0d6a047c04680ef03d207ac1458f13072205346c68eb91b222eec6be8003042602fa077cb4517d903ae07080dd161a2fb40248593035203b46eb8e1b0f5238f407140e181ba2c345f6859304fa09e45ff81a50342027c124841f04ee09cc0be80db0236047c69d88fb02320234236814d016a354a06ec55101ba168435a856c81bb038406e86f50cae03ac45c8871127608b413140eb8dfe19dc07580e101ba16745ff8afd117221c449d8a7d1d1606145798f350026139c17e40eb84f203843f88871127614340ce843f15c103862a881a504f22bf41d688711e1a2ac40a48b0a81bf37ac1c340dd84f227fa06ac51905d102b67868419015a31dc0098fd31c6e2bb4705866b051d02b606c851b090238dc63d8e9f083231b41b2873701aa01ec05687b681ab036417d80d481b3040420e83c7073a036406e83c7042a38dc09f8f0d0dc903760898dfc81b33f4c79740d79dd6405c1e140d5993200b2069c74d1e79034627081ac819f0e94263841a819b129c14c40c983aa0022061c48b048102fe6058b43038e305205dc4ab0f0d0276179855f0139014602886a081732a4c0808e311ff2005205bc09506d603ea01bc03702a902860508882816b2234524822f046d02c60208c8e814f32f46c9811d1909028e7ea82bc810f08d4043401f89fa007a000c27d0001028644081850fb1027e6e68116813b111c1d040858526021204dc25b075502660658098812b11541f54047808e3d7a043c5070a8902162848f4280ef013405840218b96008201cc51100ee2dd410e82ff0071020e5e18db280f309f4217407789ba0bf410e406b8a023f2a033c23d03ed01966db846080b3070c02c4063974a16bc5d7406184fa0a0c1e284b5096d014617884a08067004c1c7402f9a0a33f41988b888027004c2888041034a2ffc00a81d71e69004e03b84df07062a2403b84df162600bc041838300ee137c44a8bc700261364035850116622aec575887905da0cfc0208a09052a2d541508333000a251c0408b49168100be03b84df1495004e009807709b201ac288832b065212941d186bf005e095c693812a805f349c098401380ee01841c180130696151c019401380ee151c03b84df09b200bc586808300d601841c1847516921564032801300a2018c6b08d6519d235a403a82b501ea02140338fb71a2206c410484ab1a9a18446ad81230c46049c65081f318b5019e03a8d691aca014444a82051a7e158c277814115022b9455a842d05da0cdc64480671995018e009805100d601dc2ac8065169200bc26c84df00c20e0c29d806319fe340c683807501ea021410081c70c2a337c3708fb719f6338a031c013169200bc03b84d909be01841c180631b6a03d40e38d2f1b0e1ba40e1827f1b420abc17240638026014403580770ab201945a480830706137c017889509b214ec23a808500c636e410080791a56071c44f87411116224c1768337059d01e67db8d43190e19040b282af0dd23672031cb0d08ea03d40e380791a66362c37481c304fe018c172407980ea01445e382011e56185405185630c761b8435b816508ca119c2c4852b09da13ac19f84b905ea2952033c71d0e6e0ffc1fa406580ca2e040628baa805f01dc03080131692151c2ac8033005e019606180c119d100ce0198379070236e2019cdb506f636f2017c5d907062d2404380770ab2004c02884d900c211d401780791a0634bc6b286e91b4205ac15788e10c760592017c5d907062d24043801308ea018403b84ab0a8e156401780330a76019c04e80851a0635940b5816900ca361c6d08cb9055a09a400a408780de01d40388c2719ae3d2c63f81591d91019e5ae8067041235a2042c51102da05c40ba8cc119261a8c39b406780a218345ae85f50c7633a403381651a9a356c15681270246005462d8ca104b617b203cc4750706018403b84ab00262d242a38559005e01ac26c80791f6e070c1028b311e9609ec0424079806601446958cdf1a2234cc03a816d04023cac2b186310c7605040b28f4b045a3c74604402f80a236946d38d5719f236ac03a8379018a05b41008f2b0ac618ec0a081651e960abc6118d991aee00bc1338b5d1a45004e5a480770ab201ac5d5806b179e) (ReplayFast.packedGroup 6 0x922012c003004a28fc00c888d0082096c12c804901da06a4757828d031a001c14d83cb09c602d42588d3d031e080c3228651039e074463986cf0cee288a012c0030f06027c0208cab0492000c05a8003186e11b40f18d528037000c020880d111a28f427d85110a2628fc2be801b033a10da00dc0031051006613d825901e60124786802900060064524801b00ae22340208d93004a067c0158d55046a1d844db80e905322422015c20f049d00a600c801b00ae09ec00180410d6a00940d28206804b092405a8d548033000c01286b50036015c13d8f0d1b26006434240259e1a09ec12c85970036015c7558d93004a06947198d7f06861a1405c8deb04a9009600d827b1b26096407980491e1a165c02b8bff006603a434280131d5e3cb45d3401b80522a6c13d801b0056065401282591e1a01240798bff002e017414c8b7508563abc28a86be8053006c014802b84f60c92014c27b004a06f40ca801b04b20b8402480f317fe0bac081805d05ba14d40f84025803609ec06e401b803609ec12c85970b26166413d8003111a0104092810112fe10ac0128249034a0342012c5970b26166400180188037165c7db826d051900660098206800709ec7fc802900321544001801b1d560234024810101e6047c1228bff006610ac2c98f330206378422f8025028a024c229402980321544001801b1d5602340208ff900920404079811f048a00ac0148bff055200cc21584730b260f2c13b8f33049e0e2c0ca8103011e0d3c1708de1018a02fc1c980cb08a601347578db707b1013602c844903b2022429a86011b02110c3044033928a1ad40ca8017049500ae08f80f30202012405780ab04360e4c08183cb0d6a10aa014c271036a3eca012cccf199a0cc45b640199ff2000c00d8eab011a120c00c8ecd004900662a88c37009203cc001801b1d56023408f80290d7e2ffc01584a9003100ae274802480533aac001801b011a1afc05280a9071200a40818b35032a04fc14880d5010900a675580030036139c012402789ca004c27340259afe298c6c44003804a09ec00181070036013475b8ff901ce040408f8edb0b26165c2728028804b000c13d8eb3000609ec083801b004e009416b859304b2039c08f8221005336245de8333014d009e2cb82d7004b2ffc79a40198a7a00cc1c64003804a165c13d80190006107c1384003804a164c2cb827b0442000c2cc8575003609b462b8eab05520a9c13d8e2f003614cc36a8f0b07fa04c200cc02b0031009613d827717fe0b5c0ca8de68033009c00c8bff04f638bc4d1830c8037026c16f82dd003600a4012802b0532040c195409b84f6026a061c24b092206a204dc1b71c0e0ca40678bff04b23354024857707d21c6c0ca8276802f125c00b40998e9a012a028c251051900fe22f81970495002e519805115be00fc02089f100162a7404c8f0d1321026601f809b15d5014601f8aeb013601445708991115600fc57580990b4a1bfc33b86f30d4a1bec32586f50cae01040d289f1125208b464881c9053606ac4a2827b0aa22b0413888630632041c13182b914d2078454e40519322014426c8ae9115600fc5758099034a1df4494405184f600fc02089f1115602643d78d93034a069c04f81a112522f646e9822d085635540098248807f00fc2c7804f00822ba44f88051115608d42148adb013206cc71e886280a300fc2c7805105121522028c8ab008227c401f8e2715d208d404c82891b7e354201fc0c300a2138c01f80c7132100fe56f8281007d01460618adf15c2174c0638991186e0a0c213867115822a74028870c818f22ac57081b104b600ea061cae11156030c57485d30a22137c6758b33038a2644560832d0585030e4558ae1018e2b6c61b80c2818f14ec455809908ea06944948509045e151437380c70d52108c4f8824905262c9c592869507163cc433840c795c22b041518ae68133026457584110826102c54e8adb14262b0201fc9f1007e10e454e409988722a74206840315b614bc560403f8132002e575803f14d20bcc5738b6300160452061c991036200ee144803a807f00fc2878863018637ac56d40c3881e169437e86c104a500fe1d4809915d6030c287803e81872ba404c8aeb0a0a030c43182950339030e04c850f15d502661d48ae71c7a218c01f8295018e28ca00ec509030a32ec00e408583da03b203ac0b303950076337801c80e715fc76c40718526030a037c43b079101b61798c290dce021a02cc7cb01321f2c02c807100da1b6c36f86f70d6216842d287c10ace02e4037878b1bbe1eb2037c3ff00b231dc3c084110f2d01b602c80f500ea01bc039806d09fa1f0427b85650b421bd432b808501ad01b607087c700da1f3c3e0805901ea0ab400a859700ea01bc039849109b2133c1dc8d47185a07ac79d406d8f9e016407087c700e201d403980cd0aca15ac2d086f50d561f0472d801300da19c428f843509ea140c0d28748819b03843e3807500e613e428f87c100db144c02c80f5055a0054036849109b22dd45ce81bb0322033479440e180ea01cc24784f70f82140c06bc1a50e9d02666398f631e710166020877301ae1d3c3a28109045a0a54037807303be197431b8f3702161f5404c828901c21f3c01e80590f8d038603787530eb2004c01e80eb0ead026611687d50512))) (q (q (ReplayFast.packedGroup 6 0x2c09d813517fe069405881cd007e123403b806a810f01f40058135034a02c4146803f039a123404386cd00d701ac36f86b11bbe0162043c399009901ae035805880fb00cc22881dd02c101de0e9808a806706940588077011e026c02c8033001a032401f848d00160a3c09e81a3051a03a40e6824b00d601f463c80568067002c019809b00ba00fc043802300bd021e02c81a5016212340308291010e073437386d900d500ce00581350136016402e804f034a02c401f806d1c6e00ca036c059009a029c036408f811e002a04fc00d051d023e01f808f00b2026e07b809a811f013c0d280b1069e0cfc0478041001a027c06c80338066015a04fc0a9009a0e641a780a709fe0a3c09a89130f85023e05880a90916017404784f0813733740208e3d0bbd023602c8047010200ea03fc74d072501f6027845b00ad01b61cc84c2801f0cc40074067880e003a013cbff004d005e24c8016806f02f401b4065887a0ada02ac047087e002a025cf9118560e32022ccef0b5e3402017c02f001d003601f804b034a02c427f857d0b76003414d8041008a058c01a404580963c34033804b034a02c401f8055001a010428a807d01460a44173800b008a04d42f284330d8a019438b806c80cf012c02a80410a2a38dc03e404b809600343388055008214540d280b10016023462a8067007e01fc246809a811b1544046409b80b2029c168408d80aa012c020851500fa117c7fc407d8422034a025c00d00aa0a6c020800b0b7a0694058836100fa012c01f407d9fde037c1084055807e16ec145800d053601040d280b10afa13fc01a8f21011a07ac782404b89fe00d6027805f0602011a006c0350a2a1a8c00680550da900d60258515002602c47b386a30bb237940208359039a026c01f809f0bca1b1435d875b00fa00d4052404b81660aa41218041009502ce28a86a3001a015402082ab1ff209445a24033807e003c17780ff0015005600a803281630054584407d802a01f202dc01500b502a600a8b0c814f00541da40a5802a0b9204fc0150589027600a824c8137005412a4095802a0a1a022c0150089024e00a82168123005474b408f802a391a046c0151515022600a8bc680f3005415f4077802a1f5a038c0150fa101b600a8a5e80cb00545374061802a230a02fc0151411017600a8b1480b300545444057802a2b4a027c01515f1013600a8aba808f005443c403f802a2c4a01ec01500be2e54584403b802a251a01cc09501f602dc023403385261c240728deb0d1100c66be8d79085a3332016c11107e20ec2010c2ef001d00760028b18801f0084007801d0baa0a2421485b50b1e2902014c985051d0076020801c804f2dcc71d82eb01fa126401f401f851212da00ec9b9005a003c2c7804f004e28fc00e888d005a003c2c7801f1492141401885370346289476d806d142e115c0488029058100c64468027147e292411a857d003a003c51e88f5052614dc33883c8804f0074156800f147a009429b81a5149219c451288f5016a15fc14983c8803b28e4156802d001e28f441a8027147e00940d280b1149223d405a801d05122c8a013c185004e1114446800f0b1e28f401890130cee03ba018c04f149100b60108a40804f0a5401640218962000444689650362000401d800e803f003c2e7801f14922eb40108027142d00860108a410062007c524800f00f2009451f8041147a00f403889488063007c524851511e9009e4468031001e111c2258033004e00e201ec88d001e007c5248025147e0ef401640398042003c50f8537105d00ce00f8a49001e01e44ad85370ff900c6007801f1492010403c819a8043003c00f85291491007e02085cb001e14ec000819b003e163c01084db007209642da8033009202142bc8031051900860078021003f223402089b900022594520801f148d00e6144800e806712645ff8016806331bc72480b30f2900862c78020805b01044dc40158082000400a400f8002003a015c5bd086100a616b82ba804b010403c8029034a17ac2e984df0a223e3c5998039171a0094106828c8053137c28885d30aba33ac59980391521009e0d88030804b091c2ae401b80263b5200cc0591869000e02c8750800309ec23c801b0032000c0d58001111a010401284e5034a292c0fe86fb0c96072447a822d137100962cb801b000600640ca8783097a15e46e98025145e06ac000888d0082009c75784d9016a0724525864d0b0a3ee2013c0250002000c0d28a3f145e292c54985851d05009600d8001003200940d284e5033e068c25e8bff0531009612c801b17fe04bc024819501861ba200dc9450aa2010400c80010052009c2cb8bff166a12c4012800304b23c3407e80f3023601dc081801b0342004c6ac82e1049202d46a78065174a35346a5800506ee03c478c401b803213a47968e1300360e9c2e8402984b2000c000810108561a140f340258002006412c81a500921394274819f0b2e2cd406d8bff005a03a4783854709ad000601281a517fe01842c98259000209cc13b80db02fa001c001888d023604642a8846d03c6382c5dd81730f89000661b8593004a2ffc0cf8eab0032107c25e85790ec60e5400181a5147e00f4780825900920a6407381d9111a0104000846d03c602742a88bbb1a1e117c0f58c1c804b009400c80410ab2) (ReplayFast.packedGroup 5 0x8600285af000e0ffc004801d16c2018c021825f12a90076003800f194a35340df8646803700142d783ff0016142c018800f0012360c6c38c1b006e333a00ac0050082000400d82891c7a005200dc005051237e200ac0150b22014c013811309c61b940718ed2802b096408d8f7f0051004e020800100230264028400980122dea006c3bf01750026002800f00ea0112002c00d034a003400480050036004400a80130076017c02b8061008e013c116806703650056002800d03c2005404a80090492024c008809d00aa016401d805d008e020400e8f60802b0024124809300220234016401180d60012006c015001a00ec006803f011202c42468009013a0154120400d801a002671880058082017c026857f004600fc2dd800900aa001403c809d007a00ea004c551004200cc0088009002a069c14b80f90156025c78d4005801a00146f5803b0112017c00280350a2619c4011804d00c215fc34a866f1d16008402d4035813a115c01a400580720274030802300b2017c01d804d008e020400280650026016c745866f162e310a032c0590102017c116804d004602c4053839f16a6197c2b48072807300e401ac06d002a172c7ee4023806a008c0584035807e140c037402d800a2c6a015cd87199e10b46c1400d8016021c09a803f00f200340d280b1051a0734015807d00b213fc032402b802201ec03c8deb034a02c42be8087026a004402a803f09fe003414681cd091a1bac0168341011213cc1a781d9009e015401585c90c721174023805f00e2016c01a8e89029e2e5c105898a805b0e6c1cc802d00ad021e04f8079802201ec0d280790022015404480b10afa01740488f6080fb004403dc047052a017a016c04d0037006c0208c5f01b1006e0808fd31eae0e2c00d84ab06b5006e080831b083a0c140808f571fa6006c03e8595005a2c74238402d8a22301c1ce8f0d07ee0fcc016807b015e010462a407d82023f4c7a88f57157e2e6c29c8db280ef33d43db406f834a00ea01cc5cf0041008e27f803e8043008c010803900be0084036805d0462002c035804d087615fc2de83c880db004448f406b88aa2ffc00a81a716ae000408282ff03420104181403d8e12018201cc29300bd00560048023007200cc02c800b087a16f40308021016215f4008801500bd00e6351805d00420e1402f82310526002c2de80b10afa00e4037804c8073004401c40338b96004401e4021802200ea004c009002300fc03e8033008201ac145800b027604d40d280b100023e3c7f7801100da02b402c80570736008426140118066004402e406b8066021c03583951cc501ae146803300fa)) (q (ReplayFast.packedGroup 4 0x964024800317fe01040008bfd07f6065c14b828d0156087c025807e80130014007828904b2002c0048003008200040cd85d30baa3ad403f80a11dc6329a008c005001e0a2412c800d17fe010400080110ba6175475a807f1dc60a340798df9032e169c69d4013800a0a2412c800d0016001c0018041000200bc00885d30baa3ad470586e4801f000c007401186d20d9c2e8400f803e0012006c00500060a242dc8005051209640248003008200041c58abf004a14a462a8013010a020c188400b9c7a0012004ceab000a000414480030082066c008897e800f00141448005000612dc0028d590b1e0caa001c005002a16a42118d59000a00542d78259024a10a40008041023e16a4006819b000e16ac00486e517d62f5c001835f0016142c007802a8013001400a85af04b216a40068125002e38f40008041023e066c00383ff0a9e000c004801b051a35ac4c4801d16c2018c5da8bb107aa03141be80188037001400a85af04b203cc71e828b00ed000e020800119462ecc6768d7d1aee05a41ea80c106fa000c00c8d4b013235ba00bc005002a16bc12c812501e6108c0008041023e16a4006819b000e16ac5ff85791c12335400b84a5193638b4595801309c6076429d87750a8e15341528fd700360a2c034802119462ecc67686611a95) (ReplayFast.packedGroup 0 0x3aac0098005051200340038003002200242d9835f04c216e400280090512))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24803 : (runProg 6 (evenMask 217) (s24803,get4 s24803 0) p24803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h100 h103 h104 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24803 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4956,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1139 7),(R Z5648 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,(R Z6943 u80 80),Z2243,Z2243⟩,Z3372⟩,⟨⟨Z267,(R Z5089 u84 84),Z267,Z267⟩,⟨Z1427,(R Z5748 u117 117),Z1427,Z1427⟩,⟨(R u104 Z2488 104),(R Z7161 u52 52),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3645⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5263,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1755,(R Z5858 u117 117),Z1755,Z1755⟩,⟨(R u62 Z2780 62),(R Z7470 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3866⟩,⟨⟨(R u71 Z751 71),(R (R Z5472 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1997 7),(R Z6786 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z7747 u28 28),Z3018,Z3018⟩,(R (R (R Z4511 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4989,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1182,(R (R Z5668 u100 100) u117 117),Z1182,Z1182⟩,⟨(R u76 Z2275 76),Z7006,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3424⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1580 93),(R Z5770 u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2584 u18 18) u52 52),Z7241,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3712⟩,⟨⟨(R u76 Z581 76),(R Z5286 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1789,(R Z6411 u28 28),Z1789,Z1789⟩,⟨Z2826,(R Z7596 u28 28),Z2826,Z2826⟩,(R Z4076 u100 100)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5499 u117 117),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u121 Z2119 121),Z6822,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7779,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4614⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5008 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1223,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1223,Z1223⟩,⟨(R u62 Z2360 62),(R Z7075 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3472⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z5795 u63 63) u109 109) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2646,(R Z7300 u80 80),Z2646,Z2646⟩,Z3762⟩,⟨⟨Z652,(R (R (R Z5309 u63 63) u117 117) u127 127),Z652,Z652⟩,⟨Z1885,Z6725,Z1885,Z1885⟩,⟨(R (R Z2902 u40 40) u64 64),(R Z7645 u28 28),(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩,(R Z4183 u84 84)⟩,⟨⟨(R Z966 u84 84),Z5601,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2180,Z6848,Z2180,Z2180⟩,⟨(R u62 Z3182 62),(R Z7838 u52 52),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5034 u109 109),Z141,Z141⟩,⟨Z1361,(R Z5725 u109 109),Z1361,Z1361⟩,⟨Z2408,(R Z7130 u28 28),Z2408,Z2408⟩,Z3545⟩,⟨⟨(R u65 Z424 65),Z5240,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1703 65),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2713 u100 100),(R (R Z7421 u52 52) u80 80),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3823⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5447 u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u104 Z1953 104),(R Z6754 u28 28),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z2936 57),Z7712,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4424 u100 100)⟩,⟨⟨(R Z1098 u18 18),(R Z5621 u117 117),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2223,(R Z6883 u52 52),Z2223,Z2223⟩,Z3317,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4960,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1148 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,Z6964,Z2248,Z2248⟩,Z3378⟩,⟨⟨Z271,(R (R Z5131 u84 84) u100 100),Z271,Z271⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5752 u63 63) u127 127),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2507,(R Z7172 u52 52),Z2507,Z2507⟩,Z3653⟩,⟨⟨(R Z514 u12 12),(R (R Z5267 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1760 u100 100),(R (R Z5862 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 Z2787 62),(R (R Z7484 u52 52) u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3875⟩,⟨⟨(R Z780 u12 12),(R Z5477 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 Z2076 104),(R (R Z6791 u52 52) u80 80),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3032 57),(R (R Z7752 u28 28) u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4994 u100 100) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1189,(R Z5674 u100 100),Z1189,Z1189⟩,⟨(R u76 Z2287 76),Z7018,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3430⟩,⟨⟨(R u71 Z320 71),(R (R Z5170 u84 84) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1591 93),(R Z5775 u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u82 Z2599 82),(R Z7254 u28 28),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3733⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5291 u63 63) u109 109) u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6537 u28 28),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2848,Z7611,Z2848,Z2848⟩,(R Z4090 u109 109)⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5588 u100 100),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z2136,Z6831,Z2136,Z2136⟩,⟨Z3105,(R Z7801 u52 52),Z3105,Z3105⟩,(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5013 u109 109),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1230 u84 84),(R (R (R Z5706 u63 63) u100 100) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u62 Z2367 62),(R Z7097 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3510⟩,⟨⟨(R u71 Z363 71),Z5212,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1663 1),(R (R Z5801 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,(R Z7343 u28 28),Z2656,Z2656⟩,Z3778⟩,⟨⟨Z658,(R Z5431 u100 100),Z658,Z658⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z6733 u80 80),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2911,(R Z7688 u28 28),Z2911,Z2911⟩,(R Z4223 u109 109)⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5606,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R Z2187 u122 122),Z6856,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R u62 Z3194 62) u64 64),(R Z4714 u117 117)⟩⟩,⟨⟨⟨Z164,Z5040,Z164,Z164⟩,⟨Z1373,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1373,Z1373⟩,⟨(R Z2427 u63 63),Z7145,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3603⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5245,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1713,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1713,Z1713⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7437 u80 80),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3829⟩,⟨⟨(R u7 Z710 7),Z5455,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1962 104),(R Z6762 u52 52),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2942 57),Z7717,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4431⟩,⟨⟨(R u82 Z1103 82),(R Z5625 u109 109),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2230,Z6898,Z2230,Z2230⟩,Z3321,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4981,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1163 71),(R Z5657 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2256,Z6984,Z2256,Z2256⟩,Z3385⟩,⟨⟨Z293,(R (R Z5144 u84 84) u117 117),Z293,Z293⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5759,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R Z7194 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨(R u76 Z523 76),(R Z5273 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1764 u100 100),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2809 126),Z7581,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3879⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6809,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z3047 121),(R Z7763 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4570⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4998 u100 100) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1197,(R (R Z5685 u100 100) u109 109),Z1197,Z1197⟩,⟨Z2318,Z7045,Z2318,Z2318⟩,Z3446⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1620,(R (R Z5782 u63 63) u127 127),Z1620,Z1620⟩,⟨Z2613,Z7268,Z2613,Z2613⟩,Z3739⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5297 u63 63) u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1822,Z6714,Z1822,Z1822⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z7616 u52 52),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4111⟩,⟨⟨Z926,(R Z5592 u100 100),Z926,Z926⟩,⟨Z2157,(R Z6839 u28 28),Z2157,Z2157⟩,⟨(R Z3118 u122 122),(R Z7817 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩,Z4652⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5019,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1234 u84 84),Z5711,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u126 Z2390 126),(R Z7105 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3519⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5218 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u1 Z1675 1),(R Z5812 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2662,(R Z7359 u28 28),Z2662,Z2662⟩,Z3784⟩,⟨⟨Z676,Z5436,Z676,Z676⟩,⟨Z1931,Z6741,Z1931,Z1931⟩,⟨Z2917,(R Z7693 u28 28),Z2917,Z2917⟩,Z4334⟩,⟨⟨(R Z1049 u29 29),Z5611,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2196,Z6865,Z2196,Z2196⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z4729 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5050 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1388 u89 89),(R (R Z5737 u63 63) u127 127),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R Z7150 u52 52),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,Z3616⟩,⟨⟨(R u76 Z467 76),(R Z5255 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1726,(R (R Z5842 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2740,(R (R Z7450 u28 28) u80 80),Z2740,Z2740⟩,Z3854⟩,⟨⟨(R u7 Z720 7),Z5461,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1968,Z6773,Z1968,Z1968⟩,⟨(R u57 Z2948 57),(R Z7734 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4462⟩,⟨⟨(R u82 Z1115 82),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2235,Z6925,Z2235,Z2235⟩,Z3335,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4985,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1171 71),(R Z5663 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2269,(R Z6993 u28 28),Z2269,Z2269⟩,Z3412⟩,⟨⟨Z297,(R Z5150 u84 84),Z297,Z297⟩,⟨(R (R Z1521 u26 26) u29 29),(R (R Z5764 u109 109) u117 117),(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨(R u121 Z2548 121),Z7219,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩,⟨⟨Z545,Z5279,Z545,Z545⟩,⟨Z1773,Z6057,Z1773,Z1773⟩,⟨(R u126 Z2816 126),(R Z7591 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3947⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5493 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u57 Z2089 57),Z6815,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),Z7769,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4594⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5003,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1205,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1205,Z1205⟩,⟨(R u62 Z2351 62),(R Z7051 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3458⟩,⟨⟨Z334,(R (R (R Z5186 u63 63) u84 84) u127 127),Z334,Z334⟩,⟨Z1637,(R (R Z5787 u63 63) u127 127),Z1637,Z1637⟩,⟨(R Z2637 u52 52),Z7275,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3756⟩,⟨⟨Z621,(R (R Z5302 u63 63) u127 127),Z621,Z621⟩,⟨(R (R Z1843 u40 40) u52 52),Z6720,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z7628 u52 52),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R Z4154 u84 84)⟩,⟨⟨Z943,(R (R (R Z5597 u63 63) u100 100) u127 127),Z943,Z943⟩,⟨Z2164,(R Z6844 u28 28),Z2164,Z2164⟩,⟨(R Z3123 u122 122),Z7822,(R Z3123 u122 122),(R Z3123 u122 122)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5025 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5717 u109 109),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2401,Z7120,Z2401,Z2401⟩,Z3530⟩,⟨⟨(R u1 Z398 1),Z5236,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1695 65),(R Z5821 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2693,Z7379,Z2693,Z2693⟩,Z3803⟩,⟨⟨Z687,(R Z5443 u100 100),Z687,Z687⟩,⟨Z1949,(R Z6746 u52 52),Z1949,Z1949⟩,⟨(R u104 Z2923 104),Z7706,(R u104 Z2923 104),(R u104 Z2923 104)⟩,Z4359⟩,⟨⟨Z1076,(R (R Z5616 u63 63) u127 127),Z1076,Z1076⟩,⟨Z2213,(R Z6872 u52 52),Z2213,Z2213⟩,(R u126 Z3304 126),(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5056 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 Z1421 90),Z5741,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2475 u40 40) u64 64),Z7155,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3620⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5259,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1735,(R (R Z5852 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2745,(R Z7461 u80 80),Z2745,Z2745⟩,Z3861⟩,⟨⟨(R u71 Z745 71),Z5466,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1992 7),(R Z6782 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7742 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,(R Z4486 u100 100)⟩,⟨⟨Z1129,(R Z5639 u117 117),Z1129,Z1129⟩,⟨Z2239,(R Z6935 u80 80),Z2239,Z2239⟩,Z3353,(R (R Z4936 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4957,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2244,(R (R Z6944 u52 52) u80 80),Z2244,Z2244⟩,Z3373⟩,⟨⟨Z268,(R Z5095 u84 84),Z268,Z268⟩,⟨(R u76 Z1430 76),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u104 Z2491 104),Z7167,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3647⟩,⟨⟨(R u90 Z483 90),(R Z5264 u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1756,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1756,Z1756⟩,⟨(R u62 Z2781 62),(R Z7471 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3868⟩,⟨⟨Z761,(R Z5473 u109 109),Z761,Z761⟩,⟨(R u104 Z2070 104),(R Z6787 u80 80),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3020 57),(R Z7748 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4512 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4990 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1183,(R Z5670 u100 100),Z1183,Z1183⟩,⟨(R u76 Z2278 76),Z7009,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3425⟩,⟨⟨(R u7 Z317 7),(R Z5158 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1581 93),Z5772,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7249 u28 28),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3713⟩,⟨⟨(R u76 Z582 76),(R (R Z5288 u109 109) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1791,(R Z6493 u28 28),Z1791,Z1791⟩,⟨Z2828,Z7605,Z2828,Z2828⟩,Z4082⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z5502 u63 63) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u121 Z2123 121),Z6823,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7781,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5010,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1224,(R (R Z5702 u100 100) u117 117),Z1224,Z1224⟩,⟨(R u62 Z2362 62),(R Z7078 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3498⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5796,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2647,(R Z7303 u80 80),Z2647,Z2647⟩,Z3763⟩,⟨⟨Z653,Z5310,Z653,Z653⟩,⟨Z1888,Z6728,Z1888,Z1888⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),Z7667,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z967 u84 84),Z5602,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2183 u122 122),Z6849,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3191 62),(R Z7842 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4702⟩⟩,⟨⟨⟨Z157,(R (R (R Z5035 u63 63) u109 109) u127 127),Z157,Z157⟩,⟨(R Z1364 u28 28),(R Z5726 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2423,(R Z7133 u28 28),Z2423,Z2423⟩,Z3547⟩,⟨⟨(R u65 Z431 65),Z5242,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1704 65),(R (R Z5832 u109 109) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7427 u80 80),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3824⟩,⟨⟨(R Z703 u94 94),(R Z5452 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u104 Z1954 104),Z6757,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2938 57),Z7714,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4425⟩,⟨⟨Z1100,Z5622,Z1100,Z1100⟩,⟨Z2224,Z6893,Z2224,Z2224⟩,Z3318,(R Z4925 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4965 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1149 7),(R Z5654 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2250,Z6968,Z2250,Z2250⟩,Z3380⟩,⟨⟨Z288,(R (R Z5136 u84 84) u100 100),Z288,Z288⟩,⟨(R u93 Z1487 93),Z5754,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2509 57),(R Z7178 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3656⟩,⟨⟨(R Z515 u12 12),Z5268,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1761 u100 100),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 Z2789 62),(R Z7568 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3876⟩,⟨⟨(R Z783 u12 12),(R (R Z5480 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z6792 u80 80),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u57 Z3033 57),(R Z7753 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4995 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1191,(R (R Z5676 u100 100) u117 117),Z1191,Z1191⟩,⟨(R Z2289 u100 100),(R Z7020 u52 52),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3441⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1604 u127 127),Z5777,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u82 Z2602 82),(R (R Z7255 u28 28) u52 52),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3735⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5293,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z6539 u28 28),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R Z2849 u63 63),Z7612,(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z4098⟩,⟨⟨Z917,(R Z5589 u100 100),Z917,Z917⟩,⟨Z2145,Z6832,Z2145,Z2145⟩,⟨Z3114,Z7802,Z3114,Z3114⟩,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5014,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1231 u84 84),(R (R (R Z5707 u63 63) u100 100) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u62 Z2368 62),Z7099,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3512⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5213,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u1 Z1666 1),(R Z5803 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,Z7346,Z2659,Z2659⟩,Z3780⟩,⟨⟨Z663,Z5432,Z663,Z663⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z6735,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u104 Z2912 104),(R Z7689 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z5607 u63 63) u127 127),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R Z2188 u122 122),Z6857,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u126 Z3201 126),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5041 u63 63) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1384,Z5732,Z1384,Z1384⟩,⟨Z2434,Z7146,Z2434,Z2434⟩,Z3611⟩,⟨⟨(R Z462 u12 12),(R (R Z5246 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1714,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1714,Z1714⟩,⟨Z2722,(R (R Z7442 u52 52) u80 80),Z2722,Z2722⟩,Z3830⟩,⟨⟨(R u7 Z713 7),(R Z5456 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 Z1963 104),(R Z6764 u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2945 57),Z7719,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4434⟩,⟨⟨(R u82 Z1108 82),(R Z5626 u109 109),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2232,(R Z6899 u52 52),Z2232,Z2232⟩,Z3322,(R Z4929 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4982,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1165 71),(R (R Z5659 u100 100) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,Z6985,Z2259,Z2259⟩,Z3386⟩,⟨⟨Z294,(R Z5146 u84 84),Z294,Z294⟩,⟨(R u62 Z1515 62),(R (R Z5760 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2541 121),(R Z7195 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3668⟩,⟨⟨(R u76 Z526 76),Z5274,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1765,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1765,Z1765⟩,⟨(R u126 Z2812 126),(R Z7588 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3881⟩,⟨⟨(R u1 Z827 1),Z5488,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z6810,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u121 Z3048 121),(R (R Z7764 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5000 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1199,(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127),Z1199,Z1199⟩,⟨Z2319,Z7046,Z2319,Z2319⟩,Z3451⟩,⟨⟨(R u71 Z328 71),(R (R Z5179 u84 84) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5783 u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2632,Z7269,Z2632,Z2632⟩,Z3741⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5299 u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1827,Z6715,Z1827,Z1827⟩,⟨(R (R Z2874 u103 103) u117 117),Z7617,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,Z4114⟩,⟨⟨Z928,(R (R Z5594 u100 100) u117 117),Z928,Z928⟩,⟨Z2159,(R Z6840 u28 28),Z2159,Z2159⟩,⟨(R Z3119 u122 122),Z7819,(R Z3119 u122 122),(R Z3119 u122 122)⟩,Z4663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5020 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1250 57),(R Z5713 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2391 126),Z7106,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3521⟩,⟨⟨Z387,Z5219,Z387,Z387⟩,⟨(R u65 Z1689 65),(R (R Z5816 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,(R (R Z7360 u28 28) u52 52),Z2663,Z2663⟩,Z3786⟩,⟨⟨Z677,Z5437,Z677,Z677⟩,⟨Z1933,Z6742,Z1933,Z1933⟩,⟨(R u104 Z2920 104),(R Z7694 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4343⟩,⟨⟨(R u93 Z1051 93),Z5612,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2198,Z6866,Z2198,Z2198⟩,(R u126 Z3301 126),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5052 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1389 u89 89),Z5738,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R (R Z2452 u103 103) u127 127),Z7151,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3617⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5256 u100 100),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1729,(R (R Z5846 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2741,(R (R (R Z7451 u28 28) u52 52) u80 80),Z2741,Z2741⟩,Z3858⟩,⟨⟨(R u7 Z722 7),(R (R Z5463 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1969,(R Z6777 u52 52),Z1969,Z1969⟩,⟨(R u121 Z2955 121),(R Z7738 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z1118,Z5632,Z1118,Z1118⟩,⟨Z2236,Z6926,Z2236,Z2236⟩,Z3337,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4986,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1172 71),(R Z5665 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2271,(R Z6994 u28 28),Z2271,Z2271⟩,Z3413⟩,⟨⟨(R u7 Z305 7),(R Z5151 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1553,(R Z5766 u109 109),Z1553,Z1553⟩,⟨Z2560,Z7220,Z2560,Z2560⟩,Z3707⟩,⟨⟨(R u76 Z574 76),(R Z5281 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1779,Z6059,Z1779,Z1779⟩,⟨(R u126 Z2818 126),(R Z7593 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3967⟩,⟨⟨(R u65 Z849 65),Z5494,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2095 57),(R Z6816 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3069 u127 127),Z7773,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4600⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5004 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1207,(R (R Z5694 u100 100) u117 117),Z1207,Z1207⟩,⟨(R u62 Z2354 62),Z7060,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3469⟩,⟨⟨(R u7 Z335 7),(R (R Z5187 u84 84) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1650,(R (R Z5788 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2642,(R Z7276 u52 52),Z2642,Z2642⟩,Z3757⟩,⟨⟨(R u93 Z628 93),(R (R Z5306 u63 63) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6721 u28 28),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2878,(R Z7630 u52 52),Z2878,Z2878⟩,(R Z4162 u84 84)⟩,⟨⟨Z958,Z5598,Z958,Z958⟩,⟨Z2171,(R Z6845 u28 28),Z2171,Z2171⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7828 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4674⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5029 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1341,Z5718,Z1341,Z1341⟩,⟨Z2402,Z7121,Z2402,Z2402⟩,Z3531⟩,⟨⟨(R u65 Z415 65),Z5237,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2694,(R (R Z7413 u28 28) u80 80),Z2694,Z2694⟩,Z3805⟩,⟨⟨Z696,(R Z5444 u100 100),Z696,Z696⟩,⟨(R Z1950 u40 40),Z6747,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2924 104),Z7708,(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4362⟩,⟨⟨Z1079,(R Z5617 u109 109),Z1079,Z1079⟩,⟨Z2217,Z6873,Z2217,Z2217⟩,(R u126 Z3305 126),(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5060 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5742 u63 63) u127 127),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7156 u52 52),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3633⟩,⟨⟨(R u76 Z479 76),(R Z5260 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1743,Z5855,Z1743,Z1743⟩,⟨Z2772,(R Z7465 u80 80),Z2772,Z2772⟩,Z3862⟩,⟨⟨(R u71 Z746 71),Z5467,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1993 7),(R (R Z6783 u28 28) u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7744 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4490 u100 100)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2240,(R (R Z6936 u28 28) u80 80),Z2240,Z2240⟩,Z3355,Z4953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4958 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),Z5650,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2245,(R Z6961 u28 28),Z2245,Z2245⟩,Z3375⟩,⟨⟨Z269,(R Z5117 u84 84),Z269,Z269⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5750,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u104 Z2497 104),(R Z7168 u52 52),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3649⟩,⟨⟨(R u90 Z485 90),Z5265,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1758,Z5860,Z1758,Z1758⟩,⟨(R u62 Z2783 62),(R (R Z7472 u52 52) u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3873⟩,⟨⟨Z774,Z5474,Z774,Z774⟩,⟨(R u104 Z2071 104),(R Z6789 u80 80),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3021 57),(R Z7750 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4514⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4991 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1184,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1184,Z1184⟩,⟨(R u76 Z2281 76),(R Z7014 u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3427⟩,⟨⟨(R u71 Z318 71),(R (R Z5166 u84 84) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1582 93),(R (R Z5773 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u82 Z2590 82),(R Z7250 u28 28),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3716⟩,⟨⟨(R u76 Z587 76),(R Z5289 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1805,Z6517,Z1805,Z1805⟩,⟨Z2829,Z7609,Z2829,Z2829⟩,Z4086⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u121 Z2125 121),(R Z6829 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7797,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5011 u63 63) u127 127),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1228,(R (R Z5703 u100 100) u117 117),Z1228,Z1228⟩,⟨(R u62 Z2364 62),(R Z7079 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3500⟩,⟨⟨(R u7 Z342 7),Z5209,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5798 u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2651,(R (R Z7305 u52 52) u80 80),Z2651,Z2651⟩,Z3775⟩,⟨⟨Z654,(R (R Z5311 u63 63) u127 127),Z654,Z654⟩,⟨Z1893,(R Z6729 u52 52),Z1893,Z1893⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),Z7672,(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z968 u84 84),(R Z5604 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2185 u122 122),Z6850,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 Z3192 62),(R Z7851 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5036,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1365 u28 28),(R (R Z5728 u109 109) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2425 u63 63),(R (R Z7135 u28 28) u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3550⟩,⟨⟨(R Z436 u89 89),(R Z5243 u117 117),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1706,(R (R Z5833 u109 109) u117 117),Z1706,Z1706⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R Z7432 u52 52) u80 80),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3826⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z5453 u63 63) u100 100) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1957,Z6760,Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z7715,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4427⟩,⟨⟨(R Z1101 u18 18),Z5623,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2226,Z6894,Z2226,Z2226⟩,Z3319,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4979 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1158 71),(R (R Z5655 u100 100) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,(R Z6969 u52 52),Z2253,Z2253⟩,Z3382⟩,⟨⟨Z290,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),Z290,Z290⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5755,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z7180,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3658⟩,⟨⟨(R Z518 u12 12),Z5270,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1762 u100 100),(R (R Z5868 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 Z2790 62),(R Z7578 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3877⟩,⟨⟨Z811,(R Z5481 u109 109),Z811,Z811⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6807,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u57 Z3034 57),(R Z7756 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4554⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4996 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,(R Z5678 u100 100),Z1193,Z1193⟩,⟨Z2310,(R Z7025 u52 52),Z2310,Z2310⟩,Z3443⟩,⟨⟨(R u71 Z324 71),(R (R Z5174 u84 84) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1606,(R (R Z5778 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u82 Z2605 82),Z7265,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3737⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5294 u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1817 u103 103),(R Z6553 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2850 u63 63),Z7614,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4100⟩,⟨⟨Z919,(R (R Z5590 u100 100) u109 109),Z919,Z919⟩,⟨Z2147,Z6833,Z2147,Z2147⟩,⟨Z3116,(R Z7813 u52 52),Z3116,Z3116⟩,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5015,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1232,(R Z5709 u109 109),Z1232,Z1232⟩,⟨(R u126 Z2386 126),Z7100,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3515⟩,⟨⟨(R u71 Z366 71),Z5215,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1672 1),(R (R Z5806 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2660,(R Z7354 u28 28),Z2660,Z2660⟩,Z3782⟩,⟨⟨Z667,Z5433,Z667,Z667⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z6737,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u104 Z2914 104),(R Z7690 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R Z4250 u63 63) u127 127)⟩,⟨⟨Z1023,Z5608,Z1023,Z1023⟩,⟨Z2189,(R Z6861 u52 52),Z2189,Z2189⟩,(R u126 Z3202 126),Z4722⟩⟩,⟨⟨⟨Z194,(R Z5043 u117 117),Z194,Z194⟩,⟨Z1385,(R Z5734 u117 117),Z1385,Z1385⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z7148,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3613⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5247 u100 100),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1723,Z5838,Z1723,Z1723⟩,⟨Z2731,(R (R Z7445 u28 28) u80 80),Z2731,Z2731⟩,Z3833⟩,⟨⟨(R u7 Z714 7),Z5457,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 Z1965 104),(R Z6769 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2946 57),(R Z7728 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4435⟩,⟨⟨(R u82 Z1109 82),(R (R Z5628 u109 109) u117 117),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2233,Z6909,Z2233,Z2233⟩,Z3324,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4983 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1167 71),(R Z5661 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2264 u12 12),Z6989,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3388⟩,⟨⟨Z295,(R (R (R Z5147 u63 63) u84 84) u127 127),Z295,Z295⟩,⟨(R u62 Z1516 62),(R Z5761 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2542 121),(R (R Z7200 u52 52) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3672⟩,⟨⟨(R u76 Z529 76),(R (R Z5276 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1767,(R (R Z5872 u63 63) u127 127),Z1767,Z1767⟩,⟨(R u126 Z2813 126),(R Z7589 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3899⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5489,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z2083,Z6811,Z2083,Z2083⟩,⟨(R u121 Z3058 121),(R Z7767 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4582⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,(R (R Z5689 u100 100) u117 117),Z1200,Z1200⟩,⟨Z2320,Z7049,Z2320,Z2320⟩,Z3452⟩,⟨⟨(R u71 Z330 71),(R Z5181 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5784 u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2634 u52 52),(R Z7270 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3752⟩,⟨⟨Z599,Z5300,Z599,Z599⟩,⟨Z1833,(R Z6716 u80 80),Z1833,Z1833⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z7619,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z938,(R Z5595 u100 100),Z938,Z938⟩,⟨Z2161,(R Z6841 u28 28),Z2161,Z2161⟩,⟨(R Z3120 u122 122),Z7820,(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5022,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1251 57),Z5715,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2393 126),Z7110,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3524⟩,⟨⟨(R u1 Z389 1),(R (R Z5221 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1692 65),(R Z5817 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2664,Z7370,Z2664,Z2664⟩,Z3789⟩,⟨⟨Z683,Z5438,Z683,Z683⟩,⟨Z1934,Z6744,Z1934,Z1934⟩,⟨(R u104 Z2921 104),(R (R Z7695 u28 28) u52 52),(R u104 Z2921 104),(R u104 Z2921 104)⟩,Z4344⟩,⟨⟨(R u93 Z1054 93),(R Z5613 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2207,(R Z6867 u52 52),Z2207,Z2207⟩,(R u126 Z3302 126),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1390 u89 89),(R Z5739 u117 117),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2454,Z7152,Z2454,Z2454⟩,Z3618⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1732,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1732,Z1732⟩,⟨Z2743,(R Z7454 u80 80),Z2743,Z2743⟩,Z3859⟩,⟨⟨(R u7 Z723 7),Z5464,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1975,(R Z6780 u80 80),Z1975,Z1975⟩,⟨(R u121 Z2956 121),(R (R Z7739 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4470 u100 100)⟩,⟨⟨(R u82 Z1121 82),(R Z5634 u117 117),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2237,Z6928,Z2237,Z2237⟩,Z3351,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4987 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1174 71),(R Z5666 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2272 76),(R Z6998 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3415⟩,⟨⟨(R u7 Z314 7),(R (R Z5153 u84 84) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1558,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1558,Z1558⟩,⟨(R Z2581 u52 52),(R Z7225 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3708⟩,⟨⟨(R u76 Z575 76),Z5282,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1787,Z6075,Z1787,Z1787⟩,⟨(R Z2821 u117 117),(R Z7594 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5495 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2112 121),Z6818,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z7776,Z3071,Z3071⟩,Z4602⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5005,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1212,(R Z5696 u100 100),Z1212,Z1212⟩,⟨(R u62 Z2356 62),Z7064,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3470⟩,⟨⟨(R u7 Z336 7),(R (R Z5188 u84 84) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5790 u109 109),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2643,(R Z7288 u52 52),Z2643,Z2643⟩,Z3759⟩,⟨⟨(R u93 Z631 93),(R Z5307 u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1871,Z6723,Z1871,Z1871⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),(R Z7633 u28 28),(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩,(R Z4167 u84 84)⟩,⟨⟨Z961,Z5599,Z961,Z961⟩,⟨Z2173,(R (R Z6846 u28 28) u52 52),Z2173,Z2173⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7831,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5030 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1355,Z5719,Z1355,Z1355⟩,⟨Z2405,(R Z7126 u52 52),Z2405,Z2405⟩,Z3533⟩,⟨⟨(R u65 Z418 65),Z5238,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1700 65),(R (R Z5824 u109 109) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2697,(R Z7415 u80 80),Z2697,Z2697⟩,Z3806⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5445 u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u104 Z1951 104),Z6748,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2926,Z7709,Z2926,Z2926⟩,(R Z4421 u100 100)⟩,⟨⟨Z1092,Z5618,Z1092,Z1092⟩,⟨Z2220,(R Z6879 u52 52),Z2220,Z2220⟩,(R u126 Z3306 126),(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5066 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 Z1424 90),(R (R Z5746 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u104 Z2482 104),Z7157,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3642⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5261,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1744,(R (R Z5856 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u62 Z2774 62),(R (R Z7466 u52 52) u80 80),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3863⟩,⟨⟨(R u71 Z748 71),Z5468,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1995 7),(R Z6784 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7745 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4494 u100 100)⟩,⟨⟨(R u7 Z1135 7),(R Z5643 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2241,(R Z6939 u80 80),Z2241,Z2241⟩,Z3357,(R Z4954 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4959,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1146 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2247,Z6963,Z2247,Z2247⟩,Z3376⟩,⟨⟨Z270,(R Z5125 u84 84),Z270,Z270⟩,⟨(R u90 Z1433 90),(R (R Z5751 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2503 u80 80),(R Z7170 u52 52),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3651⟩,⟨⟨Z493,Z5266,Z493,Z493⟩,⟨(R Z1759 u100 100),(R (R Z5861 u63 63) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u62 Z2786 62),(R Z7473 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3874⟩,⟨⟨(R Z779 u12 12),Z5475,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u104 Z2072 104),(R Z6790 u80 80),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3022 57),(R Z7751 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4992 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1187,(R Z5673 u100 100),Z1187,Z1187⟩,⟨(R u76 Z2284 76),Z7016,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3428⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1590 93),Z5774,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u82 Z2596 82),(R Z7253 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3729⟩,⟨⟨(R u76 Z588 76),(R Z5290 u109 109),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6519,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2832,(R Z7610 u52 52),Z2832,Z2832⟩,Z4088⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5587 u100 100),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z2131 u109 109),Z6830,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3103,Z7800,Z3103,Z3103⟩,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5012,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2365 62),(R (R Z7080 u52 52) u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3505⟩,⟨⟨(R u71 Z361 71),Z5211,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1659,Z5800,Z1659,Z1659⟩,⟨Z2655,(R Z7322 u28 28),Z2655,Z2655⟩,Z3776⟩,⟨⟨Z657,(R (R Z5312 u63 63) u127 127),Z657,Z657⟩,⟨Z1894,Z6731,Z1894,Z1894⟩,⟨(R u104 Z2910 104),(R Z7676 u52 52),(R u104 Z2910 104),(R u104 Z2910 104)⟩,Z4204⟩,⟨⟨Z976,Z5605,Z976,Z976⟩,⟨(R Z2186 u122 122),Z6853,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u62 Z3193 62),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5038 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1372,(R Z5730 u109 109),Z1372,Z1372⟩,⟨(R Z2426 u63 63),Z7138,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3572⟩,⟨⟨Z440,Z5244,Z440,Z440⟩,⟨Z1712,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1712,Z1712⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7436 u80 80),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3827⟩,⟨⟨(R u7 Z707 7),Z5454,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z1961 104),Z6761,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2940 57),(R Z7716 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4429⟩,⟨⟨(R Z1102 u18 18),(R (R Z5624 u63 63) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2228,Z6897,Z2228,Z2228⟩,Z3320,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4980,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1161 71),(R Z5656 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,(R Z6982 u28 28),Z2254,Z2254⟩,Z3384⟩,⟨⟨Z291,(R Z5142 u84 84),Z291,Z291⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5757 u117 117),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z7181,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩,⟨⟨Z519,Z5271,Z519,Z519⟩,⟨Z1763,(R Z5869 u117 117),Z1763,Z1763⟩,⟨(R u62 Z2792 62),Z7580,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3878⟩,⟨⟨(R u1 Z823 1),(R Z5482 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z6808 u28 28),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u121 Z3046 121),(R (R Z7757 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4997 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1195,(R (R (R Z5679 u63 63) u100 100) u127 127),Z1195,Z1195⟩,⟨Z2316,(R Z7034 u52 52),Z2316,Z2316⟩,Z3445⟩,⟨⟨(R u71 Z325 71),(R Z5176 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1614,(R Z5779 u117 117),Z1614,Z1614⟩,⟨(R Z2607 u122 122),Z7266,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3738⟩,⟨⟨(R u76 Z596 76),Z5295,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1820,Z6713,Z1820,Z1820⟩,⟨Z2858,Z7615,Z2858,Z2858⟩,Z4102⟩,⟨⟨Z922,(R Z5591 u100 100),Z922,Z922⟩,⟨Z2151,(R Z6837 u52 52),Z2151,Z2151⟩,⟨Z3117,(R Z7815 u52 52),Z3117,Z3117⟩,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5017 u117 117),Z88,Z88⟩,⟨(R Z1233 u84 84),Z5710,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 Z2388 126),Z7104,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3517⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5216,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u1 Z1674 1),(R (R Z5810 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2661,(R Z7355 u28 28),Z2661,Z2661⟩,Z3783⟩,⟨⟨Z675,Z5434,Z675,Z675⟩,⟨Z1924,(R Z6738 u28 28),Z1924,Z1924⟩,⟨(R u104 Z2916 104),(R Z7691 u28 28),(R u104 Z2916 104),(R u104 Z2916 104)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R Z1044 u29 29),Z5610,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2194,Z6863,Z2194,Z2194⟩,(R u126 Z3207 126),(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5046 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1386,Z5736,Z1386,Z1386⟩,⟨(R (R Z2449 u103 103) u109 109),Z7149,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,Z3615⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z5254 u100 100) u117 117),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1724,(R Z5839 u117 117),Z1724,Z1724⟩,⟨Z2735,(R (R Z7446 u28 28) u80 80),Z2735,Z2735⟩,Z3835⟩,⟨⟨(R u7 Z716 7),Z5458,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 Z1966 104),Z6772,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2947 57),(R Z7733 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4456 u117 117)⟩,⟨⟨(R u82 Z1114 82),(R Z5630 u109 109),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2234,(R Z6915 u52 52),Z2234,Z2234⟩,Z3326,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4984,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2267 u12 12),(R Z6990 u52 52),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3390⟩,⟨⟨Z296,(R Z5148 u84 84),Z296,Z296⟩,⟨(R u62 Z1520 62),(R Z5762 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2547 121),(R Z7217 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675⟩,⟨⟨Z535,Z5278,Z535,Z535⟩,⟨Z1770,(R Z6043 u80 80),Z1770,Z1770⟩,⟨(R u126 Z2815 126),(R Z7590 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3939⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5492,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u57 Z2086 57),Z6812,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),(R (R Z7768 u28 28) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5002,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1201,(R Z5691 u100 100),Z1201,Z1201⟩,⟨Z2348,Z7050,Z2348,Z2348⟩,Z3456⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2635 u52 52),Z7274,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3754⟩,⟨⟨(R Z620 u29 29),Z5301,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6718,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z7621 u52 52),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R Z4150 u84 84)⟩,⟨⟨Z940,(R Z5596 u100 100),Z940,Z940⟩,⟨Z2162,(R Z6842 u28 28),Z2162,Z2162⟩,⟨(R Z3121 u122 122),(R Z7821 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5023,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5716 u63 63) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u126 Z2394 126),(R Z7116 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3528⟩,⟨⟨(R u1 Z392 1),(R Z5235 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1694 65),(R (R Z5819 u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z7377,Z2665,Z2665⟩,Z3801⟩,⟨⟨Z685,(R (R Z5442 u63 63) u127 127),Z685,Z685⟩,⟨(R Z1945 u40 40),Z6745,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2922,Z7705,Z2922,Z2922⟩,Z4347⟩,⟨⟨(R Z1072 u117 117),Z5614,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2210,Z6870,Z2210,Z2210⟩,(R u126 Z3303 126),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5055 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1391 u89 89),Z5740,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2461,Z7154,Z2461,Z2461⟩,Z3619⟩,⟨⟨(R u90 Z476 90),Z5258,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1734,(R (R Z5851 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2744,(R (R Z7459 u52 52) u80 80),Z2744,Z2744⟩,Z3860⟩,⟨⟨(R u71 Z742 71),(R Z5465 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1990 7),(R Z6781 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z7741 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4478 u100 100)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5637 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2238,(R Z6933 u80 80),Z2238,Z2238⟩,Z3352,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4988,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1175 71),(R Z5667 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2274,(R (R Z6999 u28 28) u52 52),Z2274,Z2274⟩,Z3422⟩,⟨⟨(R u7 Z315 7),(R Z5155 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1574 u29 29),Z5768,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2582 u18 18) u52 52),Z7240,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3710⟩,⟨⟨(R u76 Z576 76),Z5283,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1788,(R Z6409 u28 28),Z1788,Z1788⟩,⟨Z2825,(R (R Z7595 u28 28) u52 52),Z2825,Z2825⟩,Z4064⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z5498 u63 63) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u121 Z2117 121),(R Z6819 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7778,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,Z4610⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5006,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1217,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1217,Z1217⟩,⟨(R u62 Z2358 62),Z7065,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3471⟩,⟨⟨(R u7 Z337 7),(R Z5190 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1654 u94 94),(R Z5794 u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2645,(R Z7292 u52 52),Z2645,Z2645⟩,Z3760⟩,⟨⟨(R Z647 u109 109),(R Z5308 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1879,Z6724,Z1879,Z1879⟩,⟨(R (R Z2900 u52 52) u64 64),Z7636,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R Z4182 u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z5600 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2177,(R Z6847 u28 28),Z2177,Z2177⟩,⟨(R u62 Z3181 62),(R Z7832 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4686⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5032 u109 109) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1358,Z5723,Z1358,Z1358⟩,⟨Z2406,(R Z7129 u28 28),Z2406,Z2406⟩,Z3534⟩,⟨⟨(R u65 Z422 65),(R Z5239 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1701 65),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2703,(R Z7416 u80 80),Z2703,Z2703⟩,Z3808⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5446 u100 100) u109 109),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u104 Z1952 104),(R Z6749 u80 80),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2935 57),(R Z7710 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4423 u100 100)⟩,⟨⟨(R Z1097 u18 18),Z5619,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2222,(R Z6881 u52 52),Z2222,Z2222⟩,(R Z3315 u127 127),Z4922⟩⟩,⟨⟨⟨Z247,(R Z5071 u84 84),Z247,Z247⟩,⟨(R u76 Z1426 76),(R Z5747 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u104 Z2485 104),Z7160,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3644⟩,⟨⟨(R u76 Z481 76),Z5262,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1746,(R Z5857 u117 117),Z1746,Z1746⟩,⟨(R u62 Z2777 62),(R Z7468 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3864⟩,⟨⟨(R u71 Z749 71),Z5471,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1996 7),(R Z6785 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7746 u28 28) u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4510 u63 63) u100 100) u127 127)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,(R Z6942 u80 80),Z2242,Z2242⟩,Z3359,Z4955⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24803 ok24803)
