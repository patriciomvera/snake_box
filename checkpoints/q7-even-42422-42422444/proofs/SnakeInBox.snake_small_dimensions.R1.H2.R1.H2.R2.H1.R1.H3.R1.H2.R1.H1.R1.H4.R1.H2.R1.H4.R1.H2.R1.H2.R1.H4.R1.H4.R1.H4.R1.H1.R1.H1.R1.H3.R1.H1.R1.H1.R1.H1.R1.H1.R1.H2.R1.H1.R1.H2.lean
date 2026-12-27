import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s38915 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035937874518523976) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 125358956036150) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 1130511269347491872) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1657386792259289136) (lf 6493992585651732906004) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 900799099506311300) (lf 13690830902) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 1035953271506518080) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 138001460822078) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3195149) (lf 7305676349792728727578) (lf 3195149) (lf 3195149))) (node (node (lf 10805715081) (lf 116560313417756) (lf 10805715081) (lf 10805715081)) (node (lf 16174686353) (lf 1080983764853407834) (lf 16174686353) (lf 16174686353)) (node (lf 123709622493385) (lf 7305604282303086018568) (lf 123709622493385) (lf 123709622493385)) (node (lf 3342667) (lf 104465953521726) (lf 3342667) (lf 3342667))) (node (node (lf 18143888187405) (lf 1080976072835465292) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251527134608588390430) (lf 96766418878476) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029942616103) (lf 6493947545257412608012) (lf 61029942616103) (lf 61029942616103)) (lf 2031751))) (node (node (node (lf 1335429) (lf 136354072715354) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 139654620758070) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 137999715991588) (lf 1646665) (lf 1646665)) (node (lf 1728691) (lf 8781541973183208931348) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017453136398098442) (lf 112163608428616) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707655931444491223180) (lf 125358554284104) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 13556645962) (lf 1695823) (lf 1695823)) (node (lf 3162395) (lf 891800694129475616) (lf 3162395) (lf 3162395))) (node (node (lf 7748434236364146507923) (lf 1144050655263965212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846777897163571364) (lf 1117024664419172454) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1126021967331868826) (lf 7305676339897124077576) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3490145) (lf 1071975470918910040) (lf 3490145) (lf 3490145))) (node (node (lf 2214846491) (lf 123157382774880) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 1130496974890811412) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 6494001588452941152268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 136350985707564))) (node (node (node (lf 2483101701) (lf 139654620864638) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 918836585679126586) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 1130507971483648042) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941693) (lf 828755799991205910) (lf 1941693) (lf 1941693))) (node (node (lf 647199) (lf 1867988) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 9371927886321861476428) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 5682227753418909384712) (lf 16040845519) (lf 16040845519)) (node (lf 3260711) (lf 8191210143922015158310) (lf 3260711) (lf 3260711))) (node (node (lf 3691175955) (lf 125358554054700) (lf 3691175955) (lf 3691175955)) (node (lf 105016045559963) (lf 16845946950) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612367) (lf 855758701360300040) (lf 140202699612367) (lf 140202699612367)) (node (lf 3187075) (lf 1071961172301447230) (lf 3187075) (lf 3187075))) (node (node (lf 12819095703) (lf 139654621200510) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 138001058545686) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929871) (lf 909828289194442764) (lf 62129856929871) (lf 62129856929871)) (lf 139650057461886))) (node (node (node (lf 73735) (lf 16644407340) (lf 73735) (lf 73735)) (node (lf 32438613270563) (lf 1080966172667363386) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829979623499) (lf 1130534360165761072) (lf 58829979623499) (lf 58829979623499)) (node (lf 3195139) (lf 7305793441184017317910) (lf 3195139) (lf 3195139))) (node (node (lf 1695919) (lf 139653010145376) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491191824) (lf 131955623329898) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569923) (lf 666607518621007880) (lf 14698569923) (lf 14698569923)) (node (lf 3473723) (lf 8191210146121038413866) (lf 3473723) (lf 3473723))) (node (node (lf 102815008792731) (lf 139650057355318) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559197) (lf 1130507969201946632) (lf 12953559197) (lf 12953559197)) (node (lf 15101313184) (lf 972852293282758664) (lf 15101313184) (lf 15101313184)) (node (lf 1474699) (lf 999907975236288582) (lf 1474699) (lf 1474699))) (node (node (lf 123708011454621) (lf 125357210992694) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311491) (lf 1130507970409906202) (lf 125907840311491) (lf 125907840311491)) (node (lf 140203907735727) (lf 7305586274501646270484) (lf 140203907735727) (lf 140203907735727)) (lf 981886982677020730)))) (node (node (node (node (lf 155655) (lf 1144024265575612488) (lf 155655) (lf 155655)) (node (lf 8338730055520019054755) (lf 126459138850870) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6912811079) (lf 1130525562998865952) (lf 6912811079) (lf 6912811079)) (node (lf 132507124990128) (lf 6494001592850987663380) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 352267) (lf 105565599039546) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 1144039662563606592) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1130514570298343492) (lf 42336231399437) (lf 42336231399437)) (node (lf 3162383) (lf 999900282681540634) (lf 3162383) (lf 3162383))) (node (node (lf 1204243) (lf 1144000075715231772) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 136354744500320) (lf 12148170915) (lf 12148170915)) (node (lf 123159866671304) (lf 6493992579054663139336) (lf 123159866671304) (lf 123159866671304)) (node (lf 3244369) (lf 107764488208452) (lf 3244369) (lf 3244369))) (node (node (lf 103914654638235) (lf 15302557876) (lf 103914654638235) (lf 103914654638235)) (node (lf 140200686117039) (lf 1130511268005314572) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407143526599) (lf 693631313797922828) (lf 131407143526599) (lf 131407143526599)) (lf 774704907143184412))) (node (node (node (lf 1335431) (lf 1144037459983581280) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 1026926280639512634) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 138001058676774) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114783975) (lf 828747003898052630) (lf 17114783975) (lf 17114783975))) (node (node (lf 112710479093893) (lf 126457259802696) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 1117012567777820744) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 138002266128458) (lf 7449747535) (lf 7449747535)) (node (lf 3326235) (lf 7010555471708161441828) (lf 3326235) (lf 3326235))) (node (node (lf 99516339626131) (lf 1080958476085542956) (lf 99516339626131) (lf 99516339626131)) (node (lf 846777897163456660) (lf 139654620758122) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1826911) (lf 7305703361494888349704) (lf 1826911) (lf 1826911)) (node (lf 3228009) (lf 882809985938522174) (lf 3228009) (lf 3228009))) (node (node (lf 4228112411) (lf 126459139489894) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 1130511268542185492) (lf 106115691389105) (lf 106115691389105)) (node (lf 199018987479114) (lf 8781397853597086302220) (lf 199018987479114) (lf 199018987479114)) (lf 109963243479112))) (node (node (node (lf 2483200005) (lf 109961632350236) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 136353670447162) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745161) (lf 138000118448170) (lf 57730333745161) (lf 57730333745161)) (node (lf 210015244632126) (lf 7010555464011580047382) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1187975) (lf 2031828) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 9371981929517390020684) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434569) (lf 6272523563778688778248) (lf 62127843434569) (lf 62127843434569)) (node (lf 3195179) (lf 909818391173873702) (lf 3195179) (lf 3195179))) (node (node (lf 10134634630) (lf 1035922479409578028) (lf 10134634630) (lf 10134634630)) (node (lf 105015911211163) (lf 16846274670) (lf 105015911211163) (lf 105015911211163)) (node (lf 9371954918371161129118) (lf 7305793433487435923464) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3383707) (lf 7453376426261984362564) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 116560715268150) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1130514567211335702) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574799) (lf 8191210129628363997196) (lf 69826572574799) (lf 69826572574799)) (lf 109960223064118))) (node (node (node (lf 1122439) (lf 1736884) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 9371846814931498893376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 1507408) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3285391) (lf 891795196571336726) (lf 3285391) (lf 3285391))) (node (node (lf 2214731789) (lf 2031844) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 1144046260975550576) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530389) (lf 6493929528659879837704) (lf 119311307530389) (lf 119311307530389)) (node (lf 3375425) (lf 891806191687614506) (lf 3375425) (lf 3375425))) (node (node (lf 120409073885339) (lf 125357211942976) (lf 120409073885339) (lf 120409073885339)) (node (lf 7084401006900703232156) (lf 137997836746760) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789635) (lf 666609716033650700) (lf 15369789635) (lf 15369789635)) (node (lf 13422878792) (lf 8781650087062056714310) (lf 13422878792) (lf 13422878792))) (node (node (lf 1008911880453079196) (lf 1144019866924613686) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 112713432342661) (lf 137999044706330) (lf 112713432342661) (lf 112713432342661)) (node (lf 1080995317645164718) (lf 8781325800401094754324) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 102263910383674)))) (node (node (node (node (lf 548875) (lf 123159530496096) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 139653278580790) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007083520195) (lf 1130496975964553252) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023651) (lf 7305703368091958116372) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 131953878499386) (lf 1400971) (lf 1400971)) (node (lf 103915460059277) (lf 1080969471202246720) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 1130525565414785092) (lf 112713566560397) (lf 112713566560397)) (node (lf 3293455) (lf 7305793443383040573466) (lf 3293455) (lf 3293455))) (node (node (lf 10134659219) (lf 8043645193033766928412) (lf 10134659219) (lf 10134659219)) (node (lf 837768498751226002) (lf 1080990369707851878) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1117015867454554312) (lf 828753600028393480) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3473755) (lf 999907981276201030) (lf 3473755) (lf 3473755))) (node (node (lf 103914654638229) (lf 16644735156) (lf 103914654638229) (lf 103914654638229)) (node (lf 864796144299262110) (lf 1130525561656688652) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805726941351) (lf 7305631306099873546252) (lf 135805726941351) (lf 135805726941351)) (lf 94567328563244))) (node (node (node (lf 1597579) (lf 1080990363735162982) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 9371810782835944980538) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 1130514568285077542) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712122552) (lf 6493992586751244533782) (lf 16712122552) (lf 16712122552))) (node (node (lf 7526974222789667537028) (lf 139651399532616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 8855473093253559795784) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 138003608223824) (lf 6375989319) (lf 6375989319)) (node (lf 3244321) (lf 891802891542118436) (lf 3244321) (lf 3244321))) (node (node (lf 117108525670533) (lf 7527109346167288709164) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622837) (lf 16845586458) (lf 16711622837) (lf 16711622837)) (node (lf 6376087631) (lf 882806691161735176) (lf 6376087631) (lf 6376087631)) (node (lf 3285391) (lf 891817185193279550) (lf 3285391) (lf 3285391))) (node (node (lf 6375858207) (lf 139653279023230) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 1130525562193559572) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175177901) (lf 7010555458514021908492) (lf 16175177901) (lf 16175177901)) (lf 123157383012448))) (node (node (node (lf 13221568645) (lf 10469851164) (lf 13221568645) (lf 13221568645)) (node (lf 101166882275492) (lf 981886980462428218) (lf 101166882275492) (lf 101166882275492)) (node (lf 119310502109321) (lf 1130534359763107882) (lf 119310502109321) (lf 119310502109321)) (node (lf 140204310257855) (lf 8781442895090918227990) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1302667) (lf 131956025983066) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 136354475966560) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192777) (lf 7305541231908302716936) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178801) (lf 7305703380186586021930) (lf 3178801) (lf 3178801))) (node (node (lf 50029725442067) (lf 1080958476085968940) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224218816401005428890) (lf 1130488177992351752) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018385) (lf 7453376393276635529224) (lf 53332690018385) (lf 53332690018385)) (node (lf 3539327) (lf 891820485338775620) (lf 3539327) (lf 3539327))) (node (node (lf 87046201075363972919820304) (lf 102261695397942) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161633475) (lf 1130534358420930582) (lf 14161633475) (lf 14161633475)) (node (lf 69826438291535) (lf 8781541968785162420236) (lf 69826438291535) (lf 69826438291535)) (lf 9329000502))) (node (node (node (lf 1122313) (lf 15436513382) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 1144030866470584384) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813212455107) (lf 138004682702958) (lf 113813212455107) (lf 113813212455107)) (node (lf 3482023) (lf 6125039693076896153626) (lf 3482023) (lf 3482023))) (node (node (lf 3288473609) (lf 16644882534) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 8855446081551400173658) (lf 12953460909) (lf 12953460909)) (node (lf 118761551708308) (lf 7453160220494521352200) (lf 118761551708308) (lf 118761551708308)) (node (lf 3547567) (lf 7453340386469849055280) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 981894682009878600) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956091) (lf 1130484879725854732) (lf 69823350956091) (lf 69823350956091)) (node (lf 1035953273856082082) (lf 6493929530858903093260) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 14630871130) (lf 8191327257303536304202) (lf 14630871130) (lf 14630871130))) (node (node (lf 2617548835) (lf 981896874993221686) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 1130534358689366042) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974385) (lf 6493947549655459119124) (lf 1974385) (lf 1974385)) (lf 1035933476740448320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035947770123173978) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 1144040757645852726) (lf 12148056197) (lf 12148056197)) (node (lf 8486430125394151096454) (lf 1130512369127571492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056403) (lf 101165002522644) (lf 2056403) (lf 2056403))) (node (node (lf 42334217805837) (lf 15302393920) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 1144050657679884352) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713499443340) (lf 1130525565549002822) (lf 112713499443340) (lf 112713499443340)) (node (lf 3162391) (lf 8191210140623480274976) (lf 3162391) (lf 3162391))) (node (node (lf 10403111059) (lf 8855473069064303984668) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 136355549839472) (lf 99517816152213) (lf 99517816152213)) (node (lf 190221820583962) (lf 8781397851398063046664) (lf 190221820583962) (lf 190221820583962)) (node (lf 3375457) (lf 999910180299456586) (lf 3375457) (lf 3375457))) (node (node (lf 846764701413228684) (lf 1080983769416859738) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1144019871287591070) (lf 1130488178797658132) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1108016365720846502) (lf 7010501415318493364236) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 981879286095626284))) (node (node (node (lf 7158066364012550996100) (lf 16644137066) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 8486403096093294919738) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874309) (lf 1130534359494672422) (lf 57729796874309) (lf 57729796874309)) (node (lf 2056411) (lf 6494001593950499291158) (lf 2056411) (lf 2056411))) (node (node (lf 647185) (lf 131955086458956) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 1144024264971468872) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 138003608305758) (lf 14966972619) (lf 14966972619)) (node (lf 3227941) (lf 8781415882289246978086) (lf 3227941) (lf 3227941))) (node (node (lf 954848892909928580) (lf 1116998272247398444) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 16845717546) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862875) (lf 1071957875511640072) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457393) (lf 8781541996272953114686) (lf 3457393) (lf 3457393))) (node (node (lf 14966595743) (lf 16644472938) (lf 14966595743) (lf 14966595743)) (node (lf 869299194036617376) (lf 1130493676490096662) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1080994217999302828) (lf 792710507210866700) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 12080734314))) (node (node (node (lf 11074183301) (lf 102266124582956) (lf 11074183301) (lf 11074183301)) (node (lf 101166882259080) (lf 1144039662160953402) (lf 101166882259080) (lf 101166882259080)) (node (lf 118760746303624) (lf 1130514568956166192) (lf 118760746303624) (lf 118760746303624)) (node (lf 1148555360443547838) (lf 999900282413105174) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1433735) (lf 126458870415456) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 126458065141862) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298454544) (lf 5682263782215928414216) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3309873) (lf 101166479114282) (lf 3309873) (lf 3309873))) (node (node (lf 85231410240267290920763402) (lf 1144050656337707052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107373) (lf 1130494775062216712) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457315872) (lf 8781541966586139164680) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 10470121500) (lf 972885278631592004) (lf 10470121500) (lf 10470121500))) (node (node (lf 123705863954589) (lf 900825483422728246) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713432342723) (lf 93468823470106) (lf 112713432342723) (lf 112713432342723)) (node (lf 140203907735783) (lf 5682272796012252938260) (lf 140203907735783) (lf 140203907735783)) (lf 864793387331960843))) (node (node (node (lf 1188989885118226438) (lf 17047126142) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 783720904639398026) (lf 981890278997311552) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8043708269824413548682) (lf 12751339582) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3227913) (lf 7305649328194964455450) (lf 3227913) (lf 3227913))) (node (node (lf 5436219409) (lf 17046683754) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607917) (lf 1144039664308437082) (lf 132504104607917) (lf 132504104607917)) (node (lf 6375923735) (lf 6125012661583527231496) (lf 6375923735) (lf 6375923735)) (node (lf 3293511) (lf 909831590682116158) (lf 3293511) (lf 3293511))) (node (node (lf 1286173) (lf 116561924227148) (lf 1286173) (lf 1286173)) (node (lf 69823216705583) (lf 1130491476795719692) (lf 69823216705583) (lf 69823216705583)) (node (lf 1062975421309026468) (lf 675616916899020812) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 15436144742) (lf 118754235842640) (lf 15436144742) (lf 15436144742))) (node (node (lf 11476967587) (lf 1144026463994478646) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167502018) (lf 1130500274231050272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454063665) (lf 8781343814799604269076) (lf 62129454063665) (lf 62129454063665)) (lf 136352327884864))))) (node (node (node (node (node (lf 155653) (lf 109960223342664) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 1035947767908483126) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167501956) (lf 1130512368859136032) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132507192107185) (lf 7305649324896429572116) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1138699) (lf 868406) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 125357211336768) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 130854635290686) (lf 1679437) (lf 1679437)) (node (lf 3244301) (lf 7010555466210603302938) (lf 3244301) (lf 3244301))) (node (node (lf 11879456905) (lf 136351522717724) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 1144034160576118874) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930389) (lf 7305631303900850290696) (lf 136904298930389) (lf 136904298930389)) (node (lf 3457357) (lf 1071961177267748926) (lf 3457357) (lf 3457357))) (node (node (lf 1279039888305635348) (lf 136353133527116) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691405487) (lf 1130500272888872972) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273252903) (lf 828747003226963980) (lf 57731273252903) (lf 57731273252903)) (lf 2031755))) (node (node (node (lf 1597573) (lf 1144034161180262490) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 7379562422871689527354) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 1130534359360454692) (lf 44535120453701) (lf 44535120453701)) (node (lf 1126035161941164210) (lf 81370840432660) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 81000834017453136196747268) (lf 14228717640) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709976289488486540) (lf 116561655185480) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465227) (lf 138002265931850) (lf 5436465227) (lf 5436465227)) (node (lf 3195163) (lf 8191327234213792120864) (lf 3195163) (lf 3195163))) (node (node (lf 1220629) (lf 116560313548844) (lf 1220629) (lf 1220629)) (node (lf 846777897163571348) (lf 9372026979807314968678) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1126021967331803290) (lf 7453250292487068925960) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3514795) (lf 122058139566174) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 1080987067951743072) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 1130500273425743892) (lf 175926223028256) (lf 175926223028256)) (node (lf 62129454243913) (lf 7305658327697637818380) (lf 62129454243913) (lf 62129454243913)) (lf 1144008871808172039))) (node (node (node (lf 4630585349) (lf 94568469331996) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 1117004870256787514) (lf 11879637129) (lf 11879637129)) (node (lf 57730333810761) (lf 1130511270018580522) (lf 57730333810761) (lf 57730333810761)) (node (lf 16779149500) (lf 7010528442413815775254) (lf 16779149500) (lf 16779149500))) (node (node (lf 647215) (lf 15436775526) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 1117015866581188684) (lf 12819243183) (lf 12819243183)) (node (lf 1071978770998051014) (lf 5903588682303826657288) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3309863) (lf 7453376409769309945894) (lf 3309863) (lf 3309863))) (node (node (lf 10256632915856606773254) (lf 136353670332460) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103916399648923) (lf 16845979722) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202699612319) (lf 7969849198544423469064) (lf 140202699612319) (lf 140202699612319)) (node (lf 3219847) (lf 8191327250706466537534) (lf 3219847) (lf 3219847))) (node (node (lf 14966579351) (lf 864793387331960886) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 1130507970141470742) (lf 13356277955) (lf 13356277955)) (node (lf 62129856929839) (lf 101164465651724) (lf 62129856929839) (lf 62129856929839)) (lf 102263909990454))) (node (node (node (lf 188423) (lf 139649520484396) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 1144016568390074426) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174300739) (lf 138001461477438) (lf 58829174300739) (lf 58829174300739)) (node (lf 3219847) (lf 882787995705966614) (lf 3219847) (lf 3219847))) (node (node (lf 7600842271574581133446) (lf 15436906598) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124835161333678096) (lf 16644735082) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569875) (lf 5682272789415183171592) (lf 14698569875) (lf 14698569875)) (node (lf 3244351) (lf 855777394668585002) (lf 3244351) (lf 3244351))) (node (node (lf 120407194837147) (lf 918839889180065856) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058221) (lf 108860778528776) (lf 12685058221) (lf 12685058221)) (node (lf 123709958062240) (lf 6272559594774731063308) (lf 123709958062240) (lf 123709958062240)) (node (lf 1138742) (lf 108858631127110) (lf 1138742) (lf 1138742))) (node (node (lf 123708011454609) (lf 1035933474257109046) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 1130511268944838682) (lf 125908377182403) (lf 125908377182403)) (node (lf 140203773452495) (lf 7453160227091591118868) (lf 140203773452495) (lf 140203773452495)) (lf 1008908580441292858)))) (node (node (node (node (lf 286727) (lf 981896878281670732) (lf 286727) (lf 286727)) (node (lf 1315075282931302404) (lf 15301689398) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6912794691) (lf 137999447556128) (lf 6912794691) (lf 6912794691)) (node (lf 16175186096) (lf 7305658332095684329492) (lf 16175186096) (lf 16175186096))) (node (node (lf 614411) (lf 119859250413626) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 1035933474525855808) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 13153992772) (lf 44535388872717) (lf 44535388872717)) (node (lf 3211535) (lf 101165405372442) (lf 3211535) (lf 3211535))) (node (node (lf 1543675923) (lf 7527109337371195686940) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1144039664711090272) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007636) (lf 7305649318299359805448) (lf 136354476007636) (lf 136354476007636)) (node (lf 3342673) (lf 107764488405060) (lf 3342673) (lf 3342673))) (node (node (lf 86322065875085) (lf 126458065748070) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200686117023) (lf 1130512367516958732) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407143526567) (lf 8781343810401557757964) (lf 131407143526567) (lf 131407143526567)) (lf 1008892087498440732))) (node (node (node (lf 1597575) (lf 16644866183) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 864793390150582330) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852103) (lf 1130507971215212582) (lf 48933703852103) (lf 48933703852103)) (node (lf 139654621749478) (lf 7010456384819777716246) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 112711552835717) (lf 13422641224) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 9371927884122838220872) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 1130534361910591562) (lf 5302214727) (lf 5302214727)) (node (lf 3473693) (lf 855774096133701668) (lf 3473693) (lf 3473693))) (node (node (lf 117108525670547) (lf 1144008871808253996) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 1144050660901109872) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338139) (lf 7453277314084833198088) (lf 6510338139) (lf 6510338139)) (node (lf 3391851) (lf 7969876249829001691198) (lf 3391851) (lf 3391851))) (node (node (lf 6375596059) (lf 15302295658) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389089) (lf 1130512368053829652) (lf 106115691389089) (lf 106115691389089)) (node (lf 199018987479082) (lf 6494019602851450667020) (lf 199018987479082) (lf 199018987479082)) (lf 112162266734668))) (node (node (node (lf 9463472261) (lf 14228357148) (lf 9463472261) (lf 9463472261)) (node (lf 12416491657) (lf 1144030866067931194) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125765) (lf 1130522265135022122) (lf 119310502125765) (lf 119310502125765)) (node (lf 210015244501054) (lf 7305703369191469744150) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 1302673) (lf 123159932829786) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 136353132920908) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 6493884492663606050824) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244331) (lf 8781559997477323096102) (lf 3244331) (lf 3244331))) (node (node (lf 10604437638) (lf 8855473077860397006892) (lf 10604437638) (lf 10604437638)) (node (lf 9224227824150620029098) (lf 1130480481410842632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1144037465621381278) (lf 882780299124572168) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408255) (lf 891820483728162884) (lf 3408255) (lf 3408255))) (node (node (lf 53330676293661) (lf 981886979388424246) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 137998776270870) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324327) (lf 855760901994168332) (lf 69826438324327) (lf 69826438324327)) (lf 112159514787894))) (node (node (node (lf 1237127) (lf 14631207002) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 8265060184905422045248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 16845832272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3293443) (lf 8781541974282720559126) (lf 3293443) (lf 3293443))) (node (node (lf 3288473613) (lf 17047519358) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 139654621462654) (lf 12953460911) (lf 12953460911)) (node (lf 117112149942421) (lf 7010438362724686807048) (lf 117112149942421) (lf 117112149942421)) (node (lf 3408193) (lf 8781541985277836836906) (lf 3408193) (lf 3408193))) (node (node (lf 120409073901723) (lf 136352328220736) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 1130525561388253192) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 8781316788803793485836) (lf 15369789603) (lf 15369789603)) (node (lf 13691347020) (lf 1071965570348154950) (lf 13691347020) (lf 13691347020))) (node (node (lf 1008911880453079184) (lf 918844280247222326) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377215173) (lf 1130522264061280282) (lf 125908377215173) (lf 125908377215173)) (node (lf 1144046262788145326) (lf 6051225691885624573972) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 1080966172666970119)))) (node (node (node (node (lf 286739) (lf 16644735111) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 126450951569462) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486189767) (lf 1130500274499485732) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023635) (lf 792714903646765076) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 16644522042) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 136352327614528) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871693) (lf 1130534361507938372) (lf 130305886871693) (lf 130305886871693)) (node (lf 3326223) (lf 7453376403172240179226) (lf 3326223) (lf 3326223))) (node (node (lf 10403094675) (lf 1116998271173656604) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 136354878750822) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 7010510420318724866056) (lf 1794139) (lf 1794139)) (node (lf 3490139) (lf 108864000032838) (lf 3490139) (lf 3490139))) (node (node (lf 103914654638221) (lf 139652205281406) (lf 103914654638221) (lf 103914654638221)) (node (lf 1144019871287689390) (lf 137998105378828) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 131407143297191) (lf 6125057699778824273932) (lf 131407143297191) (lf 131407143297191)) (lf 837764098019508268))) (node (node (node (lf 1335443) (lf 136354878021734) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 7527172404258653405242) (lf 11745419427) (lf 11745419427)) (node (lf 48933166964745) (lf 137999850012710) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905708208312) (lf 7305649325995941199894) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7527046280383705464964) (lf 14228750412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 9371981927318366765128) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 16845176912) (lf 7449731143) (lf 7449731143)) (node (lf 3277089) (lf 891802893152731172) (lf 3277089) (lf 3277089))) (node (node (lf 117110136348821) (lf 8043618180232095678508) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711688377) (lf 16845635616) (lf 16711688377) (lf 16711688377)) (node (lf 8523604059) (lf 891813890416492552) (lf 8523604059) (lf 8523604059)) (node (lf 3309935) (lf 7969885257028256448574) (lf 3309935) (lf 3309935))) (node (node (lf 10805829787) (lf 1080990366486626406) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305118384) (lf 1130534358286712852) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676941) (lf 7305703363693911605260) (lf 15906676941) (lf 15906676941)) (lf 123157383045216))) (node (node (node (lf 10000375941) (lf 131951865233436) (lf 10000375941) (lf 10000375941)) (node (lf 96768164659336) (lf 8855419042361449857082) (lf 96768164659336) (lf 96768164659336)) (node (lf 972888033719779464) (lf 138001058758704) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203773386943) (lf 855785094336987158) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1433739) (lf 16644784218) (lf 1433739) (lf 1433739)) (node (lf 8781505959783715651750) (lf 15302557802) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 7453115184498247565320) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211569) (lf 855785095679164458) (lf 3211569) (lf 3211569))) (node (node (lf 50031738724379) (lf 136350985437228) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 1130491476527284232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332689952801) (lf 891787498379329544) (lf 53332689952801) (lf 53332689952801)) (node (lf 1105931) (lf 972885277557784644) (lf 1105931) (lf 1105931))) (node (node (lf 10625756967207516225552) (lf 1080966172666970166) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 1130491477735243802) (lf 15235375299) (lf 15235375299)) (node (lf 110620845065368920025317422) (lf 76972793921548) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 16644137014))) (node (node (node (lf 1188959098322862084) (lf 1474666) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102815948431523) (lf 8265123235300205346880) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416455883) (lf 1130511271360757822) (lf 120410416455883) (lf 120410416455883)) (node (lf 3383707) (lf 6272613645666841002010) (lf 3383707) (lf 3383707))) (node (node (lf 5435957257) (lf 139653412798566) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 1117015867520712794) (lf 11879686289) (lf 11879686289)) (node (lf 117112082825364) (lf 675614716265152520) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162439) (lf 891809488611885104) (lf 3162439) (lf 3162439))) (node (node (lf 8043618172539944263818) (lf 109963243241544) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356211759) (lf 1130485979237498892) (lf 35738356211759) (lf 35738356211759)) (node (lf 129757741859012) (lf 828744804203675660) (lf 129757741859012) (lf 129757741859012)) (node (lf 15033491552) (lf 8781650089261079969866) (lf 15033491552) (lf 15033491552))) (node (node (lf 2885984291) (lf 1035940071326974006) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 1130493677161185312) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856913489) (lf 7010456383720266088468) (lf 62129856913489) (lf 62129856913489)) (lf 105560230330375)))) (node (node (node (node (lf 1106053) (lf 1035947767908483083) (lf 1106053) (lf 1106053)) (node (lf 15369412773) (lf 131948912394294) (lf 15369412773) (lf 15369412773)) (node (lf 1035937878814244998) (lf 1130514568150859812) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056371) (lf 1071957876316946452) (lf 2056371) (lf 2056371))) (node (node (lf 80999653353768227677749252) (lf 12885770304) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 8043699260418551283784) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756131049612) (lf 13288407110) (lf 129756131049612) (lf 129756131049612)) (node (lf 3227927) (lf 7305793446681575456800) (lf 3227927) (lf 3227927))) (node (node (lf 12013723795) (lf 9371981903129110954012) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 139654621593726) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610245066955) (lf 6494019600652427411464) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408225) (lf 111063023288394) (lf 3408225) (lf 3408225))) (node (node (lf 846763051944411276) (lf 136354073051226) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1144019321196232862) (lf 1130491477332590612) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1071983720075411622) (lf 7453223273088327909388) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1008900883591462956))) (node (node (node (lf 1089541) (lf 139647305891946) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 9371846811632964010042) (lf 11879637157) (lf 11879637157)) (node (lf 44535120437257) (lf 1130500274902138922) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056379) (lf 7305658333195195957270) (lf 2056379) (lf 2056379))) (node (node (lf 385035) (lf 16644669516) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 9372026963314640552008) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 1130534363252768862) (lf 16040714443) (lf 16040714443)) (node (lf 3162407) (lf 855785095410728998) (lf 3162407) (lf 3162407))) (node (node (lf 954862087049461892) (lf 1117002670293975084) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 172627486793770) (lf 16845766704) (lf 172627486793770) (lf 172627486793770)) (node (lf 123710025195679) (lf 7231979435594699227144) (lf 123710025195679) (lf 123710025195679)) (node (lf 3482023) (lf 972881979022901310) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 139650057355370) (lf 10671579287) (lf 10671579287)) (node (lf 869298094524989600) (lf 1130494776001740822) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1957999) (lf 8781442889593360089100) (lf 1957999) (lf 1957999)) (lf 16644472967))) (node (node (node (lf 13221666949) (lf 119858310889516) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1035930175990972474) (lf 1400875) (lf 1400875)) (node (lf 118760746287240) (lf 138000521101360) (lf 118760746287240) (lf 118760746287240)) (node (lf 1148555359906676926) (lf 101165136936982) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1695879) (lf 15033253984) (lf 1695879) (lf 1695879)) (node (lf 62125695672337) (lf 1080990368634110054) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698586323) (lf 6124985639985762959368) (lf 14698586323) (lf 14698586323)) (node (lf 3326257) (lf 7305766430581369323562) (lf 3326257) (lf 3326257))) (node (node (lf 85232590831888008332066826) (lf 112162266251318) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107357) (lf 1130496974085505032) (lf 12685107357) (lf 12685107357)) (node (lf 123710025179297) (lf 972852292208951304) (lf 123710025179297) (lf 123710025179297)) (node (lf 11543830572) (lf 909835983359918150) (lf 11543830572) (lf 11543830572))) (node (node (lf 123708011454623) (lf 918839882200645686) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853827) (lf 1130496975293464602) (lf 117111478853827) (lf 117111478853827)) (node (lf 132507192058063) (lf 6124994653782087483412) (lf 132507192058063) (lf 132507192058063)) (lf 864793392365174842))) (node (node (node (lf 9731907717) (lf 12482723894) (lf 9731907717) (lf 9731907717)) (node (lf 837765199746654346) (lf 8855419045659984740416) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 927853687049044106) (lf 138001460625470) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3260681) (lf 7010510430214329516058) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 16644964464) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 1035947768177016922) (lf 132503030833297) (lf 132503030833297)) (node (lf 188022797303878) (lf 6272586614173472079880) (lf 188022797303878) (lf 188022797303878)) (node (lf 3342663) (lf 104465953325118) (lf 3342663) (lf 3342663))) (node (node (lf 18143888236565) (lf 1008918478797406284) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705567) (lf 1130493675819008012) (lf 69823216705567) (lf 69823216705567)) (node (lf 129757741613220) (lf 8781325796003048243212) (lf 129757741613220) (lf 129757741613220)) (node (lf 15435874315) (lf 122052770775120) (lf 15435874315) (lf 15435874315))) (node (node (lf 12013838499) (lf 16644735030) (lf 12013838499) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 138001058627616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1657386792662138960) (lf 6272613642368306118676) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1144019866924613643))))) (node (node (node (node (node (lf 286725) (lf 136352864723016) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 1144034160575987766) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1130514567882424352) (lf 1630279) (lf 1630279)) (node (lf 16175186156) (lf 738671708118220820) (lf 16175186156) (lf 16175186156))) (node (node (lf 106507) (lf 2031670) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 1080989267780304960) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 1130534361105285182) (lf 44535388921925) (lf 44535388921925)) (node (lf 3260685) (lf 855785094605422618) (lf 3260685) (lf 3260685))) (node (node (lf 11879587985) (lf 918820090991263772) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827497320592) (lf 9372026973210245202010) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136903762026697) (lf 6125057697579801018376) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178833) (lf 891820490707484740) (lf 3178833) (lf 3178833))) (node (node (lf 88521223397525) (lf 119860995981402) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405471) (lf 138001058463756) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029808136231) (lf 7010456379322219577356) (lf 61029808136231) (lf 61029808136231)) (lf 17046757502))) (node (node (node (lf 1138823) (lf 1144034161448697946) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 954868686601584698) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 1130496976098770982) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114800375) (lf 1071938082557263892) (lf 17114800375) (lf 17114800375))) (node (node (lf 112710479126669) (lf 123158724870216) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 1080980472224153672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465223) (lf 122059347443786) (lf 5436465223) (lf 5436465223)) (node (lf 3244315) (lf 747687703466000420) (lf 3244315) (lf 3244315))) (node (node (lf 1243008891726479364) (lf 125356406571052) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 828761849185206420) (lf 1144050660230021222) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1126020317460381850) (lf 828759097586614280) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3359079) (lf 1071978769453793374) (lf 3359079) (lf 3359079))) (node (node (lf 4228128799) (lf 136354475704416) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421881) (lf 138001058529300) (lf 106115691421881) (lf 106115691421881)) (node (lf 197919610052710) (lf 747674509326467084) (lf 197919610052710) (lf 197919610052710)) (lf 1144008872681259052))) (node (node (node (lf 1409392645) (lf 10469425180) (lf 1409392645) (lf 1409392645)) (node (lf 12416508041) (lf 9371864826031473524794) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852041) (lf 1130512369530224682) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438225983) (lf 7305676347593705472022) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 81605370723245044590002182) (lf 1736810) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 136354744336460) (lf 16040468655) (lf 16040468655)) (node (lf 44535523156041) (lf 6051162634893771505672) (lf 44535523156041) (lf 44535523156041)) (node (lf 3326247) (lf 891803991053746214) (lf 3326247) (lf 3326247))) (node (node (lf 86871553228934) (lf 981879283881033772) (lf 86871553228934) (lf 86871553228934)) (node (lf 103916399583387) (lf 2056272) (lf 103916399583387) (lf 103916399583387)) (node (lf 1144037465621479630) (lf 8191210127429340741640) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3416479) (lf 8781650082664010203198) (lf 3416479) (lf 3416479))) (node (node (lf 14966841503) (lf 900822184887795766) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1130511268676403222) (lf 13624713411) (lf 13624713411)) (node (lf 69826572574823) (lf 101164465848332) (lf 69826572574823) (lf 69826572574823)) (lf 105557411676171))) (node (node (node (lf 319495) (lf 13423247432) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 9372026955618059157562) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 138001998348358) (lf 58829979639883) (lf 58829979639883)) (node (lf 3227907) (lf 882787997316579350) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 1867882) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 139652204839018) (lf 11879702701) (lf 11879702701)) (node (lf 981901281160872082) (lf 6124994647185017716744) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3277119) (lf 8781505956480817807402) (lf 3277119) (lf 3277119))) (node (node (lf 102814874558611) (lf 116561118920768) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685058205) (lf 1130512367248523272) (lf 12685058205) (lf 12685058205)) (node (lf 15101264032) (lf 6493920523659648335884) (lf 15101264032) (lf 15101264032)) (node (lf 12483387450) (lf 972886378143219782) (lf 12483387450) (lf 12483387450))) (node (node (lf 864779649745649808) (lf 105560230330422) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747322053) (lf 1130512368456482842) (lf 117111747322053) (lf 117111747322053)) (node (lf 1144046262788341966) (lf 675621313334919188) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 1035930178205564986)))) (node (node (node (node (lf 548871) (lf 136353133191244) (lf 548871) (lf 548871)) (node (lf 12148056227) (lf 131956697071670) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 1130534359092019232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175169712) (lf 8781397857995132813332) (lf 16175169712) (lf 16175169712))) (node (node (lf 1155211) (lf 15302344762) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 8855473088855513284672) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104516) (lf 138001863278660) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3244303) (lf 7305766421785276301338) (lf 3244303) (lf 3244303))) (node (node (lf 1812111379) (lf 8043618171436002656284) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 9372026976508780085344) (lf 12550824099) (lf 12550824099)) (node (lf 136354006204616) (lf 6272640657369000624136) (lf 136354006204616) (lf 136354006204616)) (node (lf 3424599) (lf 1071964475802632260) (lf 3424599) (lf 3424599))) (node (node (lf 103914386186381) (lf 14228553834) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200551866543) (lf 1130514566540247052) (lf 140200551866543) (lf 140200551866543)) (node (lf 127008828350631) (lf 6272613637970259607564) (lf 127008828350631) (lf 127008828350631)) (lf 136349911965724))) (node (node (node (lf 1204363) (lf 16644866187) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 8855301948771138011194) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874311) (lf 1130511269750145062) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905775325369) (lf 7305604289999667413014) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112711552966797) (lf 131954818023496) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 136354744303688) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 138003205521488) (lf 6375989323) (lf 6375989323)) (node (lf 3178785) (lf 7305793448880598712356) (lf 3178785) (lf 3178785))) (node (node (lf 117110136283283) (lf 7084387488397454164012) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 16845471756) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 792708306576998408) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457387) (lf 8191237178713918963774) (lf 3457387) (lf 3457387))) (node (node (lf 4228112407) (lf 131956697628784) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 1130514567077117972) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175177957) (lf 828755799320117260) (lf 16175177957) (lf 16175177957)) (lf 14228553863))) (node (node (node (lf 10000343173) (lf 15302098972) (lf 10000343173) (lf 10000343173)) (node (lf 12416589961) (lf 8265123232001670463546) (lf 12416589961) (lf 12416589961)) (node (lf 110514274869385) (lf 1130525563669954602) (lf 110514274869385) (lf 110514274869385)) (node (lf 1720444884026638398) (lf 792716003158392854) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1433745) (lf 15302606938) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 9372026965513663807564) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418185) (lf 828739306377019400) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260715) (lf 8191327237512327004198) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 1117019162968637484) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1130484879457419272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144036915530023070) (lf 7969876220142187741192) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3473791) (lf 7969885260326791331908) (lf 3473791) (lf 3473791))) (node (node (lf 10625612834976808796176) (lf 125356808290358) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161600707) (lf 1130525562327777302) (lf 14161600707) (lf 14161600707)) (node (lf 61030076833871) (lf 891789697402585100) (lf 61030076833871) (lf 61030076833871)) (lf 119856096297014))) (node (node (node (lf 1368199) (lf 15033860192) (lf 1368199) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 1026932878112030784) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 138003608961118) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3318163) (lf 82470352060438) (lf 3318163) (lf 3318163))) (node (node (lf 5435957261) (lf 15435907174) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 1026943874973302874) (lf 16174686383) (lf 16174686383)) (node (lf 119311307415701) (lf 7231799291609604079624) (lf 119311307415701) (lf 119311307415701)) (node (lf 3473729) (lf 855785096081817648) (lf 3473729) (lf 3473729))) (node (node (lf 120409073868947) (lf 918844287226576968) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 137997836943368) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 5682272791614206427148) (lf 15504007363) (lf 15504007363)) (node (lf 1736839) (lf 972888576092667978) (lf 1736839) (lf 1736839))) (node (node (lf 1008911880453062800) (lf 136352864206902) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 117111478853765) (lf 1130525562596212762) (lf 117111478853765) (lf 117111478853765)) (node (lf 9372026984762097385646) (lf 6125012668180596998164) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 136351925231674)))) (node (node (node (node (lf 548883) (lf 16644735115) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 1080990361923141686) (lf 12148121765) (lf 12148121765)) (node (lf 127007486173379) (lf 138001058660388) (lf 127007486173379) (lf 127007486173379)) (node (lf 2023603) (lf 792714905257377812) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 139650460008506) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1144019866924957760) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1130514570432561222) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195157) (lf 891797393983979546) (lf 3195157) (lf 3195157))) (node (node (lf 12013707411) (lf 9371927859933582409756) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 1144040764491153510) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909840411) (lf 7305658325498614562824) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277151) (lf 1071965575314260038) (lf 3277151) (lf 3277151))) (node (node (lf 720662262378037388) (lf 1008926175378800730) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1144019871287689374) (lf 1130534357749841932) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 135805189808295) (lf 6272631652368769122316) (lf 135805189808295) (lf 135805189808295)) (lf 864785695783780396))) (node (node (node (lf 1597587) (lf 1144040757645852683) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 8043681238323460374586) (lf 15503515811) (lf 15503515811)) (node (lf 57729259986953) (lf 1130525563401519142) (lf 57729259986953) (lf 57729259986953)) (node (lf 16711876792) (lf 738672807629848598) (lf 16711876792) (lf 16711876792))) (node (node (lf 7527046286980976582794) (lf 123158993305676) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 1080973869248757832) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 138004682096720) (lf 7449862223) (lf 7449862223)) (node (lf 3293473) (lf 8191327236412815376420) (lf 3293473) (lf 3293473))) (node (node (lf 117110136283269) (lf 9371783753541599313964) (lf 117110136283269) (lf 117110136283269)) (node (lf 136352328261812) (lf 16845668388) (lf 136352328261812) (lf 136352328261812)) (node (lf 105785658228184424664121374) (lf 101164197216264) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342703) (lf 8191246185913173721150) (lf 3342703) (lf 3342703))) (node (node (lf 10805829783) (lf 136354878357606) (lf 10805829783) (lf 10805829783)) (node (lf 869299194305118368) (lf 1130488178931875862) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676909) (lf 7453277316283856453644) (lf 15906676909) (lf 15906676909)) (lf 126455917895782))) (node (node (node (lf 11074117765) (lf 16644276252) (lf 11074117765) (lf 11074117765)) (node (lf 101166211170440) (lf 9371927876426256826426) (lf 101166211170440) (lf 101166211170440)) (node (lf 110514207752328) (lf 1130507971886301232) (lf 110514207752328) (lf 110514207752328)) (node (lf 1148555360443678942) (lf 891813891356016662) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1695883) (lf 139652607492186) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 131956697890928) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 630578719991365640) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3244337) (lf 891813892698193962) (lf 3244337) (lf 3244337))) (node (node (lf 50031738740763) (lf 1144008871808679980) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559227) (lf 1130493675550572552) (lf 12953559227) (lf 12953559227)) (node (lf 53332287299617) (lf 7969885227341442498568) (lf 53332287299617) (lf 53332287299617)) (node (lf 16644136967) (lf 999906875724660804) (lf 16644136967) (lf 16644136967))) (node (node (lf 10625756967207516209168) (lf 136351924568118) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8338874188302428700867) (lf 1130493676758532122) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 110621361578709332567638062) (lf 1071933684510752780) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 139646432886795))) (node (node (node (lf 9740205138888510980100) (lf 16107602032) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082649251) (lf 1026940574693539904) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 1130512370872401982) (lf 120410282221763) (lf 120410282221763)) (node (lf 3178761) (lf 7010483408616565243930) (lf 3178761) (lf 3178761))) (node (node (lf 3288604689) (lf 16107044970) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 9371954915616207143002) (lf 16174686381) (lf 16174686381)) (node (lf 118761551593620) (lf 675614717875765256) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211591) (lf 891809490222497840) (lf 3211591) (lf 3211591))) (node (node (lf 8043618171440365453450) (lf 1080973873812209736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823350956087) (lf 1130488178260787212) (lf 69823350956087) (lf 69823350956087)) (node (lf 129757741858980) (lf 7305586270103599759372) (lf 129757741858980) (lf 129757741858980)) (node (lf 15033524320) (lf 1071967769371410506) (lf 15033524320) (lf 15033524320))) (node (node (lf 2886000675) (lf 112157300195382) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 1130494776672829472) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856913457) (lf 7305604288900155785236) (lf 62129856913457) (lf 62129856913457)) (lf 105562445267008)))) (node (node (node (node (lf 1138821) (lf 119856096428122) (lf 1138821) (lf 1138821)) (node (lf 15369281669) (lf 139646433312822) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177416278150) (lf 137999715794980) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1859795) (lf 891794095449096212) (lf 1859795) (lf 1859795))) (node (node (lf 81000833945388945089052676) (lf 16644571200) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 1117004871196311624) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 138001997692998) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3277079) (lf 882793493264105504) (lf 3277079) (lf 3277079))) (node (node (lf 12013756563) (lf 1144000075715657756) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 1080990361923174502) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245001371) (lf 828755799051681800) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440993) (lf 122058139484240) (lf 3440993) (lf 3440993))) (node (node (lf 846764701413179532) (lf 1144034164200161370) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1581121) (lf 1130493676355878932) (lf 1581121) (lf 1581121)) (node (lf 1108012517094375590) (lf 738667310071709708) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1035922481624170540))) (node (node (node (lf 872488965) (lf 136355549110384) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 8043699252721969889338) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745221) (lf 138001058709546) (lf 57730333745221) (lf 57730333745221)) (node (lf 2056429) (lf 747680008495218710) (lf 2056429) (lf 2056429))) (node (node (lf 647175) (lf 14631469146) (lf 647175) (lf 647175)) (node (lf 7449600047) (lf 125358554316876) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 138004682096744) (lf 14966972615) (lf 14966972615)) (node (lf 3211559) (lf 999900283486847014) (lf 3211559) (lf 3211559))) (node (node (lf 954862087519248516) (lf 8855355984270085161004) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 172627486793754) (lf 2056376) (lf 172627486793754) (lf 172627486793754)) (node (lf 140202833862863) (lf 7305766411889671651336) (lf 140202833862863) (lf 140202833862863)) (node (lf 3252619) (lf 999903577189777470) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 136355549446256) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 1130496975025029142) (lf 1597507) (lf 1597507)) (node (lf 62129856929895) (lf 855785093665898508) (lf 62129856929895) (lf 62129856929895)) (lf 16644472971))) (node (node (node (lf 13221798021) (lf 123156845821996) (lf 13221798021) (lf 13221798021)) (node (lf 32438747504683) (lf 8855473085556978401338) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 1130525564072607792) (lf 1663051) (lf 1663051)) (node (lf 3162371) (lf 1071957876451164182) (lf 3162371) (lf 3162371))) (node (node (lf 1433759) (lf 131956428636256) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 136354878619750) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 7305577260705321746440) (lf 14295916739) (lf 14295916739)) (node (lf 3359035) (lf 7453340383171314171946) (lf 3359035) (lf 3359035))) (node (node (lf 85232590957989897477251082) (lf 119858847760438) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559221) (lf 1130500272620437512) (lf 12953559221) (lf 12953559221)) (node (lf 15101313240) (lf 74773770665992) (lf 15101313240) (lf 15101313240)) (node (lf 11543863340) (lf 8781560015069509140550) (lf 11543863340) (lf 11543863340))) (node (node (lf 106113677893777) (lf 116561117970486) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571876035) (lf 1130500273828397082) (lf 125907571876035) (lf 125907571876035)) (node (lf 132507192058031) (lf 6272568606372032331796) (lf 132507192058031) (lf 132507192058031)) (lf 918836587893719098))) (node (node (node (lf 13490004101) (lf 12885426230) (lf 13490004101) (lf 13490004101)) (node (lf 837764100167843978) (lf 9371927879724791709760) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981897982156300426) (lf 122058542137406) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3293449) (lf 7305658335394219212826) (lf 3293449) (lf 3293449))) (node (node (lf 10805715085) (lf 139654083887216) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 8855473103149164445786) (lf 12953460881) (lf 12953460881)) (node (lf 1777753) (lf 6493947543058389352456) (lf 1777753) (lf 1777753)) (node (lf 3195211) (lf 972881985465417790) (lf 3195211) (lf 3195211))) (node (node (lf 18143888236557) (lf 125358017249356) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 1130494775330652172) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 6125012663782550487052) (lf 1892455) (lf 1892455)) (node (lf 15436177510) (lf 999917871512141912) (lf 15436177510) (lf 15436177510))) (node (node (lf 15235063971) (lf 139652204838966) (lf 15235063971) (lf 15235063971)) (node (lf 8412634141899923931268) (lf 104464342564896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1657386792662138928) (lf 7010483405318030360596) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1144019867797536832))))) (node (node (node (node (node (lf 548869) (lf 136352864755784) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 1144037459110920246) (lf 15235113123) (lf 15235113123)) (node (lf 5302198343) (lf 137999447359520) (lf 5302198343) (lf 5302198343)) (node (lf 132507124990128) (lf 8781388850795878055956) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 221195) (lf 17046683702) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 136354744238144) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1130512371275055172) (lf 44535388921869) (lf 44535388921869)) (node (lf 3293453) (lf 909828290133966874) (lf 3293453) (lf 3293453))) (node (node (lf 792721505079361672) (lf 1035913683047727132) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550840499) (lf 1144050659424714842) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930377) (lf 6272631650169745866760) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211601) (lf 909834889216999492) (lf 3211601) (lf 3211601))) (node (node (lf 88521223397517) (lf 123159530864736) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117051) (lf 1130507969470382092) (lf 140200686117051) (lf 140200686117051)) (node (lf 1612349146718330950) (lf 7305604284502109274124) (lf 1612349146718330950) (lf 1612349146718330950)) (lf 17046790270))) (node (node (node (lf 1204359) (lf 136354475335776) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 8043645209526441345082) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 1130500274633703462) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712130791) (lf 5903651740395191353366) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552868493) (lf 15302459464) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 1144030867007455304) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376005711) (lf 1130525565817438282) (lf 6376005711) (lf 6376005711)) (node (lf 3277083) (lf 7010528450110397169700) (lf 3277083) (lf 3277083))) (node (node (lf 1243008891726479364) (lf 981879282806997036) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 846776247694688404) (lf 136355548889194) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9224371956382669815962) (lf 7010555456314998652936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408231) (lf 7305793463174249873470) (lf 3408231) (lf 3408231))) (node (node (lf 2080595991) (lf 1144037462735044704) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421873) (lf 1130507970007253012) (lf 106115691421873) (lf 106115691421873)) (node (lf 61030076604459) (lf 747674510937079820) (lf 61030076604459) (lf 61030076604459)) (lf 105565197000768))) (node (node (node (lf 2483134469) (lf 102265050841116) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 125358554169402) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874249) (lf 1130514568553513002) (lf 57729796874249) (lf 57729796874249)) (node (lf 210015244632158) (lf 828759098526138390) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 1187979) (lf 16107864176) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 8855473095452583051340) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 6124949611188743929864) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162411) (lf 891803992664358950) (lf 3162411) (lf 3162411))) (node (node (lf 86871553228934) (lf 1117012565898772524) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911276699) (lf 16846143582) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621479582) (lf 8781505937789120135176) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3359103) (lf 1071961172301643838) (lf 3359103) (lf 3359103))) (node (node (lf 8191210140627843104918) (lf 918836583665713206) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 1130512368188047382) (lf 14161584323) (lf 14161584323)) (node (lf 62129856897103) (lf 7305766414088694906892) (lf 62129856897103) (lf 62129856897103)) (lf 105562444922934))) (node (node (node (lf 581639) (lf 13691682892) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 1144050657277231162) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979607107) (lf 138002266783818) (lf 58829979607107) (lf 58829979607107)) (node (lf 3252619) (lf 891795194960723990) (lf 3252619) (lf 3252619))) (node (node (lf 1140957193) (lf 16107995248) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 136355549708400) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530437) (lf 6272568599774962565128) (lf 119311307530437) (lf 119311307530437)) (node (lf 3350935) (lf 891806190077001770) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 981890283963367488) (lf 120407060603027) (lf 120407060603027)) (node (lf 12684992669) (lf 1130514566271811592) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 7010429357724455305228) (lf 15504023779) (lf 15504023779)) (node (lf 12886007872) (lf 999907975907491910) (lf 12886007872) (lf 12886007872))) (node (node (lf 1008894837821505680) (lf 136352327270454) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840344261) (lf 1130514567479771162) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144046262788341934) (lf 675621314945531924) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 102261695397895)))) (node (node (node (node (lf 286731) (lf 1144026464867303500) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 16644866102) (lf 15369281699) (lf 15369281699)) (node (lf 113812943986883) (lf 1130494776941264932) (lf 113812943986883) (lf 113812943986883)) (node (lf 2056439) (lf 828759098391920660) (lf 2056439) (lf 2056439))) (node (node (lf 1269899) (lf 12483117114) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 1117019164310814784) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 1130522266879852612) (lf 130305886871749) (lf 130305886871749)) (node (lf 3260687) (lf 8191210137324945391642) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 1116994972638724124) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1144050659827368032) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007624) (lf 6494001586253917896712) (lf 136354476007624) (lf 136354476007624)) (node (lf 3391835) (lf 108863999836230) (lf 3391835) (lf 3391835))) (node (node (lf 88521223348365) (lf 131955623886960) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200551866527) (lf 137998105182220) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805726941383) (lf 7010483400919983849484) (lf 135805726941383) (lf 135805726941383)) (lf 98967590363180))) (node (node (node (lf 1335435) (lf 126453166194790) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109417990) (lf 1116998273186922554) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453641) (lf 1130512369261789222) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712122584) (lf 8191048005539336503318) (lf 16712122584) (lf 16712122584))) (node (node (lf 6346382602072256233604) (lf 16644636744) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 1035937872572366920) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 14898937936) (lf 7449731147) (lf 7449731147)) (node (lf 3211553) (lf 882795692287361060) (lf 3211553) (lf 3211553))) (node (node (lf 99516339626117) (lf 7379535393577343860780) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184565) (lf 16845553686) (lf 136902151184565) (lf 136902151184565)) (node (lf 8523620447) (lf 855785093397463048) (lf 8523620447) (lf 8523620447)) (node (lf 3244399) (lf 882809987549134910) (lf 3244399) (lf 3244399))) (node (node (lf 6375596055) (lf 16644866228) (lf 6375596055) (lf 6375596055)) (node (lf 106115557105825) (lf 137998642053140) (lf 106115557105825) (lf 106115557105825)) (node (lf 16175177933) (lf 7010528436916257636364) (lf 16175177933) (lf 16175177933)) (lf 119858848129114))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (node (lf 828759099600830600) (lf 8486484160886587736122) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 119310502125705) (lf 138000118644778) (lf 119310502125705) (lf 119310502125705)) (node (lf 140204310388959) (lf 792716004769005590) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1695889) (lf 14630600794) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 125359359688800) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 7010393326728413020168) (lf 62128917192781) (lf 62128917192781)) (node (lf 3309867) (lf 7010555475006696325162) (lf 3309867) (lf 3309867))) (node (node (lf 32437539397651) (lf 9371981911925203976236) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150619963546) (lf 1130485978969063432) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 882780300735184904) (lf 1843297) (lf 1843297)) (node (lf 3506559) (lf 8191246189211708604484) (lf 3506559) (lf 3506559))) (node (node (lf 10625756950164884652048) (lf 1035930175722176566) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235342531) (lf 137998776467478) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324303) (lf 891789699013197836) (lf 69826438324303) (lf 69826438324303)) (lf 126453166161974))) (node (node (node (lf 1630343) (lf 1867956) (lf 1630343) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 1117004870659440704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 16845832296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3350935) (lf 8191327228716233981974) (lf 3350935) (lf 3350935))) (node (node (lf 2214731785) (lf 131956831289446) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607919) (lf 1008926170412744794) (lf 132504104607919) (lf 132504104607919)) (node (lf 118761551708356) (lf 7305586267904576503816) (lf 118761551708356) (lf 118761551708356)) (node (lf 3522881) (lf 7305766433879904206896) (lf 3522881) (lf 3522881))) (node (node (lf 6862900449933387776138) (lf 116561655791688) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244527) (lf 1130534357481406472) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 6051207673089068548108) (lf 15504007331) (lf 15504007331)) (node (lf 14630838362) (lf 999910174259544138) (lf 14630838362) (lf 14630838362))) (node (node (lf 1335331) (lf 1144024264971190326) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 137999044902938) (lf 125907571875973) (lf 125907571875973)) (node (lf 1144045712428351662) (lf 6272586620770541846548) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1144016569262653498)))) (node (node (node (node (lf 548899) (lf 1008926172627337306) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 136354877718582) (lf 15369347237) (lf 15369347237)) (node (lf 927851487757353094) (lf 1130507971080994852) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056419) (lf 8781442893991406600212) (lf 2056419) (lf 2056419))) (node (node (lf 42333143932933) (lf 109964048269376) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577765) (lf 9372026958916594040896) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131049668) (lf 138001997496390) (lf 129756131049668) (lf 129756131049668)) (node (lf 3227925) (lf 855785095008075808) (lf 3227925) (lf 3227925))) (node (node (lf 14161191059) (lf 1035913683316555804) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995749) (lf 16644866154) (lf 103915996995749) (lf 103915996995749)) (node (lf 190221820584010) (lf 7453232278088559411208) (lf 190221820584010) (lf 190221820584010)) (node (lf 3318163) (lf 111063023091786) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228692) (lf 119858847891546) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9371810785588751483038) (lf 1130485979774369812) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1108016365720846534) (lf 6493992581253686394892) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 981879282806915079))) (node (node (node (lf 1597603) (lf 1144040758518464614) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 1026930678686089274) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852101) (lf 137999850209318) (lf 48933703852101) (lf 48933703852101)) (node (lf 2089211) (lf 8781388851895389683734) (lf 2089211) (lf 2089211))) (node (node (lf 7527046286980775231620) (lf 15302492236) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 136352864485448) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 1130525566756962392) (lf 13893198023) (lf 13893198023)) (node (lf 3178789) (lf 7305676356389798494246) (lf 3178789) (lf 3178789))) (node (node (lf 810733704834072708) (lf 8043645201829859950636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 16845684774) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 101164197412872) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375473) (lf 891817186803892286) (lf 3375473) (lf 3375473))) (node (node (lf 12819112095) (lf 131953475846250) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305052832) (lf 1130491477466808342) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15906480301) (lf 792710505600253964) (lf 15906480301) (lf 15906480301)) (lf 12080701546))) (node (node (node (lf 13221601413) (lf 11543167020) (lf 13221601413) (lf 13221601413)) (node (lf 101166882275464) (lf 9371954898024021098554) (lf 101166882275464) (lf 101166882275464)) (node (lf 972888033719779464) (lf 1130512369932877872) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1148555360443678910) (lf 101165136740374) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1302663) (lf 15302656096) (lf 1302663) (lf 1302663)) (node (lf 35737416622125) (lf 16644866260) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461298487312) (lf 5534689829625983565832) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3260721) (lf 999900283755282474) (lf 3260721) (lf 3260721))) (node (node (lf 50031738707987) (lf 9372026947921477763116) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107381) (lf 91268592222216) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401457315920) (lf 891787499989942280) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 10470088732) (lf 107759119499332) (lf 10470088732) (lf 10470088732))) (node (node (lf 106113677910173) (lf 1144016568389681206) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 1130494776270176282) (lf 1613893) (lf 1613893)) (node (lf 110621361578709332299202606) (lf 1071933684510949388) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 139647305891894))) (node (node (node (lf 9740205138888510980100) (lf 2031796) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 8486484164185122619456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416439491) (lf 1130514569895690302) (lf 120410416439491) (lf 120410416439491)) (node (lf 3211529) (lf 7305631313796454940698) (lf 3211529) (lf 3211529))) (node (node (lf 5436088337) (lf 2031722) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 1080989269525135450) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973270551) (lf 5903651732698609958920) (lf 5973270551) (lf 5973270551)) (node (lf 3227975) (lf 891817192172601406) (lf 3227975) (lf 3227975))) (node (node (lf 8043618172539877081226) (lf 136352865091656) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705591) (lf 87970325725196) (lf 69823216705591) (lf 69823216705591)) (node (lf 125909249589412) (lf 675616915288408076) (lf 125909249589412) (lf 125909249589412)) (node (lf 1867915) (lf 999917870841004112) (lf 1867915) (lf 1867915))) (node (node (lf 11208532131) (lf 136353132675126) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 1130496975696117792) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856716849) (lf 693635711844433940) (lf 62129856716849) (lf 62129856716849)) (lf 1080969471201902599)))) (node (node (node (node (lf 1204357) (lf 1080983766665396314) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 1144046255204073526) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035941177349128326) (lf 1130525563267301412) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 891794097059708948) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017446539126980612) (lf 139650862661696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 9371864833728054919240) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129756131000460) (lf 1130534361642156102) (lf 129756131000460) (lf 129756131000460)) (node (lf 3293463) (lf 891800692518862880) (lf 3293463) (lf 3293463))) (node (node (lf 14161240211) (lf 9372026939125384740892) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 136354877751398) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126021967331868874) (lf 7010528434717234380808) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3473761) (lf 12348883024) (lf 3473761) (lf 3473761))) (node (node (lf 1302559) (lf 125359359426656) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 1130494775867523092) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720617126) (lf 6272640659568023879692) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 94567328989228))) (node (node (node (lf 1409359877) (lf 1144046255204073479) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 8486421110491804434490) (lf 11208532105) (lf 11208532105)) (node (lf 48933166948361) (lf 104465013653546) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056381) (lf 8781397859094644441110) (lf 2056381) (lf 2056381))) (node (node (lf 385055) (lf 15034122336) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 136353670594636) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 5534653800828964536328) (lf 16040714439) (lf 16040714439)) (node (lf 3227943) (lf 101166210678822) (lf 3227943) (lf 3227943))) (node (node (lf 1237015) (lf 1117004869317263404) (lf 1237015) (lf 1237015)) (node (lf 172627285327898) (lf 16845881406) (lf 172627285327898) (lf 172627285327898)) (node (lf 140202833862815) (lf 7453340364479616499720) (lf 140202833862815) (lf 140202833862815)) (node (lf 3449251) (lf 104460584615998) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 1144046258828066928) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 1130500273559961622) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574827) (lf 882806691430170636) (lf 69826572574827) (lf 69826572574827)) (lf 139650057429118))) (node (node (node (lf 1105927) (lf 15302230060) (lf 1105927) (lf 1105927)) (node (lf 58827026571307) (lf 9371981919621785370682) (lf 58827026571307) (lf 58827026571307)) (node (lf 50032947060803) (lf 138000521297968) (lf 50032947060803) (lf 50032947060803)) (node (lf 3187075) (lf 8191210135125922136086) (lf 3187075) (lf 3187075))) (node (node (lf 1695903) (lf 16644833376) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 1144040763417411686) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 666607517010395144) (lf 14295916691) (lf 14295916691)) (node (lf 3391803) (lf 855777393057972266) (lf 3391803) (lf 3391803))) (node (node (lf 85232590957989897410068490) (lf 15302295606) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559213) (lf 138001058430984) (lf 12953559213) (lf 12953559213)) (node (lf 123709958062240) (lf 8191327221019652587528) (lf 123709958062240) (lf 123709958062240)) (node (lf 1474695) (lf 972886377069412422) (lf 1474695) (lf 1474695))) (node (node (lf 123705863938193) (lf 981890277923356726) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 138001058578458) (lf 117111747289283) (lf 117111747289283)) (node (lf 140203907735759) (lf 6493929535256949604372) (lf 140203907735759) (lf 140203907735759)) (lf 981886982408585274))) (node (node (node (lf 13490069641) (lf 13422362678) (lf 13490069641) (lf 13490069641)) (node (lf 837765199679471754) (lf 8486511185782886891584) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981896882577490058) (lf 1130525565012131902) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3178765) (lf 828755800259641370) (lf 3178765) (lf 3178765))) (node (node (lf 11879456909) (lf 17047683198) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 9371981937213971415130) (lf 16174817457) (lf 16174817457)) (node (lf 6510288969) (lf 7010456377123196321800) (lf 6510288969) (lf 6510288969)) (node (lf 3260747) (lf 999903583229689918) (lf 3260747) (lf 3260747))) (node (node (lf 15944730714125) (lf 112162266497100) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608856825886) (lf 1130496974353940492) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029942616135) (lf 6272586616372495335436) (lf 61029942616135) (lf 61029942616135)) (node (lf 1138794) (lf 8781650096957661364312) (lf 1138794) (lf 1138794))) (node (node (lf 11476983971) (lf 1008926169741606966) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 1130507970812559392) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1657386792661942320) (lf 8781370836397368541204) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 116561655423048))))))
set_option maxRecDepth 524288 in
private def p38915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7c164827f0066409c5f8808720a2413c07a8c0d206231c2828c63b05924124046827f00523fa42508fef01c6071465d504f855a019431d8637209a4002805d00b033e41243cb828f18a2022414a8c610556071465d8fef03822f4403181b7181a03d406286890cbe1b4414082dd0c7618dc826c39d0725402e31d86372016412e166839aa017402c0bc8fe918e2412c60683ab03c9412e8248797052a31841478c51187201941558089050218ec31b900907260e748104187830e40da805d00b209a412c5b7504da0921e5c1478c51203e0b3461c829518c20aac044863b0c6e0e4c1ce84c8a097092c6385049a09203448255049972a1e5c823903b181a03a4042863f0c7a412462882a5209607140e081bd19762f445f8817d00c63fbc804902b018a0acc11d8c38a0971e5c82382c30c7618dc8148396a0932e543cb904720763034074900905860214140863b0c7218dc145827f184600cc01b8047204e2fc40be809b0cfe197c3509049072e037c0e281c1090232ec5e88cab021e14540ad50498f2e40a4823c63f0c7a18ec15182a701220b248215045854e410e0fc827ea083120c31c86371f8a124464f8c93196a108c37f8cbb207f12e42a6503d8e821bca37fc4a500ce06ac334c0c50d12197c382852b09a5198e3a1868a801b056c35186a70cc619a434586ff018a0034234503b836e18ec31b82c3075a0e5a3cbc79718e1097e0878063011218ec31c86372056031412e825f14c6056452886a10a5a197c35681cea057043c8155039839a03147fd86aca06f18ec31c9017811e05ca7f9cff302fa02345ca47978c7618dc80b90310f2e318481ac3a9072540ce32f867500e540c631d8637036e0eac1cb4797a04a31443cb828318460a145ca8055011a405c606824b16de40c40bc8fe9015d40c603080f520120aac044901f038a07040de8cbb17a22fc47f7902f821e0314815c6890d16197c33186ad0d46073c295815aa04f06f47f250178f2e409462880890c7618dc06680d305520b341618c3918c20a0c1428c23172a0154057817907260e741d58c0d0992092c5b7500d82220512264c0f5201201940e686ad0d621acc32f86670cd21a2433c86d7018a01e417184c919693fde1148ff58d3a1cc43604935828601cc34c87410ce91e8e35787430d291e5e31d86370f461e5c49a83928f2f18e43cc8797201a409462880cb038a07040de81b719762f445f8810f1fea40aa49ac63b0c6e0e6c1ce902518a218e431d87a31266251413287990f2e40340448ff68f4740348128c51011218ec31b90170f461e9449a895504ca40bc808839d204e3fde06680e1058631847fb8c0d075631c2817c639038a07040de8cbb17a22fc4816c515205732ac7e284f9193d409e8128c51202e409c814c3a918e1409e1ce902518a218ec31b893512aa09943d1900d0112318480f81c5036e32ec6068fef01ea4002812c63b201f02448075017811240441ce9017201a18ec31b839b05520b341618c3918c20194810502381c21532810cff91969407e31d901d8c6e0e6a7d3c0931f4d406e34f81f50452406633686c2a02f07142998cbaa02b1d2c395c7450e55404e36180c50cda1a42808c63b0c6e0e4a801c63b0c72400a807c2c904f54036804900b981a31c431d863707560e4a804c19f0c7618e40d081a317e22f440479002a00f07d411450058a9a32ea801c11902ed400616e8fff818a3ff63688ffb8e821a227fcc63901f20b74368865f0d12031425184a51fd93fde31d86390c6e03d416e86d10dae197c33486890d6603147f78cbb0a92153c0e881791fe605cc5f84ff597e230347f98fef010e18ec31c8515128a24cc132815b0d46198c34580c501ee32d27f9c17902f605f45d98b951fe3014c0574fef8c7212c42568fed993e3f146554feb8c7618dc06b80d907353fa631d863701961ce6066839a8ce319c439c4fe784363f0a7f2c63b0c723f8e04781769fc312f42a643958c2e183c2cc4393872a03741c94fdf8bb2195a7eec3e509dd080e10082030c4539ae7358e3b0b0239a27edc6251fb30ccc3184fd78a0a18ba339c6730dd13f5631b86250cad0c0e31d834d069e0c3413c42ef86060bbc0714fd3814a077c0cc4fd1840e0b2c13c4fcf858e09e27e6c5b307e2125a7e5c5030c5d1d1e32385fb0e8e1d2439b4fc9803e00d41fd41fb83f607e47dd4fc7869a3eec04881f9059209e27cac3cb1f293f1604984b7079612027e1c32d1f830d741904fbf9f7e356c2168d549f7f3ed46ae84311aa53ef635d87410da10d4631d835906a13eee31d83509f730d7c3214fb7819e037c0f34fb5888610ac6ab4fb380de105a7d8c069020202027d7c7310d393eb61ab830706413eae06a80db007107f60fd81fd0c453ea603784b7082d3e9e25c84809f4b18942a24fa38c0a183416284c101c53e8625184d683db04040348451010107a60f680cb03d13e7e28386349f3b18943194f9b8c6e18ec5314f998e821c127cbc2c50bd93e5604984b708f13e4e5b3851516d5151e10d857a8a8b151c06f85449f23089410980389f1f0d843214f8d859609ea7c5c1ff04ed3e263a487469f0f047c0b84f8589ba137c01c45c38b82170c062460185b218027a2c36d06753b067a28f350b0a3b027c1c1ff058e08e27c0c52b0a2d2b0e26684d11585) (ReplayFast.packedGroup 6 0x18ec04882c904f609fc1408033204e2f5c0d3907b17ea03d47ff85f5186d41ee31d863720f5432661885851929431e3a186809fff3ffc16f50c5985e15fc61b50c38b0a160464e50bd83ea019431d86390c6e2c0485e865f0da2413417150c18c722f5c5f385851f8a2f9285fc0f9186542f634486c7018a055413750bb992e42bc65850b98b8a16f458150b780aa02ba85ac08900ca07d4828826b0d7a42ce3a186c8a0d341a435f50b183c20eea857c4bd12a1427e15886390bee429c16d826315f602248478c33192e2fa482884b3213e1afa842c63b210a2c724a7c5bf15fd252631b8949129e16fc05e50ad8d121d0433f50ab80ae02ca854c08d009602ba853c63b0c6e297c2df8a5aa14b18ec31c8afd14ba054c48c50a38c7e012c026819aa14312bc2598c94a13f199c0aa909c8cdf1bec062866f0d2519b635d86c30cbe19b433a86f920c1427634680c4a0b7416c158863b0c7241745ed8c4518922d6c25985f715fa29740aa909b818a1a24346865f0cce19d437b9061a0c201da84cc0c5081a1a3484bc73d0ded4256147827aa11f01940338c2ea1170224158863b0c72422c25485f7163a2bf452e826305be1b4432f86890d760314828815517ad422e31c86371866325c82884b30d8619b437c840d078240fc6515083845641660f7827ea0a307d411550038382252e035814a8e5f400c3978b5d01de41645fc472f801a1e5c841905118a6309c61d81f521020aec032863f0c7a18ec30b860f0496181c2cc8c5f053e160411586bf0cce1cbc62d85f31296174c842c26314b9420e80181b717f203dc62d50718c7e18ec31b9070a007420c04687972102003461382bb00ca18ec80180dd033e06f45ee8087018a1a3433386bf18be160411581ef03ea09fc61d5003a10602340068c270f2e423c8288c3b203e038484590032109422e0fa82bb00ca422c4ab8bdd21020aec03286bf0cce1a3406281ab12a23172828c63b0c6e4142849c5850819423e31d808701122f7461d8fe505924236019827ea10b420415d80650c7618dc062868d0cce1afc1cd82c9187607d484550598c7618dc8428392a00702348019059210f061c5fc50838f2e42040068c270576019431d86390c6e411c5c19025010a30ec1c99087211a420c062839b01a603848018bf9211e2efc82c81af206e3174848c1e10a91400e0d081a317ba400c5df508f8c7218dc4ab8bdd0356153462e508d83ea0aec032868d0cce1afc845c22b2113160462f50878c7618dc1c98b8301d22fe4842c3ab18a5420e042819f036e03140748bf8a10318e425784b320ff31647e28c56a0fb169c1e0851508dd255e047900292a318e431b854c801b18ec31b82cd001a067c1cd49458bee17d465940bd8c6e252c4ab8950801b1e5c4a2800d059a18ec31b80bd20f706dc1cd49578b96255a05ec63f0c7618dc83882b70112411c81282cd0c7618dc11e824507260e6c1ce81c5038202f483d902916f22dcc5bd9035169541ee5fc8c1316ba40d45df502981120a14075800a817b18e405e84af096a12cc81490799f8a32624a2c00d208e409416687970c7618dc4a2839aa0ef1a6c0a1507580e6000c0a142e185c20312839c09b05ba1a04832c7430da50036006823d0c7e18ec31b9065036e41c61dd8392a0df41ac0625067a0ce0312836c73d0d352a3631b8a971522172c546506b8d3641a639e868ca0cf1a3c7d7cfaf02854196166901e85c31a4417090638cda1b62830c0070819002e158863905ba4004368800b00c6019c32f8bbd178e1b1c7e2826b20bf169c5e4505d810e02245ed505b81f203c45b4400d859a18ec31b800d073541665ee81a7177d415e5ed81a71779414e8298c14a0ab02340c78ff0a0a70a0c61e500b8e821a62006c63f0c7a0b34046900b053e1e5c065819f038a07040de81b7128a022415b800d18262ee45ea8bf3183e03d425a902f209302340bc817b015e014c5ce400d8f2e0b34046900b128a0adc04481b7038207140cf800d17f22efc62e84b5206a41245ae502f80c640ba824c24518a540d6031804101de3fee0398fe9818a25567fd8674801b1e5c166808d201600344a281f3056e02240db81c1038a067c036863b0c7218dc30b860f050625541c98239073a0b742cb86d11f8a197c363826b0b4e2f24031902892ab03d407c8c06928b06dc0de81c1038a067c61d8bdb177a31345fb82b1010e018c25a80f5018a1a2432f86d1056218ec31b8393073a0b8c353c5f5189d097e39886a6801b00cc8138037004218fc31e82cd011a402c14f87970c7618e431b823507263fa41cd839d016602bc06f819f038a07040db848302f212041dd82450c0e003412f8bbf17722ed45e48bcd0506169c28a894484bf18dc03190290b4e097c4aa89510b8a252212fc5a7095e18e412f828317aa307c61085150bea2c0212fcbf917ba2d7462e80ef04bd00360068bbca0530adc0448c5918363014653828301ea12d4800400d97ee30ec5ed8c4d188e03d41588087021e12d428a800ca01718ec81a47978c7e18f431d8797209202348059009059a40a414f903583fe09fa818c63b0c6e40d2804d00b0f2e18fc31e863b0c6e40c40cf9009181a40ec14f905185920e6a818d03118c240a631d863720520e4a818d00b187241240468797050218fc31e863b05aa)) (q (ReplayFast.packedGroup 6 0x18dc88dc63d21cd1b4e64285f718f505ce62a863f0c7218ec1ce83b7036605dc0b981870066044c0bc8b87174e0214075804501361a043a186d305ba0aa41558f9b84fe310236ec39d0c761b7488d8f9a93cb18ec4f251218bee298288ed11d1f352876032863b200e08a482c8bda93cb28ac36ec6370dba0db41bb8a948dbb18dc50e837113c919ce1d086730db9447e2cc859d097e17aa88eca2b22370dd44e8472f8e5e18ec44748838a5e192a397c8830e5e2cc288ccc63047a090460b828318a91cbe3978b3ea22f12b425884a7222b436463b511398ee12bc642510f811e18ec8875111837a0e6a887c27d04f600cc06e8fe4a21b07bc13e510b808601da441c88306ee18dc47c51098366061a883d0f90775255e0dd8956a207023c31c863b2205441604786390c7600f401f8b87174e440e089818b02e943f625884ad094e43645f3472fa20218dc31d81bd21fa1cbc1cb510185a243fe16180bc8e5f06f431b863b0e5e0bac1cd472f837a1cbc168901ea1fb06f431b863b05aa02f487dc2d1073543e607e90548d2b1a543a18676a1ef2f6c2d38be69f273e4c5a850f58c6e18f426090e6a1e7185c307863721e316742f750ef85560ab461250ed87820062875c2d50c6e18f405e82d1203e43a606f90e78c1a17aa872c4b1095a199a871c0fb21513fc606580d11fe1438687090e316e205ec5ba50e3830205f45cc50e197362f4c0bf8b78a1bf18ec1cd50d38c6e179c2f785f109420b827d7c19f17ee06840d18bdb12ae2ef22e8cfaf00ca1a3c36080c50ba208c2363c7410d8d41c683890d316fd437601e8072a1b718e46238fc5188943561ce82e2a19b07d42c28230a1971cf435f509f82862ef2842c0f101d62d2a838c289050a304282bc6b118431cf433c4b1180ca433a563c5a7186126ee31c84af0966199e6188fc5185d197e31c86370cbd02f631d8637017a0e4a32fc4f90a9a30d205ec0bd001a2b1c61887970e5e400c32f90cb184a022431c8fc5185e12cc30786170b4242fc5dd86670c7a18ec1ce83ab17ea068c0058607186e098c2fa857f14b9197e31c8fc5185e12cc5dd8063217e0ac431d863720e20e4c0db907b073a038416490cd184a022406286891866197c2fb86d105c5252607c80c4817b199c56387970e5e003431e86170c1e02f430385991292415c65449498c723f1486189bb1292085c4a28b10937718e47e290c3219623bc2fa90a704c6313a05ec667158e1cbc00687970c7e18f430b860f0c0e166405e8c1b1842432c2fa8581053e30448428948817b185c31e85750c7e427c4dd90cb053e02f42fa85bd189e0a0c4a440bd817a0a0c62285851621432e049863b0c7218dc86549bb83e20194158863f0c7a432465489bb045625242fa86bb053e197c16486d120f60b7c07a8c04a13f18e47e28ca90bea160458849bb85020a0c8128c468ccf18ec31b8393158e400c31d86390c6e199c4dd8bc9177a024c86549bb8cce2b1c397800d0f2e18ec31c86370c2e183c4dd80931f8a168484f8c2521970b2413f8037090242f606f839aa13f18e47e2909f059231142c288eca13f18e47e280930c7618dc1cd80df038a120401b827f209f311458ec4f9189926ee31d8637188e30c404882c904f609fc83d82810066301481380f503462f9c1cd8087038a413c25a8ca68ccf2b1c3338c67001a199c838907b01c2034c3cb872f0c72120401a90271852183c30b86391f8a168431e8609056231942c28b1d213e42d2333c089158e400c397800d0f2e18f431c86170c1e0eac30385992196435485e89bb034632a407a86671f8a12cc64e50d98c72435e7e28c96a19718e46188c371f8a17d4617857f1639424607a80f116a52b1e397800d0f2e432c8488ac70b4e435c07a9011075626ea86bc797158e169c86b9091219612bc045872f05620034333819f0346069c86c828513760eac31e86170c1e181c2cc8a8b05b22c742c08b93030e2fba545c63715162a342e28a94a1b307d431d863704d61b1c32f86d1209a0b724ddc63d0c2e183c3038599217a302a333c065056218ec31b80c50d121a3432f86670da21afc8288393073a0cb417185c513752b1e3cb872f21962b1c812800d0c7a185c30786070b32313c82bc5f5208f16044774ac7a1ae424486580650f2e12bc04590030e5e0ac431f863d0502411c563829f0496313c5ad85f501e23ffc0cf81a320ae061c5fb4ac7a08e023414090d721961e5c257808b0e5e003431e863b0c72185c30782c904fe41ec019902721b2413c07a8bd30c0e166460585f50b022bf48528b1d08c202b456350d98346069c5e950d7a1961e5c257808b20061cbc006863b21ae2ef404882c904f609fc83d828100662edc81380f5176a068482750d78b4e435631e86170c1e181c2cc8bcf217b17d42c08b1ca123400c5e0907120f603840db863b0c6e0e4c85e81a7035e18e431b8bdf212231b285ed00320e241ec164863b0c6e0e4c1ce81b70f2e12bc3978c3d20522e140c38bdf0f2e41c483d82c9187a169c86584af01161cbc158863d0c1231ac07c85f72179434e1418b7aa1a301347d84a1b8c6e287450d85c51425433e01f8072a19b18e431b81a7035e2f5c61a9091a12240da865c797001a1cbc80190cb184a169c31e8607186e17d447a50cb9776018c257808b0562) (q (ReplayFast.packedGroup 6 0x466c612910f04fe0a04019803702ea12040bc8c3101160dcc3a1868101362df48b18c27073e0abc80043738d161abc06283730399466e05d919721ca06f46159109033e018404482b51ff5465e01e803f16fa440c5cf50e58c724392830c0df01ba18dc8309181896a129c2588fef0bde164c64b5061836606f403090610de61d0433a91810082465c8cd8bfea32f460402090610de61d0433a9157036601848cb8bf7233703bc0395199857a31428cbd0610dee1cf434681b3033e01840388089056a466406280ef212209045fc5181a0c21bdc39e868d036606f40cf8061230208f48c78c1717e6022415a9196a303418437b873d0d1a455c0d981bd033e30f48c080892332305a8c0d157187a053439780df01ba035c31b863d03ee08e411d918118ce169c8739178a333018415a8bfb232f03bc0625195873e0b8a8c0c0df01ba18e430b860f0c6e18f47e290e70b2d41865e280df01ba035c06880610c7241848c0919303ee08f411c8c670afa3f142408c6f18ca0ef421a840ca32718e460d8fc509f230628c7d157187a08f46085181978a06f4830918f22ae46048c8c4f921b5463e31c8c77231b3f148925181811241845e281b3033e18e415a9035180a3f1427c8c02a0c3455c5e2814d0e5e06cc0de819f011641842d38c4117ee0af461e823d22e740d46085061978a41848b984f922f2164c60c823d18c945e6611823d18e145ce06f80dd01ae18dc11c85ef03ee308a830c08b22ae2f140d981bd033e037c06e863722e617bc045915709f2164c63a8c0320c231128b9cc85181a3144830c2b520692f1605d814d0e5e06cc0df81bd12ae067c0308bbb176e2f0c5e6915701de45cc5de8089056a0314344868d0e821cf433a86f7178a2f242d3906117a12f1606f80dd01ae034403086391f8a12045e38037077a0f1411c8bc50afa45de214840ca0c3037c06e80610c6e17bc2c9857d178e2f3c21a90608f8b154c26c40bb836606fc0de8957033e037403080bb22f22edc5e18bcd01de0ae48b987c522ee0314346873d0d7e416606e80d10c76401c114905917791f164ab81bd22f22f0c15c81b3176e03bc05d814d0e5e018431f83b7177e0e7c3e29136a2f306cc038918122f203bc8488bf8a2f302ec0cf917923170ae449a518981ba034431d90070452461682c8bf6926b018483a87170d8608a400980051269460605d81bf033e037406880610c7645e415c9185230241d438b86c3200e08a48c3d059189941d6030867d0d3e41d28c2d179057202ec0d9819f01ba018407780e716f2440c8b18b9b17ee042c8038ff59fea050a8c0d179057202ec0cf80df01ba018431b91810e621a3c3608229045e003c2be80c50bde460e25a8feea30345e415c80bb029a1cbc0d9819f01be03740308637230245ec29987d523060bd42f58a1f181a16f42e19069a0d208ba8c1c6370c76275c887892b04c62fda8c0c6b30d3a45e405d81b301be037431c8637140a45fc32289df0fb20bfc2f58c0ca2f302ec0de81b3037e067c06880610c7218dc31d910517fe31fc07780730cea19e433d87410e7a1cc434c86b122f6050c50281090a5e45e28bfc6390c6e18ec5028371139545f66028fc5180545ee359869d033e034403086390c76050c084852b22f305d40bc81cea2eb03141c0868f0e621b923ecc19f01a2018431c863b028607340849174817702ec0a6872f036606f44ab80610c7e18dc31d8bb7178603bc15c9179076e45bc1cf91370fb20ddc3fd513792ae06cc5db81bd17860e7c0df8bcd22e6067c06e86370c760314800868905021d0488786d1177a0b8c13185f1226e28c28bcc95722f22dcc01e81bf179a45cc0de8bc3057206cc5db80ef033e018406e91771ff540ce8198688a2f3255c0df8bcd22e606f45e182b903662edc077819f00c203748bb80c50d121d0433a9103219e2e5a8bbc089010a2ef48b18b72a2e718e425684b117923f145e340bb836606f406e80d100c218e431d832b220a2ffc07780730cea19dc3a087430d121a048b980bb055a0acc62a8c41221e458c13f8281170e00cc04d917582f205d28b9c1bd03662ffc07781bf18fe067c030863909f231d47e28c77011645c625680c4a2df31541958bbea2db18dc31d82c32221198e00c80c50cc61982367c7170d9d45ae31d8c13187602448215169858a17ba8b2d16517e145460fc9150a2cf01ac0e18146a2cb0ce462846fb8dce1bea8b1c08d0c760a3413d5161a15a03128afc74322bb1a2c0624f99818a13647cc86888d2b0b1430241258d2a0492884c0ef01ce2fd48848b7ca2b704340858bd712ae2eea8accc3b067231528abc091227545561ee8f90a2a705e40be913d1709454631d8091051609f28a7d0570399453650a83771645447e30b860f0c6e447a5cec33902b12dc601e803f173a2dc489e8ba2a297043c0a151498a5614628a3c08904d145167f281130339450e1b883a0a2830afc13f513b8c7644ea3a2c74b0dbf1d1436f506d80c203bc0d181cd028641b4358513f8e2e1a1a89ec08d01fe0a5485b513b83fe0b1c13f51398e2e19aa89bc9570c6e037c0df85eb226b2f343228bd0a26710bc898c0c512ab255403a512f803e012c0ce81748e1f1d14387512d8d220312895cbe112ae2f0a894c48118ed449e26084bf18fe449627c8c74a247) (ReplayFast.packedGroup 6 0x1204618851514fa30a41d88c2701e240020a0c141045a131c26490311851132611680df01ba18dc31e90e70179131e0e280ef00c22e7c87784c70d621acc39e87310cf21afc34786d700e603bc06f80dd01ae018403c8421099245ac62e82b320a213e42be841d18ad132601e8005000200ec077819f01be03740308637055a40ac17180c5045605e42f885c70bd61322815c19f01be032c06e80d10c6e0ab416e82e3018a08ac14085f10b8e02bc2f58b94898f067c07781cd03a62e7c0e280bb00c2454c04390dd0daa1b64815873d0e2e317433c8691055a01e406284c71961454e8158beca1df18ec5cf80ef0176067c06e80d10d3219e439e86b10daa074c0e690dd17ba0ab416e8281050609ec5ed50dd82f207140bd817d205631745c88bb1055a0b7483bc2811fe140ae31c86370a5614bc46a4b9f838a03bc0cf903118da2e7c60a86990cf21cf435881d30aa631aa5cfc0bb17be021c077819f00c245448a98c3d20560acc06284a7095a12c486c8c668d3301844dd422d828203bc05d819f00c208b45cf907721ba2f8462a810f229641b434c817902fa1d048858b870cea01d489e8041182d43760cf822d173e03bc8c54b9f845a072409f80bb038e0504077819f01ba01845eb8c2b021e452c86e906d0d362df40bc817b0e7a2e7c3718ff121de309415a912586720df2116c141045a2cda877c28100c2458c1478c27181e0abc02082dd00e6308436a50dd81762f5c043814101de067c06e80d10c7605f40e684070d660ce43988c250d0a09ec140803d0135101e0878087178a0562116c1c9017603bc0cf80df01ba035c030863f06562f846318f9b010e043c1168179033243740e683b70d621acc8b1873d0e62310433286790d1e0acc06290ef00ea00642108407077a105c63a50ef8082091c60b422d81760cac5f080871f3603bc09f819f01960344030910b18f60efc01d803d0082010c5c38c1718e602bc058913d050212448b78c77055a128c800414181de04fc05d819f0196034403086370c760e740a08393045a0cac5f0808721ba442c7cd8c7b077e00ec01e804100862e1c60b8c73016244f4248916f18ee0ab42518fe99fd201e21dfc0bb17c2043c04381c9027e071c07780df01ae034403086390c6e01d433a87410cba00641de84810a8a31dc2b283bf078231cc63a844b082d3e6e06e80d10c7607bc0fa8f9aa1bb18ec31b8393065603bc0cf817921de073c358873d0cf24374885cc7b0842037c06b842f087631d463991098786105a877c1c9017618ec31b8393027e071c31c836ea1bb03bc0308078978b18e431b86a30e861abc2c9c1cf06df153c2a2422d873a18ec31b8141072630ac1b683751129050607780bb033e01840a0822d17ae021c8a586990d3a1d0439886750d1e0dbc0628593181e26ee02080728b2703bc06580d100c201cc01d803d16fa44f40578c27051e43ba1b9c03d17890dbe06f80dd0c72185c30786371376439461c8c350bde0714615917f0dba11946188fc50b3908b607780bb033e41dc1b78bdd045a2f548a8837317b508b607780bb033e037c06e80610c6e07c449a907505761c5c5f886c304590dbe0cf907706de03bc030914b0d321d0433a859321ba2e0a83bc0ef055a24d22c9c061033e452c34e87310d821a643a0867501de037c06e86370b2624d403982bb000a0104352822d845a30b62be85ee978b05f404d46a598a245446114593833e03bc1b9c2b3126905060a0863f039202ec0cc836f80c2067c1b7914b0d321d0433a869d0e621b04077819f01be03740308637126a01cc15682b305760014020916b045a458c2be85ef18a10dbe07780bb033e037449a82ad05662f748b18bda828318fc0e480bb033205e4077819f01be0344030863917ae021c087914b0d321a7434d87410e621cf433a868f0d4a05640ad814118623f1423e8491185e30cc616842f22150506043819f0a2a30d40e28c2b0dba0dbc23280c48177067c06f80dd01a218e431d81bd037e06cc05d8bc502820dcc8848c2b186a2fd48cb919b184a443c13f8281006600dc0ba848102f230c40458593073e45fc613917b22c61cc45be86850135164e8cb9109039a41b4359915b0e622e7c342910301362df21b9cbc501be037431b915706e641bc8c08592a0df022404591908b270dcc8ab8141178a06cc0de819f00c241bc6208bf701de164c062868d224a1cf400190768b27455c06f80dd0c6e0af462885ef0b2613e462251258366455c5fb80ef206541be8d18141178a06f40cf8061224a000c8828143056a41ba8d4c0611ff5469e15a82ab18a944961b98bc5037a067c06f80dd00c218dc8d19033018a0ad415b8c850bde164c892503380c240ca8d2cb7922062e6a8d1c1b3234303bc3ecc0f3180d0dce8ab8141178a06cc0df81bd033e018463f8c09189a03bc04482b506e60314344868d0e821cf4356869b0fb20e7c636824118b90dce0df8639233e329c7e28c99094a32c20a0cbc5017606cc0df81bd033e037c06880610c720dcc61a8c7f1812455c0778c4d18da022415a823d183e01040f9903500e619d43a0865d233e329c24083bd028200628cfc0df01ba18dc25584af193232ec8cec5930bdd41862d38ca686e702ec0d981bd033e037c06e80d100c218e431d9061221230ac5fa90e5232e)))) (q (q (ReplayFast.packedGroup 6 0x21c15c80ef033e018411686c30e2e1a440628465095212cc86c8bc8845b0ae41158581179d050600081c317760df405d8bb5010e07145e182b903722edc077819f01be037403086390c6e0504115857d070217bc5df8bd10b0a2f1c7e28bc9095e0314344868b0e821d0c33f86c9045a2ef419c85a704dd0e061be80bb176a021c5db80ef1786067c030863f05aa0edc4f2902517a21734545437d81ba034431d81ef03ea09fc5de414180c200040e181c5178602ec5da8bbb03722edc0778141010e0ae40cf80df01ba18fc31b86c30d761c5c3a086910da20df48b783b705c627942f885c30bd62f421bec1c3000206e45db80ef01762ed40438bbb038a2f0c15c819f00c21b0c38b8691018a1afc39e86e30d961a1c06f80dd0c72185c3078637045a2ef40fa833906fe09bc2e78bd10bde16745e58fc509462f22116c0bb03862ed404381b9176e03bc06e80d10c7609ec8b1828106e62dca0a0c0870572067c06f80dd01a218e431d90590d861afc38b873d0d221b8c062837d06722ef413f803709022f242518bca8003050411687d5126e0cac000867d2022039c4ef832b06d604fc05d81c714f20cac15c80df01ba034403086370c761b5c19c8381045e08a42be81ef03e217bc13f916b182231445bf8645227a075c4f44381833e18e435f873d0dc60e0429785330b8e076c4ff5011833e0cac8c54fbd8c7212bc259917c94f30dac05d863b038e31b462e83b10b8e40ac4e1467d828208b43ea89370656000415c806101e219f453c89df1f7a32ea4efc32b13be00027dec087057218e431b863b1f7a313419c89cb13ae44fc4e84fbd833e037c06e80d10c7218ec13f827b006e0a042409001095e329a53cc06105720cac078867d0002021c05d819f01ba034436b8a790c8a12d48ba4a798c7640848b28a1d850209ea33ec0df01ba18dc2f785eb0afa17c47de822e80030ae405d80dd01a2242450e86c30e2e1a4433e80bb033e01845f48bef01e6129c22380c5000201da36bc6390c761b5c4e54937817640445f0814117fe08b47cd813f01ba45fc87787d500c24374631902920f6321449b916f01e2409249bc0df0c6e03742f585ef01a218e430b860f0c7616747e28c770a2a289c53c82f504f624dc1318c40a0f702ec5f080871f3604fc0cf80dd00c218e415d84b5151645bc8ad822b0d861c5c34880c522f6039c63b8b870a2a458c53c85a718812a2e15d806101e20314344868d0e821cf436886bf05c608ac2f885bd0afa2a2a814c0bb17c2021c7cd819f0196037406880610c76075c1d8916f01e20ab48128c85096a4004140827b188240a41418b87216e305a812c2ad01be037431b85ef0bd615f42f8822b1f7b3ef4171501181ba05043ea822d01be18dc83d901122a60ab415982bb17f22fdc606902505f217aa8a9c0df01ba034403086370c762fec1d48bf901e2454c60685ef0bd615f42f882e30daa1cf435f822b20a246128c8c27f17ed454e2dd80bc8fab050405d80dd0faa45fc8a98be120f62f4a8bfc1b9038a2ffa8a9c0dd027e05043ea90ef073a08b406f80d10c6e18ec80890dd22fe0ab415982bb22a645ba8bfcf9b021e021c0cf80df01ba035c03086390c6e31ec07984a7018a1a24345868d0e821d0c39e86750cc21a8c37e86bf045615f42f78c850b0a31d47e28c770a2a056c0bc917f077a001c8c6c4192303108403b517f81960344030801908d200ec01e848301622e1a8bdc6392319456e2c08c80a1bb3e6c0cf806122b64374114515b81be037406886370c760ab415982bb18aa454e6208c8504f60bd42f550dd8d861c5c86e50ef98fe41ec60447d5845a050405d819f05720cac8bf86dd0faa24244ef90ef18ba03c449a513f833e037c06e8639227e08bc36187170d22031423285cf194e32ec7e290f2a27f037c06e8637227d43be19582b9033e037c06e80610c6e18ec81589d721de1c5c361822f227f15f42e585ef197543be03090dd8d3e452a815c0870572037406880610c760ce40a98c4d04fe09ec8b181ef05022e4411480e7007a026c89f86c293bf0cac15c819f00c206e44ef914a973f07d419c8a07850209a24efc69d0e621b048c4490997da06e45e947d5865645fc15c89090a6602ec0cf80dd01a2018431b87d50a62277c062868d0e7a1afc50e49df817603cc5f4490986d604fc05d8529038e45fc31b86d706e2054c48481d90a56281a36bc6370c7614cc4eb422d828202ec06e863917ae2fd483d81b9185630d411684c70a2a30c47e284f9185d131e31c86370c7645fc1b6837514a908b60a08bf5037230d487280dd20f630ac05d8bd7010e067c06f80d100c218e431b863b045a30e42f585f1098e309413f827b006e0a042408c310a2a171c17c8c2701e20abc17045c78c7218dc31d89df14fa0ddc51344c782822fd40dc8c3501ba41ec61580bb17ae18e431b863b0672131c5188533144d131e06e814117ea41ec61582b501be18dc1168c390bd617c40dc8c3521ca075c2638c2709930ec461444c781762f5c043819f0196034403080f105c20a04142828316fa42dc607422d82822fd40dc8c3501ba41ec61580bb17ae18dc31d8645045a309419c8894845b05045fa81b9186a037483d8c2b0c8a0af487280bb17ae021c0cf80df01a2018431c86370c7609fc13d80370502) (ReplayFast.packedGroup 6 0x1f6400080df0c6e03742f5800d0c7e07241db8a7b0d4e455c1b980bb20ba067c0309021017600048ab905d033e018480086370b82172454a46a781be18dc06e85eb0da60b644f282d901be18dc06e85eb0002455c31d86a7146216fc628828322f11a9e06f863701ba17ac05d800122ae459413186a694f718fc0e4800101be18dc06e87d90bd600341db9157017618e431d90b721ba2a5c53d8a2d1522098c6288bdb188219140ab815306ee31340e1906d177943768ab839f2232310285bc00122ae037c31b80dd0fb217ac00683730c7e07241db80bb033e018485b905d0c6e18ec1708a97145a2a442e79165190942de1cf8c85216e12a425784b3222942de05d800122ae41740cf80611ffd42868508c9f095632aa849cc7f03862f0a83dc283188141e634480c49517001403b492d873e0ce449647d98c7a18321b9d1a7055e31020a0c0c51ffe1a243a086d1232a31041418c16800300040da87d917ea03bc05d8bd7010e2a2c0cf8061028230d487280c50d121d0438280df0c6e03741b985eb0be230dc619902b8aa6111c26c47d99516037c06e863706e617bc2be8001036a050405d80610fb22fb4604808701de40ac82cc0df0c6e03742f786390c2e183c2ce8cb11f8a128c653502b833e0314346873d0d7e0374068863b070241448c347d99516037c06e863706e617bc2be8001036a02ec0cf80d100c218e431d87d917a603bc87e902904fe00dc0f784810702022c5f35029a0ba2f6c809c1f507011f6654580df01ba18dc1b985ef0afa00040da819f00c218e40439013204a1f641c084ad096245f2812c0dd01a218ec0f781f52321404e0438a8b01be037431b83730bde15f40cf80d100c218e430b860f0c7603bc2ce84051f8a404c0f7800503ea09fc86d84ad1ff5404e1c084a7202312b46514ffd818a0e7c7cdcffd05c5324621784d8965f0ce45264a8b81be18dc06e83730bd600040e080d10c762a2c15c82ad0566310436b8c549517037c31b80dd06e617ac00081c101a218ec61582b5055e309461386d785ea09ea1b9c00103820dcc2e1c5c305760af461545c398720ae464243738b8600040da81c1028202ec0cf80dd01a2018431d837318722fc46068c8519763fbc04380c50d121d0435b86d718a209fc13d81ef03f20a0461187fb8082082a36bc0bb17e2021c0cf80611fde031434587430d921a8c06f80cb01a218e419c81f504d20a047f9815d0a2a32ac7e2847d0902327c24183c5192610a437f8cb486e7170c00081c1028202ec31c8373186a31fc5f686d7189a0ce43fd84af096629e683c8ca68ff71b5c62681f501762fb4043819f01be03440308639018a1a2c34687430e7a1b2437b826f0b4e329c7e2848119320ef41e285850dc745dc64846d781762fb4043819f01be037406b80d100c218e431d827f006e07bc0fc8481183e329c02084af070203142be85850d1232643a089de86e7170c00081b50382067c030863f0c7218dc25a8373076e1b5c3fd8087018a1a3439e86f70dc629e45fa8c2b1862309c3228a8a94f329e431f81c1036a0edc06e80d10c7218dc31d81ef03e23e6c13f916b0c8a2fdc6238a8b873e145453e4a79896a067c03080870c7e07040da83b707021614597864514f22a2c6028515098d2cbe2be80df01ba035c068863b18ea310413f8037083d29e63228a8b073e29e42634a8b810e12d431c863714fa2a2c53cc51518b11fee31f8001038206d41db84b50176067c06e80d10c6e18ec5eb8be117a62f745ed8645073e09fc3fd81ef15151b5e31f8001038206d41b983b7096a02ec0cf80890dae2f5c5f08bd317ba07d41cf8a8a86e712d42e180bb033e037c06880610c720dcc3978bd714f241745ed90f7018a169c7e284810d1a43045f283bd078a1cf45f186f722ed29e605d819f01be037406b80d100c218ec13f9163006e07bc5ba8085007a03141c086890afa16143a08be513bf19d48c64373800206d406e80d701a218ec36b837317ee09fc019814886e712d42e1819f00c2021c062868d0e7a1bdc36b86e30d1e1cc438a86890e8219d433f800103820374068863b14f219144ef8515188e09ec8b1828106e62e3253cc08701ba034431d8c4104f6458c1408373170d277e2e18001036a067c29a8553189202ec06e863f0c7218dc8b19151033224540be869916f524de31c86371882311c322851515fd1b8e06f80dd01a2018431c863b08ba120401b83bd078a09fc6218c250faa436a36bc5c30002070431c86170c1e1b5c7e285a10dc51f562c291768dc7034406f8639000207040da84b5033e018404380c50dae12041de8fc50d1a1cf437b86e317ea301c601842f21251b8e0a08001036a1584068863901be070425a819f00c2021c06286d708fa120c7e286890e821c1431b863b0dc6191419c8a5f14ae154c86c858518651b8e63d8c750aa610bc26946d7967e18e431b863b0c8a0ce452a867d8a2a2d0a2e6c5a714a1170e00081b523410e06809822a86fb03cc5e5400180022cba116cbd10c72185c307863b04de296c36485a10e863f143458bc9095e03120a0c00103862eec1be80bb176a021c0e28bc3057206e45db80ef0c1e067c06f80dd00c218e430b863702821b74263822d17a217bc2be822b0b3a2f2c3618fc50e2e2f2434884a3018908b61be80bb176a)) (q (ReplayFast.packedGroup 6 0x1cc438a868d0e7a1a6c34487410d5a2dc46378c5118922fdc6088fef189a19142a9853498df2dc405d800122ae4174371819f00c20efc60080c50d161d0c36486a300160ce40ac801304d20a046374c1196e202ec000915720ba1b8c0cf8061077e3004062868d0e7a1a6c34487410e0a1ab406f80d10c7231245fb842f1fde313428a8553188e134c5d4c48308f92dc605d800122ae4174371819f00c20efc60080c50d161d0c36486a3019603440bc8b711822438482483392232057c009810d04d22ea41408057015d41265fb817b174130465b88179017600048ab905d0dc6067c03083bf1802031434587430d921a8c00580cb01a2304419c912902be45d4009915304d20a040579049085e2e3a608c179017600048ab905d0dc6067c03083bf1802031434487410cea002c6248bf7085e05f45bf913d182241de020807496e305e405d800122ae4174371819f00c20efc60080c50d161d0c364800b05aa054c894917522f200140208b7118222dec83b8268a2fb10bc03a517b8906134a8bcc0bb0002455c82e86e3033e01841df8c01018a1a243a0867500ea10bc5a25177977a2dcc5dc8ff1140f07cc503517582fa2fdc5f981f3050e09a28adc0df0196034431c847d01622e3428a8b90a2a700048ab83bf18021b8c05d905d033e016c0299119171144fe1e28480a25308ec0004c6fa09210d41208c6ea09302ec000915720ba1b8c0cf8061077e3004062868b0e861a8c34487410cea002c065823b00ee000c01e804102b22fcc8248b7aa23301845e7511580c200ec03b50ef979a2ec45c8810f02fe056286ec4f917a142de27c8bc8a13700048ab80bb20db1cbc87b8bf0a05b169c2374fef817600048ab8bdb033e01847f750218002455c5fb80bb17b6067c030863f16fe06640be8915189a3fbe0e18bbd2296101c1b681cc922b18e431b86450a2a24527cccb1d1779300615a9198979f031459ec6890e8219d403086fa946f04e487046fb808610a403a46e3877e12cc2528cb4877f101400091570176037c06880710c72185c31e863b077e12c425584a5196231245f48cb31946071421a848118f60f1419c84550ae628da1dfc0df0c6e03742f585f10bde15f400080bb22ae41740cf80d100c218e41df86e3189e32cc15a842f018a1c2434684d50e7a120c37b847d081a0f0465446e3877e037c31b80dd0bde15f405d800122ae03440308639086a2cf437186fb081a13e41de83c109022f240da8c048df741740cf86f70e7a1a3406282b517ee06d427c8bbc8dc7018406880df033e00048ab80bb20ba037431b85ef0afa0efc21a87090bd617c437d81b9189a1b8c65846fb967a018406880df033e00048ab80bb20ba037431b85ef0afa0efc21a87090bd617c45fb8c070dc70ad426c80c50a9e1a4c37d86e2967b018406880df033e00048ab80bb20ba037431b85ef0afa0efc21a87090bd617c431c8bcf167a13642a786e30dee1cf434680c5056a151462646e380c218e431b840d078215143714b3d886a0efc06f863701ba17bc2be80bb0002455c82e819f16792f3e03080d101be067c00091570176417406e86370bde15f41df84350e1217ac2f887c5167b312415a85c08e1318e4384870b0e7a1b9c37b8693081a03141de83c1056a2a5e2408c4694f7154c7cc43bf877e32040e081c50da50efe1df86f314f62ffc0da8a9589f22f0a53dc00b206206dc5fd46f3a2fe31fc0db8c08877f10d406f863701ba17ac2f885ef0afa018431c8a7b0a5207148498c7b077e10343798a918e821c141b784d8877f001c00b83be94f7002c53d8c7f206231b253dc43501be18dc06e85eb0be217bc2be80611522070427c8a7a9523037c068863918f6154c26c87090e7a1bdc20683bd078244a253dc1c9001602ec0e390311781002e0058b3a937718dc8ce4909856a0ce400a801702be119c137400b81be037431b863d21ce002a369ccb909f22f3a353c4350b83018484d400b8002003459f86d30002455c00683730b8202ec82e819f00c218fc31b863b15220dfc062800b0d1a2f4c5fb83b70e7a0ce45188a2b0dee169c53d437f895e1a9a005c1b90b820004006915706e61b4c54880bb20ba067c03080c50d121d04368800b0c8a3134636823d1212307a005c0bb0002455c82e800d06e6067c03080c50d1e1cc437286d306fe1a243a08675036a1704548800b1376463a005c0bb0002455c82e819f06721cbc131800a952302ec000915720ba067c0308c0d18a206e465d8fef018a1a243a086d122f2242614182dc8da700048ab800d06e6170405d905d033e018431c8b3f0da62fc46069165036a06e45e88cbb021e3fbc062868b0e861a8c816815e8da7018405d80010b8200348ab8373167e41740cf86390dba2ce42d386a7018a1a3439e86f714f61b4c5e9890917ce06d47e28bb509f22f9253dc6a701be034403086390c8a172c37181b9180a3f142408c03077a0f14206842918011b8e06f80d100c218e46538fc5090232641de83c50dc51a9e31c8fbd096a1a9a369c3390002037c06886390c2e18dc31e863b167a2d0c52c823d08fa12041f085788d4f12cc0dc8a788b933f14653426b8002455c62080bb20ba037c06880610c7201040f9801904d60ef42d391288b83000406f80dd0c6e1f642f5800d14f617041cf86d28b83) (q (ReplayFast.packedGroup 6 0x300c5e28664973b455c62289bb20412dc65b882b5056e31d44dd8c8496e3455c6208c45137630022c9c0c30de6070c0e2813f017600048ab905d033e037c06e80610c72031434587430d461b243328fc5137619e42c981590026043c137905f17a1164e37980c30cf21a243a086ad038a067c31c86370672164c5ff46798d1a1cf434d86890e821ab40e2800122ae31047f78bf68ccb2f1c6228c75021e2e72061c15316e2030c03c866506ff0dfc60646658002455c09f9021018605440a98179001602ec82e80df01ae01840bd817d20fa12a425790d9175a2e3464a913d1fe2306c140804103e609a4365873d0cca19e400c8075077a108420b507d8dc641362518cb4a05f1cf43325021a1b612bc6284079827e002c05d800122ae417406f80dd00c226ec64e8c45192e111c50386cb0e7a01e25b8c6f303860714000915716e24084815cc0121c1408637981c503862dc40a98179027e002c05d800122ae41740cf80cb01a2018431c80c50d121a2c3a087430cea1ab435186c90dfa3fb45038fc5204230348bf8c051212169c235826d0906026414080b516f140860a981c5033e18e431b85450a9e074c5a490210b4e2d0a810c0bb0002455c82e806104de1b74002910b00e9281e0bc8c0302f605f45d58b8b227a3fc45038c189fdb02ec000915720ba067c03080c50d1a1cf434d86890e821ab409f800b1882436c5fb8bbd18a2408489e917296e305e409f800b017600048ab905d033e037c06e89bb18062f1c6228c7502fa0ad45c5913d206a3062379c13f017600048ab905d033e018431b863b029e2e2437981c718221e5c15b80c50d121d043568b711fda41346044fed96e200048ab813f029e02ec37981c718221e5c15b8b8920ba067c31c85151fda3f14602902f17913fb609f80bb0002455c82e819f180640bc5e34b71817600048ab905d027e2e240cf8061029e1bcc0e38c110f2e0adc062868b0e861b2431c817902a63fb45b88c989fdb054c31b863b0a5614cc2b08a569823002c00080bb038e40c409f80df01ba26ec63240798cf201e2379c001027e2e248ab814f017641740cf80610c7207041358339056a031437986890d161d043a187050d461b241df8159002609bc6088c9919763f148304c11800204fc00586170c6e18f431d85150dc6191411d857514b12e2606f80dd0c722e248c18c99233e17225c4c9bb1932129c64b46f382f200048ab813f029e070413582b5067202ec82e819f00c218e406286890d161d043a187050d920efc3798c9919762dc66048fc502f605f46538bb11722169c7f8828104d91bce13583390a2a1b8c32286370c762252371c6391fd90efe09f800101be037431b85eb137617c464c8c03193a40ac64b426b8c7231d463f8fc50a2a31da0a7d0db0a2a313209fc0bb0002455c82e819f00c20efc371813f17e22f6c60882b7018904fe5b883bf0002455c31c863b0de6053c1358a51027e07146208c85171231be2d38c76827f18e4379814f0c7609ac528863714aa04fc1df84050176185c30781c70f2e172c2cb8a4e84d71bcc0a7813f16e2067c1358c6f038a45fc2038bc298df1bcc09f86e3077e02ec000915720ba067c030907d18de031283ec26b0de641f2135c6f302a209aa379c13f16e20724379414f829e04fc5b886e3077e02ec000915720ba067c0309093018a31bc0e290e198820adc6424c6f8002455c05d81c718de1e5a849cb71033e18e431b86890e821ab483e859322fd41f634487410d5a04fc00580bb033e18dc31d81c720622fec826d04d039904fe5b886e3077e02ec000915720ba067c030813f0382424c6208c85056e031434587430dfa2e2483e8c76971302ec000915720ba1b8c0cf806116e20efc6428c41056e031406f80d10c722cf62408b3d078a31ca0a7cb71029e09ac0e481b50de706dc54a86f284d709ac0e28b8898df0adc7cc4b8984d607040059031178213e4636426b82f22dc437183bf001602ec000915720ba067c0308c41190a2ffc15b817b02fa03145d38b870d1644f47f88743182e0a0433086c904d52dc637183bf001602ec000915720ba067c0308c01018a1a2c3a186a30d9230445b881b5037232b45c48c6f02b23e64009810d021e09a45cb8281047643e45dc828716e531be0dc81b50002455c6374cada0ba18e431b863b18de29540af810f226931be19c8f98971305e405d800122ae4174371819f00c20efc60080c518222dc40dc81b50d161d0c36486a30016054c7cc8b8918de08ec87090ef050209a465681f3177143be06f80cb01a218e431e80af016a008c02b8481092d438687784f916e531be04a817f21de13e45cb4b89833e000405d915720ba002c37183bf180201840628c1116e206d40dc8f9922321a2c3a186c901be034431c863d047631bc8a9917722b632b41408ff1171244fc24d4cad817600048ab905d04d209b40f98c23183e169c8c94c6f81ba000400583bf0176455c82e86e3033e018460080c518222dc411d80cb0c7e18f404a82a518de076c302830498df00041df80bb22ae4174371819f180200f488c8c6f084210cc2178cad191a13b42844c6f817600048ab905d0dc6067c03083bf180244c2608c3bf0176037c06886392136120459e83c517c52dc605d800122ae4174371819f00c20efc60080c50d1e) (ReplayFast.packedGroup 6 0x1454000863b18ee328c1cb87d9207631bc2b08c050aa61f8a637cfeb05dd2e261be8515000218dc31d84bb0cf10df600086390c7a0df404984bb151711f4240802b1fd90df61be82b51fde14540d58157010e018431b86f31946043c07984a7018a1a24345868d0e821d0c39e86750e0a1a8c36486bf02b22a2c2f585ef0be215f48108c95137630c419581f504612a2e65180f301aa033c25f8c95085e2a2c637826886fb14540d580870c720df45c48093097600ac240507d850a24b27f7c06b02ae000431c863d17120ad47f78093097611f42408fed81c60f147f6849e9fdf14540d5808700c218dc65180f3094e0314344868d0e821cf438286bf1fde17ac2f785f10afa408464a89bb20a230c2810c4a701e610bc7f8c52b09b13fbe0438515194603cc0d58061094e031434587430d921a8c34487410e0a19d4035800101aa033c25f8c95085e2a2c1348c6f02b204240a34a8b80c22a2a637c1790c7a0a0463780af016a015c24b4c6f9946129c31b863d0c76126c5c68099148a14b42694b898a2a06ac043837d178a030e06190da86fb18ec6518c47094e024489d827f017607bc5c4415782aa055c1be8fef05a231bc63f4fef800218dc31d8c6f073631fa54bc02b01c519e61cd8c7686fb0df40438639152e024c25d847d09063fbc15482d118f619e41354fef8c7a2a5c0498639097611f424083c5093e00ac00080e31fdb03fc8914a9786fa145400086370c7643ec63b437d8a2a18e431d833906fa00a4012802b01b2036c13f8a9698df021c31d8339189a024489d82cb178a09fc61a8ca703de07e415c8c1f008232c4030863701e6128c1c080c50afa1a2c2f78743097e19848768c9886fb14540aa80870c760ce41be814f012244ec165827f03de2e245e2c63b01220b2c13f80370c7212ec2404b8980c218dc64a8ca3186212fc07984a70572281e2f789558afa0e021bec33902aa030e06184b10a2a021c00086390c7a02ec04984bb08fa12042418037078a127c1be80fd0dfe038c1658c488177018431d8c471946024489d82cb01e602ea061c4b10a2a021c00086390c7a18ec0618093097611f42408483006e0f1424f837d0dfe3124165827e8dff021c33cc0f3085e1bfa1bec63b05520abc071827f01fe30ea061c0610c7630146238ca301de024489d82cb017709fc2178c3103f20ae460d800b818a01044aa40018176002c0798be9001603cc00080df01ba18e431d80c3036e06e41be90d90cf219945038b8918fe329c65d83390b992e265038679001603cc1be90d9018606dc31c86370c762e245288a55178a19146374bc581ba037c000800b01e60df43328cb49713030c0db800b01e6281c19c8c7a940f000400580f3111f455c624467986fa002c07990d919460df406181b901ba037c000800b01e619942c99157029e06dc13583390c76169c44746659376325a1dfd0dd19750df606181b9036a002c079837d027f13e465840c3a342002e00080bb01be037431c813f00162f947e289bb2135002e09f80bb0002455c82e819f01be037403080c3001606d40db81b916e22e24062868b0e861a8c36486fd077e26ec31c83bf1f8a2ce403c8fef021e057c203c339167d01e65e8807919090efe5e38c4518ea01e6087833902bd002e061813f017600048ab905d033e037c06e80610c7218dc31d83bf038a070c5b88079001619947e28679140e1a8c3a1868b018a2f14889833914aa294420385cf1819281e0ad815d021e0ce45e1467981ba037c000813f038a2dc405d915720ba067c03090210cf20312005c079077e0714061813f0c7218dc31d81791fda002c5038fc522260ce452a8a510b9e41f2503cc9f214212a486c400b82f23fb403c80dd01be000409f83bf038a2dc40e180c3001602ec8ab905d033e032c0308639018a1a2434587410e8619d435186c90dfa3fc45038fc51fde043c0af833918ee442c8169093800e01d27f7cbc3179224248164a0798ea0ce45034fed80f2037406f8001027e0efc0e28b710386455c8108fec80f3037406f8001027e0efc0e28b7122ae26ec622866518ea0ce403c43bf8002455c7f783bf01ba037c09f8b710f2e0adc0059061a06230f27f7c3bf0002002c09f8b89018602ec8ab905d033e01840628fef20621e5c84990610c723f1405d800122ae41740cf8061018a1a2c3a186fd0d121d0433a80c321c240b463350e181be035c03083bd000e460420b5093827e3192830c00122ae30f27f7c68b0e861bf436486a320ba067c31c8fef02ba056c00a9061067231d46428fc5205a31da830c68f0e621c546208bf7189a314432285350aa631227f7c19f0196034431c81791fde3fc48308c7517fe3f140bd817d18ee2e9c5c385a700a611b424180b0a0c318e431b863b0672281c52a8a511f8a3fce32290609fe330346428ff306720a040af801304d13fbe31c8637188231346288c118c8a23521dfc001027e2e2405d915720ba067c06f80dd00c20efc608870b03821b9c5b8837f8d260312061c13f0016000431c80c303720dfc7e28b43173b14545a346f3979a14545e4459399761454371437f84823192061c13f0002067c06f80dd0c721bcc0e281c301862dc42c98b9d0cca3f144dd911306722f14203837e978b2f442578bc88ccb070c0e2813f017600048ab905d033e))))) (q (q (q (ReplayFast.packedGroup 6 0x32e2820c2b7012618e41de801708fe09bc24191730b7e13527f8c6391f8a32642178cb094af03cc65849178afe296a3eacc351976185c307863b19321bfe2d0867d8b0a296a2e0c2bf22c5030e0618b4688bf44fc04d845f02a3054400c40c3818619f437f87d5122e170407780f318f644d400645c18dfe030c33e87d5122e321415b91830356021c03080c50d121a3434887410e7a1c5c38286f70e6617040068c5504d631ec2eac5330bee3fc42ea45c18186460c04381ab0dfe19f43ea8917190a0adc03080c50d1a1cf437b86890e821c142e090410c723f1431b863b0a66298c52b8ff1885e41dc2de8ff0a0ef10bc049863920ed170604381ab056e054c2e0904198f640c463545c18582018406286890e821ab431c8fc50002410403080c50d121d043828533085e17047f88a978c1e18dc2de8ab9167e2ca457290310a0a18ca48bc1ab010e0ce448b82c122fe245c16082b5230601840628a970d121a3432287410e7a1c1437b90ec922f18e47e2891701e632d432290e101e618e47e28c9721ff15fc65950e18c2e183c31b863b21c1245e15a8916a1db43b431b863d0c76182462d894514c943b631b863b14c618e47e28093230618f43048a650b7a17dc62b842f20ef3fb41de852b22f611fa54bc6370c7a18ec6308cb50a6618245328a5f8bf232f248bd18300c2031434887170e6618e47e286370c7a18ec48b864514c6297c2de860514c9297e2eb85f121d9245e8c18061018a1a243a0867500da18e47e28c9f196a10bc2e0857d047207dc83b8c228b8310bc2e047d58dfe19f40618a97122e1f5407880f318f60b0c62d47d5818619f437f8a97122e024c31c80e109020f141de82a9230606ac0438061018a1a3439e86f721fe030c642806104d630ac3ea8c72922f18e47e2825b06d60ce4169860f0c2e168431b863b122e191452f8a630b7a0bb453249178c1e185c2d08917187145d607780f101e631ec62d9135a076301a54bca972269295e63a903b1806158452b4c6598ea0e5c1d48c64a08331d4820903b0aa6300a89ac0010c6e18ec1cd8b3ea08318dc31d8c75072e40ec1ce81d118052a5e061867d0dfe0ce48208a96a14b0f14825c0ff093d410632286370c76298c30786391f8a185c2d08a5f0b7a299431e8604952f30e430786391f8a185c2d086391f8a245e64f8533122d247e54b8480922f18dc31d8a5f0fc7160c65e46ff800218dc31d891f0dfe455c8258c408dff030c48f8c850cfa024c8c181ab010e18e437f891701c20aa416482bf090209ac6158c55078a161407887e318e5245e37f80c3123e321433e80010c6e18ec82089170b860ac415d8397184e0ea461449178c72024c31d827f006e11fc241827b0502183c7e286170b42460c0d5808700c218f406286890e8219fc382913f226a12448b180ad0c1245dc2968917214a135c6198585192d245e2df85c5214e054c48b4c858f2e321237fc91f188231bc0618c51184a0aec0a7867d012618e4070847d09061bfa48fc67d0126030c8c181ab010e018431c891f01c20aa424083c522ea455c160814f188630ec021842901e244c28bac67d012618e448f80e1090200dc154863b22ea0afc13e917922ff03c40798c5aa2f3030c30786390cfa3f1430b85a1012612041e2847d230606ac0438061018a1a243a086750df619148bbc6370c7a18ec24f8609015a24740a98a6314be16f4532491d8c6e247237dc061193e1bec64951758cfa024c31c891f01c211f424182a9029e1bfe37f8c48923f41048ad891ea2e718e47e2863d0c0a43b28add1571671454e2bf8c4ea08303c407380f31892316c8b18b8e923f030c1b585c30c1e18e433e8fc50c2e168404991830356021c03086370c7a18ec06286890e8219fc8208645167209ec13f8281006e11fc241891f02a6298c52f85bd14ca18248b19135227f00f404f491f89060a0403080c50d121d0433f860f0c2e168431b863d014244d48b180ad0c12247648f891d0b7a246a89acb8f16fa2e2c21791298b0a1702820c093010e000431c863b18a209ec13f8281006e07e423f8c2309064104020809f1729442e2bf8ca8a1db18dc31d8a630c2e183c53285bd21c3165c52f50dd9956185c30786370c7616848648a5ea157328c31b863b0ac2301452bc55314ad277e030863b012244ec13f8c31005200dc0f781f90576306c06280410d120e043a0857d13be4322365cc210d95426e2c18cb8a03f03c425586a68187030c5a34feb894601841e08fea9fdf18dc2f7857d094603cc0438061056a0314345868d0e861cf435186c90dee1afc4848fed193226ec8288c349fdb01847f5c42f081931be000901e979f0a048554b8980c218ec89d827f186a07e415c800b183d0df607880e71705055e07884b10b061a9a061c15705a20aa407080d30a2a18e4061826b18ee31ec23e84830dfd030e0ab82cf058a0aa407080d30a2a06ac04380610c7218dc0618b431f8a11f42408483078a0df42be85e50be22e2462d8c97191a03c42588bce971306ac043806101e6129c37f80c5190e1a2421d874115171c1426a437d8356021c1be8c5b192e323407884b10fc710a42e0437d8356021c03080f3094e1bfc8098c2e8187055c16580d90a2a06ac0614157800218e431e8b8902ae024c54541578c6e2e242f5815706fa) (ReplayFast.packedGroup 6 0x15142fb846a8cf302e406184b90cf231dc8188c668cf319e405c80c3098232140a884bd0c6e18f431d85a714c62a5c52d85c50c0a298254bc6170c1e165a33cc0c30972038405c80010c6e18ec33c84a1010e02e406184c1190a054415b806102aa0314346873d0dee1a243a08705085e18e431b8feb0a8a153c26c85c5152d054606184c1017205447d79157001a31027d7c0c3098218f40a88609085e02e464284bd0942053430b860f0b421fec35b815514ba16145328c2694bb18ec8538a5c8d6f290435b4a458bee3ffa520c2b10576309a3fdc06100e230ec612858520b5054605c815122ae418462041518172030c2608c85097212f425080e101aa021c00080610c2e183c2d087fb148228fc0a885c11882309481d82bb22fe3ebc337415181722e1c0a8903b03422de251fc63d012a121c24d8a3e948318dc31d8c47219231dc13d90a7072e0be452e4a3f8c6e18ec5208a450b9628fa3fdc0b9018612840708087000218dc31d815502a61fec38381510b8231041cb83a91879054605c80c30982321425c84a116fe05445be47fb8172030c2608c85097212846238c3102a30aec0a84707807a121c04e86810e861c1c1b740b9818600043fd80f3017228e28c5c32b191b169c4e84a398a5242ea229c4bd192d02e606187fb01de039c0798b8f011a03c462d917b0672039400080710c72185c30786370c76101405c8549231a43c48c58cb50b4211f46038c330922156c2c28c8d08a628e28c6c06d0582038a05cc0c3097202e28c5c40521e21bfe6518cb50b4e1bfa8bdcb8f0b82312287fcc510b822e52878c6170c1e18dc87840b98ff603cc07380f10172030c03091531946316c5c783c10b82312413687430dea45ec87f840ca2f703cc647c435196509b635186c90dfa09b237fc4050c2e183c31d86ff186519760498639097212041e283bd006a00ac32e4c8d886610a4647465d810e00040308c33191a07d4021842900ee19d43a0865d0032043c0a28bca8ff718e40618637000240fc3fd504b812618e424083c5005611f431e82c12096038a3fdc0c3000218e431b87fb094215324ddc2cf1375408e1cf8a2a966b185c3078637058a17bc857859c8ff71fec15a81a90186021c00080610c7218dc062868b0e861a8c36486fd166a45ec1369022a2f72cd406180010c7218dc88ad0930a9943d631c8637000215242a782cf21ea327616086370cca26ec2f585f109b2111c64e510b80c22552503c0610c6e281a849c4bd0982327a648c42f19452cd63fd82b5010e06a403080c50d161d0c35186c90dfa32441368ca3085e021c0d48061018a1a3439e86f70d121d0433a8b2d22163fb2596c061212511ae2a784d884db0ce415a81a9010e18ec48485a708d609bc3f4826d0906004c0f9828102b205e404c8b2d166a015405b5013a192404a648c0c30c6e18f4648917b222a32ac2609181859e439a8bdc7fb056a021c0d48061018a1a3439e86bf230230c48288583195132463fd82b5010e06a403080c50d121d0438280c3000218e431b918b0582445465584c10bd615242f88ca30a9e324288ac7fb056a021c0d48061018a1a2c3a186c90d121d0438286750672030c00086390c6e18ec8bd842f06de120c2308487222a1fa4136854d0502033c26080b31729462e20280c30c2e183c31b918119561304878c2c521e146063fd82b5010e06a403080c50d161d0c36486890e821c1419c80c322f6000431c863706de1184137854d03ea130461c517b800218e431b854d22a7130465a436f8c7218dc217836f09a51fee06191530ff545e62528c48a2a718e431b8001207d1fee0618001226a45ec8bc82bd0352030c043800100c218e431b80c50d1a1cf437b87fb22ae311c5bd918092a300044a84b7ba2ae31248a98fea8ff745e406191850ff62dea811cfe119292dee5bd80c29833000431c86371fc230ba5bdc0010c7218dc7f08b408ff70af40d486b7810e018406280010c7218dc5bd902301221a243a086b70c7609ec13f828103de07e43fd8c0e96f7024403080010c7218dc31d85850a9a038413f845f83de0e020a8c091010e018406280c3000218ec15f91510b8209ec13f828103de05448578c950d161d0c33086890e8219fc043806118322e2c020845e82a3021c03080c50d161d0c33086890e8219fc5bd8041230e30c45be83c102a1461e0308ff096f71a2c3a186610d121d0433f808700c2306c5bd83c1007a05460a8809aa30b0af404381a900c20314346873d0dee000431c8637188e30948bf91819fc231128bfc5851fd631228bcc0c3226a00048bc917ba15e42828bccc51012244ec1b585c30352021c00080610c7218dc06286890e8219d484a8fe1193d425684a842f19694256048800100c218e431b863b00ee00f4020854d172a308c0709094a2ef1a3439e86bf18a2024489d8c3906d6170c00080610c761a9415f81f104fe08a40148033065645ce0a28bd0926b0cac49a5163855e0ae4613513f8c6e18f416590e6a107018431d8c2f188a02441659082a26b18e431b800121c143b631c863721c313042a64ff18b0a0e0252bca57010e06a419c8ff094cb18dc31e863b0bee182453290418b9629827f8c6391f8a3fc465d8c9909660adc03080c50d121d04346873d0dee1a2c3a186c90e0a32c48208fed0afe)) (q (ReplayFast.packedGroup 6 0x2aae596846892ab021c0d48061018a1a2c3a186a30172000431c863b12aa0ce40af8a4f0212043c2c2917292ab021c0d48061018a44a48bb440b8172021c030863908162e245c98aab18fe30ac63a81ab00de3f1463b8c4b0b86321406286890d161d043a186750dfa321c1de8017165a10844aa4c4b800218dc16285eb0bde46742be8c811882111c1599190972718e425384a314f12aae0d48b89081602e4043800100c218e431b863b1726170c062868f0e621c54411806f155630d461c864514aa209429a83390aa630945fa82bf188704140714aab8c723f1404381a900c2031434587430dfa02e431b863b1556310c824833914aa312c0d4808701721a2c3a186a30672057c084806f000201e60a38078a0931a3c39887150d161d0c37e81a90172021c8cc9176988710840378087035201841de801712ab255420c4aab8c723f1434587430dfa1a8c0d480b9010e18dc31d90e715560ce452a815d02f2310c625d02d2335310e0008b2f209231c2555c6391f8a01bc34787310e2a1a2c3a186fd035202e404380010c6e45dc8c986450a6a2aac2a88c43057e277c8ce8469099e2c12621d0db189611a42258485188541260829048904718e430b860f0c6e18ec64c8c9f0b42191457f8a551606208c2de8339160a3114656c2bf23392e4e0d480b9010e000403086390c6e18ec87882c50bd617bc0378fc50be215f48ce8cad172630d461b8c25088e0ad419c80c514aa422c3444b93835202e4043800100c218e431d82b9018a1a2c3a186fd2322111c6548c4f08d2121c19c8b930fc203fc071519180c2031434487410cea01dc0028380995b06a40438061002a32b461a8c37088e30948c882b50189467631d809104f60bee17d80e2a32302e404380010d121a2c3a087430e0a1a8c26c87c502b6153c5fa8179020a079a656c0170352021c03082b907012e265c48b3e990f40b42348c41090e17045c34b898942102c05c808700c218e431b863b0352321c2e180c50d161a3c3a187310dfa1c546568fc5171245d48c89199067240b452a919b8c8a329a8ccc6390c6e18f48c986450a6a132c2348ac121b6170424d5193994e313423485c1090e2e428c8c40b00c202e464384a1010e06a42e180c5195a2cdc5c484210d1a1cf435f80db077a005c20d857d045545d634587430d921a8c0d480870dc645dc4849174971318e47e2868b0e861bf405c86370c7a439c8ba8b890c8a2c0c555841315fe16f43028b04971306a425080e101aa02e40438b88a2eb1a2c3a186fd0d4606a425080cf01aa02e404386e322ee11a419c8483090a121c0ae8c93172a05e402b80b097132e24653902d1899439e34487410cea2cb2824c3b103c932b607080d5017218e430b860f0c6e18ec64c8c9f0b42191452a8b0315fe0ce42de8c450dae2c12643c1a90942038406a80870c7612ec25f8c95185e0ae406286890d161d043a1867f0d461b2437e846f08d2001c4848b9f988a170413d8b8b0502027a237c2b9019e03540438483090a121c6438b8b0b82015c6228b9f0165102e05c808700c218e430b860f0c6e1014252842f209243c42e185a1081631fc6158c850356439a205c405209243c42e184a50172021c0a6800100c218e40d480c50d161d0c351846f020a102c0498481005600d407182bf028e32b2205c68d0e7a1bdc34587430dfa183c20286170b42129405c808708163fb48ba90c90b0a11a48c7d02d090e45fe61285c116f945d6346873d0dee129405c860f080a185c2d0840b1fda41863f18c38881718e431b83c10816329c655864515fd11be252842f080a43c4346873d0dee1a2c3a186fd0d121d043828675017218e431b8b2f08de024c23e848109060ef426a90b91fd911be21784a5080a02e40438b2d1fda43242c2846f186a2fd42de87c4965f158405c86390c7632ec60691770aa62cba824c42f094a101405c808700c218e430b860f0c6e412463f8c2b0356418464285c30b42439e2c280c515fe2bec34485bf21171d04382852f09b1418625280b9010e018425d8c77078241847f585831901418637a86f70e861cf437e868d08d2031424382b320b72e1c2e08c40a09310bc252800120b6170c824808703520184062868b0e861a8c07080d50172053431d8cad077e2e2413f84f903de461c5dd505b8352038406d80d5094a021c00080610c76416c06282b5057230d461284f904fe2eec0198146a0b712ec25280010d161a343a1873d0d461bdc05d8fed0da6412606d814a8da71b4c2c18c3509f22eea061c0db028e06a407080d5010e18ec0198109022209fc0af815b0672412205dc1a90172021c00a83c102be0ce405d40b9817245d40614c6f85a231ba0a8c2d121cd030e06186390c6e00040a8854c9f5f18dc31d81a107362ffa632c639152f024c24046798be218dc31d8a630b8a29720a8c0b9018612f4260815118ea02f4000863701c218ec05c80c3097a31940a8c0b9018613040a88c7b017a000431b80e10c7602e40a88c7b072e0ea463541518172030c260867902a2003459f41518186130431e86790c1202e46428151056e10bc25c84bd0942021c0a680610c2e183c31b863b0b422a5c2d3846b018a055452e8a630b8a298254bc00100c23164864908a88d71a3439e86f70d121d04382842f0c7218dc7f58585184e) (q (ReplayFast.packedGroup 6 0x21c03086370c7a458c51cc0c50176277e2be86658c1a179a1bcc4bb019e038406a842f06de021c0308637234e031434480bb0e8215f438285e70be2136426a89df090631dc62a8487090a3ffc5c38bcf18e5030e06780e106de02e4043800100c218dc61d8c41184a0abc06291910d121a2c2be87410e8613e42f386750da21a8c5de85f100ee0b7c061803d007e0a045bf905517410dbe000836f22ae0b041bc84a1165e2d143328a39190a12bc59e4a39a30602e40008a390b992d1659784a109562cf68258ca2965f128425284a909461b8c4dd904b1929114e22989151892295c63d85cd14f718e431b863b0672191452a4a57996a245625f8c96904713046584379968a0dbc16080010c7218dc48a837903523ebc81d86f58a9a281a1bcc37906de000431b82c121bd0de648a836f0582021c000806106f22dc406286890e821c1437a882314ae31fc8578c7494af455c05c80010c7218dc51ac54d0b9b18e431d8c99189a32ec7e283390b9a329a411c9bb21ea326237ac08700c224541b782c106f22dc406286890e821c1441186f5167d208e48a836f0582455c03680b9000218e431d89bb193a31d462285530672300c3f08c4286f324541b791570172021c000806106f2208c81580c50d161d0c37e8a35188232145a4904b18ed28d634587430dfa0dbc8ab80010c7218dc2a680b9010e32ec6268a571692329a411c42f080a0dbc160915712a231fc05c80710c7218ec6268fef067228d46534379922a0dbc8ab80b9010e018431c83792056031434587430dfa1bd46208c85169231dc0498b3c8deb24541b782c122ae01b405c814d000218e431b863b0dea041407187e1104a19148b246f58d1e1cc438a852906de455c05c86390c6e18ec597864514aa14d419c855317ed0de6217891506de0b048ab806d0172021c00080610c7218dc31e85eb0be20de437a8bff020a038c0468093170e126c63b8709890e202a37ac5290dea29ea1bcc36f0582245431b85ef0afa17ac2f8915700da02e4043800100c218e431d8709020a038c04987e1104a02ec1bc80c48e1314a421784050172021c03080710c7218ec2b0870910462fdc0628339017628d63f08a3508fa12045c4c3d908a91c2631c85530f8a205c384491586de0b0400086370c760e6c48a4b49878240b253bc6390c6e18ec52a852f1499245653b89150352281c25e8c74922b2cfc1b79157122a40ac0438061018a29dc05c86390c6e18f431d9175165a2d2419c8a5114aa16fc3028a529693313425e8c44965b455c31c86370c76191452a8339167129de1b78a7703522cb253bc36f22ae245481580b9010e01840628a770d161d0c37e8b4918fe321425c8c770782321a5a4c36f22ae2454815808700c2031434587430d461a243a0867514ee10bc05c8b4906722dee0af800300ed2d268ab8c4d09721a3439e86f722ae45dc5bd8c4694ef24541b78a77165b09046314a77810e0184062868b0e861a8c2028529098610bc06a80b90c7218dc31d8a770672295488c8a3502ba057c3228c9302f2042408683c5176611fc02d83e50271245626084bf140e24545a04a07835206ac63f4915810e018450380c5122a29dc15a8c6294ef0dbc8ab891518791bd60e485530ac21bd2503c915085e12ec260836f0582455c31b868901761d042be87050bce17c426c8c6d187a318c4efc0b90c7218dc31d83390a5e295248ac24106dd208e5ff82b517ed1bd631c86370c76293457a8aef04ca0de462040bb8d1a1cf437b868b0e861a8c7f58fed017631da1d4c0010c6e0b0c31d8397075240ec5fd45c9a0d203121b7c36f000218dc16190de86df0dbc63d836f0172000431c86370dea12842a684a10c7224548c18cbb096612bc2e48822922b128431c90f11f8a404465846f58dea0dbc4a880b90c72185c30786370c76035407084bd098212e48a984531866328c2d0858515f6293c57f85a706e216fc8c28a7715fa206617c827a8deb0dbc61981a9010e0dbc37a8a07017218e431b863b10323f1465a8915067229447f98a54922b18e47e284050352021c658891521b60afc4ef491580de02e400086390c6e1914412891501c60afc6244915829a18fc07f810522f6301c0cc817d1229206605c80010c72185c30786370c7616844118b490b0a206457d8a4f15fe0ce432285bf189a32b457e4a07800218dc87882c50bd601bc8ce8c3318920ae40fa8a068deb06a41b780b9010e018431c86370c761bd42e180c50d121d0433a8cb1196a191452a83391892454434c8c1c8deb06a41b7808700c212ec25f8ca31866325c1e082b9018a1a3439e86f70816323c206440b8b0632ca1b7c40b06de12844a8436f86de30ac20580010c7218dc2a680b9010e12f426084b918ea321463b858507823fac64386f50e861bf21b7c40b00020dbc25084a50952128c59a86e286df102c00086390c6e0dbc2a6495581220afc071446f812611f21b7c1a9081602e40438061097a130425c85c3018a1a2434587410e861c1437e846f185e30c461c83c1231e0dba237c08703520184062868b0e861bf436486890e8219fc25c84bd01c2035405c863b12aa10bc8498c9508de11b423485a7000e2e7a4aac08703520184062868b0e861bf436486890e8219d430784c10c2e12f42d084b901b602e44aa8c9508de) (ReplayFast.packedGroup 6 0x1fec00086390c6e1bd400685c3002a0dbc31e8609001602e404380610c76000c6428c2b080e17dc5a280910afa3ffc1c082812219000e00685c3010e018406286890e821b4400a836f0c7a182405c86390c6e18ec00185f7160a294c01dc37105c5000e29a8091001a170c0438061018a1a243a086750172002c1b7863d0c12005405d806f0ff61b8c0018077084210ec8848c928007021c03080c50d161d0c37e86a3017200ec0038003007a11a40ad8667172a120c0bc8281016d14d600685c30c7200543fd80010c6e153429a47fb802a0dbc31e800d0c12002c05c87fb22ae40ac20381a91211101e31c8c8518ea31042fb8fc5080d24260438061018a1a2c3a186fd0d921a8c34487410cea455c1b7863d001a182400580b9029a18e431d8909097a1734596846c921318e431d8c9f188a17dc19c8a528ff700541b7863d001a182400580b9017612f450386390172002c006836f0c7a182400a80bb1f8a170c07080d5010e018431d87fb190a31dc2fb8b011ffe169c140827b18811fee05c800b001a0dbc31e8609017612f407080d50c7614d413d87158502199e04380610172131c8004535810e0184062868b0e861bf436486a30d121d0433a836f0c7a0034304800b0172053431c863b0b9a0de4236c6e318a245944848a3914a6133423443798c7218dc2fb8645160902ee30b860f193e16845a2401586de18f40068609001602e431c863718aa315c63087fb1f8a316405d895118ba191400a81a9010e018415e80c50d221c5c399868f0e621c5434587430dfa1a243a086750172191429a85d709a2133c55540bb86de024489d8c27057a06a405c808700c218e431b863b01c212f413f8c5d03de19141c08015960616f4582400d800218dc31d90fb00160dbc00680c3097e2d02006c00b001a000431c863701761bd4005800d01760dbc05c808700c218e431b801518ea30ac7e2913f055a31dc62080c503ea1a2c88587430bde179435186fd01a603342f88fff05020a141418b87182e015405980af090605e4236826302b900561b7863d0c1a021c030800b001a0abc062868b0e861bf435186890e8219d405d80b90c7218dc31d85e506f20ce451c815f14a6005400984cd221611a433343798c6e002c00680bb0bd60b2c1bc8447189d02ee05c808700c218dc07084c1097e281c6178c7505720314344868d0e821cf436886bf017615f42f3894f8be2131c17140bb985e01848289082801b0dbc04386370c7a315462b81a9097e44fc4dd8c3b184e458c0fa910b0c1a1792005c36f017218e430b860f0c6e18f420280bb0c12002c00690090b422d1435b8c270b0a207e4a78afa8017002c00086390c6e1bd405d8a4122ae40ac05c836f0c7a18243fd800b085e021c0308639018a1a2434587410e861c1437e8b2f190a31042fb8b49103e13545d48c76965f02ec52091572056021c03080c50d161d0c35186890e821c1433a80b906de18f430487fb001610bc0008b2f067228e2597c6390c6e31442fb8b0509b219142a78549189929061b780bb001602e4202860f0c2e168431e8609000218e431b854d14822d141df806b165d2d162fb86b6965f00040a583be9483101430786170b4218e431b8c55184e318462e81518c8a161457f40bb80160dbc31b863d02a20dbc00580c3000218e431b86f50175030e31b863d230102ee217836f010e018405d91a71fd102ee1b780c30176458c1568c2a8177030c005842f010e018431b80c506f22f141658c2d01750de60438061018a1a3439e86bf0d161d0c35186890e821b4433a80b90c6e3094620919100ee15f400180050bca057c11485f106da0b8a061c36f18aa30ec5e282cb165d002e1b780b90c7218f400591570186003430487fb06f206a45038c85188212e42fb840798ee169c580437981720dbc005915701860034815842f010e018406286890d161a343a087430e7a19d435186f706f2101c51cc0b9010e01845bd47fb8c7218dc31d915918c2294452a86fb8b7e294a1bcc63d0c1218e431b8c41187631442fb8b05160219142e58c4d1fd612e462340c381c2000431b863b09820de407080010c6e18ec1cd80c288d7317427c8bbe818712ec070836f010e018431b863d0186469c51c40c38976002c8ab80e106de021c03086370c7a310461d82af1471002e202836f0172185c307863d001618242d0846b0352321435b85f70186315235bc6390c6e2c1458085cb15f911ae1b7800b017a0dbc00586fb0d6e096c0438061018a101430786170b4218f4304842f14821fec61a8c2b187212e419c846b21922972520c25b06de1bec05c87fb185629ec61c47fb810e0184062868b0e861a8c34487410cea02e40a6919100ee16140018c8522ca057a37dc5c31482402235bc63d0c7e0dbc07080d50c760534217800b0ff609ec13f81f9054e00dc202808700c2031434487410cea1c145a286fb09861adc84a46fb885e101431c847f0906124426a85f70df51fee202860f0c2e168431e86090ff631425a2cc2722d631840f891868017038400086370c76130400583798736281a005c0e1000218dc31d839b0015030e000863701c2437a005c4c1085e021c0058c3518fe0ae484d9190801712ec07080d5085e0dbc04380610c760de4061827f03f22cbc6158c55182e0ab40054b2f86de)))) (q (q (ReplayFast.packedGroup 6 0x1bdc83b44b18006000431f86390c760b1433782c50006000431f86390c761b4c44786d30962000c40f89150c6e0b143f185ea922b18dc16286d30bd612c400090f100de0bbc2e3481f8c7218f4047808d01262dd424d870917cd1f8e000830123191b4e001881f0da61f8a40fc0030982102c25f84a101aa253c16280610e2a022415a80c50d121d0433a89148da7000c26084bb103e1b4c8ab80030982102c25080db01aa253c16280010c7218ec4a8895702ee00cc11c857d01720ad47cc49518da6455c00184c10816128406780d5129e0b1431b8bdb056a0ea405c8483090a121c2be8be316ea179c02b82f501651b4e00184c10976207c00184c10816128406a82c5000218e431d895112ae05dc019827f0da60ad451ac2b918491b4e4a786d30171254600184c1081612844a78bd7057202e4484c58317dd12c61628003000218fc31c863b096219be5f0808f206e05dc01381130cde000c893912a8963253c1628003000218fc31c863b121212c4447cbe9101f023c81b8177004e044c337c88f01c512c64a789090006000431f86390c7612c433789bb17ca023c81b8177231a044c447466f8c6e0b144a789090bde15f433782b504b6000c39780610c7218f431d90f11f8a2544047808d17ae2f9c24d84a308c21f74407837b2051254631c894f121243c47e2806f096218dc16285eb0bde15f433782b50112000c0008061166a038c2058b93020a031434487410e0a25446188ca9088e46424a8c5f1129e000c39784611f4213542238cb90aa6302a258c637058a253c48485eb0be219bc15a80890006018431c84a5085e254420580c509621a243a08705204213545f68ca70906023c23e494f8006000407780e701e6301c5c7818717d1242600184c1081612fc25d84a101aa19bc15a8089058a018406286890e8219d448a89090fc52456001800100c218e431d8be502ee044c8678baa9213000c258881f97ce329c4ab90b68cdf0b1400180010c7e18e431d866f22ae2f6c047903702ee044c40f918d111f03fc082819c903f000c5ed8957177a023c26084bf189a13e438a47fba07a19d232ec003000218e431d8be11882023c32e466f903e0b1400180010c6e19bc87885ef0bd601bc202857d233a436c6248c25189e022c25182b9088e42bc20591908cdf207c162800301aa12ec26084bf0cde1c54333840b05721fea40fc0e701e645ea3fdc4a1058a000c25887e397d2208c3efc95709f22f2a38ac003000218e431d8be50cba3112337c003000218e431d8bd70cba3092333c003000218e431d8be7188e197684681768963000c39784610751102e0d681b1179a255c5f643a9811610bc0308637017203142be86890bce1d042f88a8a81730184045866f1fd5000e00180f101e6316c05c800301de0ea21b7cc2b190a18e430b860f0b4231d42c28afa81cb30e43f18c9e8173000405c800301e2039c07980e50c72185c30786370c76316c63d8cb522f60ce453d8a5114aa32c42d385cb1946293c7e284b9167a1682072c00301e6039c07880e50172000431c863b18b631ec5c7917b058a0ce404687df01c60dbc1208c6a86df12fc48a86390c2e183c31d8c330816167452740038006199a05ec39f144d00ee2a68c7e800702f401d8003000218e41b78c971f8a328c25690ba86df0dbc01d84a10186000c25584b11946197465845c7898e171a05ec0bd0ccd1bf61cf85c68df718e453c46678076000c31c8cb5096612bc29acc971f8a328a236d08118c102f601d836f017645e486d84ad226a313205dc4a1227d00ee1b7803b017a31bc01dc00318f600ec05d800306de02e419c86370c7618e452a8a510c7a182437d8cb4880f17d4582403b8076455c0018c488177000c333808700c2101c1b7803b22ae0dcc062868b0e861b24351888f18f6000c1b780b9010e18e431d83390fc2057c0ae8013021a05e41348281050a0a0c5d78b8f183a030c02c80cf015d00ee0018667080e021c030846d0b860314344868b0d1a1d043a1873d0da21a8c35f8535017631ec05c80030b8618e431d833914a2436401d8079958e30e201dc0030cce021c05c833902be042431d86390fbe18dc52a800100c2414401d80788177000c63d853508da0dbc05c863d0dfa30e460c80bb18691bf60018667010e018423685c3080e0dbc05c86fc807718e431d85cb0b8a00ec52846fd8c7218dc31e8c490c1232d437e857d21721ada37ec091018a1a243a086d10c760e040f784c704fa0a0416e4535800611b41b780b90a691bd613e82811ffd14d63078617080a168431c86370c7a30cc3048cb50b0a207c57e446d8006199c043806106de11b48d380c50d121d043688535122a101c05c8637186631ec0fa910b129e1792333c1a918f514d6236836f234e000c0438061186631ec0fa81a908160e02236c407000618ec6198c4918f60ae404882cb04f606a438a440780060dbc62d40bb8c8a181c31c86371606185c3078b050b7a00562cc8afe8007000c25284a909462e4c89a86e2801b0ce419589ca801718e483f400386de003405e836f0c7a0034304800b0172000431c8637002a1fec0019157080e02ec1bc8a348177003400191572056021c03080b900160dbc31e8609002a101c0d480c50d161d0c37e86c90d461a243a08675029a18e431d846c8007) (q (ReplayFast.packedGroup 6 0x7d404480610afa442c82884ad0d862f3438b832b20e9199649a8bc6875324d45de41578172010406180b902ae255c23e804106fa458c1d482cb077a197e61885d7926a2f2223ec003000218e431b854d08150df600080ef01e2421c1be43bd878212ac04591630002255c03080c50d121a2c34687410e861cf433a86610d7e0ef423e84b18cbe2eea23ec6390c76023c0008177022604244ab806103ea006401f8b970656401a1dec6390c76023c000817702262e845888c2482af02e4020800317ce030c020800317ba000431c86370a9a000c5eb808b055e102c5f6815717dd0ea620290f281730104001800100c218e431d80d501c2128426084bf129e102c05c81770066044c13f8373075232545d5808b007e3fea1d4c0410c76038406a8639000202e40bb803304fe0dcc08980030982102c1d4857d07790dce8d3837318750ef651c8cb31892328c62d8089203d0ea631b863d0cc90ade4a780611742312401f917c8173000c260840b129e12fc25080cf01c2035400080610c6e2f745f38be917da2f94157808b075202e421780c509061214243857d0d122f8c5ba85e70e82015c05985f10e0a0a0426c87c521a6153c5e9839d03d50106001872f0002018431c863b096201045f0912b190a023c0bb9105006a0ef404482b70b4e31dc7e2848118ea128425c894f18f631fc21781af22610ef6020865d057e3102020c4b1000218e431e8041077a455c16085d70a6a024c23e8481214a46321dec0410006000431c863b077a19bc0498fc509022f9401a81768cdf0ef425885c30082000431c86370cde175c2a6869c8d8301845e88c51187206b4195901b14811a7615f86390c76023c00081770212255c001872f00c218dc20587df0fc6436c37d8c31179207d4322832b13ae050c131869d12561cc417486c1143e16f411847e38c7218ec047800102ee04244ab80030e5e018404584af0b4e30945de832b02861a74398868f018a03bc0738bf7030e2dfa3efc003081618e431d808f000205dc084895700c2314465d8a410112460c34e87310d1e1f8c062466f8006000431d8be50a6a01bc04882bf04f60bcc07143bd8082000431c86370a9a183c2588617080a16842e180410006000403086390c6e102c337845d0126120401a83bd078a3f945f18bf117da430421484b30c8a103441a86f70e7a1a344a780c48cdf12c402080030e5e000433787df12ae175c15f84d3101e169c529d0b7194d203e4ab83be8fc703bc07389508cdf12c420290a10006102c2e180410e5e000403086390c7603cc3f1808f12ae05dc2eb8109057e134c3378089018a1a3439e869b148213e482f47e381e61014850800317e22f5c5f385850171175e31f86390c76203a29ac00320d90106001872f0c7201042eb91570fc6295c62485a70a691f8e07080db09621f7c31c863b01aa00040bb80330472185c30784050b2d1f7e0018be88baf000c02087150816038406a84b1000218e431d85c30bae2fa44ab81770066042413f90d7129e199a38ac0e101aa000c39780010c7218ec8a984b917d2328c0bb85a7006609fc62445d78082000c5f487df1961134e3078617080a1684626888f0fc5010607080db01aa12c400180010c72185c307863b09a61c542058a5322ae300402081770066044c11c85d71f8a165a2ebc57d22ae3004001840b01e6128439780610986104c52a8089018a1a2434887410e2e19d43998a790b4e1bec65486450be6175a53cc0f300c22ecc65e803f088e01d252ac63d0c0a18dc6288c4d189e19142f984471575294e00184d30e2a102c25885c314a51c5607080d500061cbc0009093215e12e438a85a71929294e07984a101c2035400080610c7218ec020895702ee00cc084827f0cce11747e290db185e2f1c044832b20cd199e25080030e5e01843338089018a1a3439e869b1482169c6188669179129060308bd10cd230e2333c4a101c203540308667184a2ef4045832b018a41ac84f404181e6128407080d500061cbc03086390c762f945f88fc521ee2f9c8a885c104f6022c5ea8b75050203140208487215a027a51cc42f01e6128407080d500c202e43338bad011200fc89844d38c1e12c4369807901b618e431d80d5000205dc0198617080a03842cb823880f318ec07080d50c7200040bb803304fe04244ab80030e5e134c25c8079122b06b45e88bc90ba3169c5de4079980203cc25080030e5e01842e8888f01120314346873d0d3601e4030858517a219a619581428ba3101430786170b4203cc25080e101aa018431b80b9195630c43338bc903ea02242e844d392ae183c20286170b4218ec07080d50c7200040bb803304fe30040848035206e05e421780f30942000c39780610816130c23f84830cde19a47cc8089018a1a243a0867f0e0a1354269854f0aa629dc13180a1122a16f44a8cc0d030e2e5248ac6390c6e14bc57f466f8006102c202860f0c2e168460080610c6e32ec6268c35179a02242c281f50ba30cac2e88a188cd3300421780f300c219bc44780890cd1223e6288585184919be202860f0c2e168460080f300c21f8c044866e8fc718dc6288c25177a19141958a188da7000c59842bd80062fc45eb8585080a183c30b85a1057a03cc25080610c6e102c2618bed0c8a20d4337c0c50d121a343a0873d0e0a) (ReplayFast.packedGroup 6 0xea630786170b42327c65d8515075111ae2b0846b196912c62d3867914c1114e261840508a631dc6538cab0672191485544538ac212840ab845318fe30d465d8c0919620194240c0f722be09b2229c6390a2a114c2358bff190a154c2d38aee88d718e431d833914f629342a98c0c875318e431d833914f64184527437d8b3a179a15ec0f707010ade65180f718090a3e0008b5301ee2da2117cc510c2e183c62285a1111e24da0abc157056a0acc6154157946a310209fcb51049a2f7a05cc0010b8e3e4c1268c6700f3145463640778a2a171a020c269002607d40af8c310a2a30d201dd11f0bcd002e070839a8007130487840018006440431d8001203a000a002c2c30735000e001800100c218e431d8041000a2f8462a912b011e255c0bb837d006600d40058c771f8a120423f8c7501c2128425d84b90906197413f902b190a31fc04481af01720312005c003000a44ac5f0804106fa4414397808b001630ac8ab8c4106e6169c642803b235206bc63f80438982030a01dc4a1095626ec63a400b8116000c002912b17c218e431d808f000205dc0898ba7206e05e4020837d220a2c4433b87430d02002c0d18bff18f6061c5c384870139002e020800518aa000c5f086390c76023c000817702262e9c1be8b110cea1d0434482ad0116018431b80c5094212b401d40058082000c00086390c6e0014021806d22ae0dcc03c80770c723f14049845d00060004030863d0c7604fc371800b17ca436c0788177011200d4240847f094212e424180c5192e182437d86890bee0de43a087050a56135a09fc63901260004030863b02ae04fc0bb837d006a044c240847f094212e4241846b045e02e40628089177a41bc62640b98d121d0438280b9085e17dc26a422f80c231445d98cb5011200fc899413f8006000403086390c6e2f745da905d17e203c425980c50d121a3434887410e7a1c5c38286f70e6604fc27c854d17d9055e001800100c2255c5ee905d17e203c425980c50d121a3434887410e7a1c5c38286f70e6604fc6328035028d04fe0018bf109662f74078863d09722fa43048bed0baa0de203cc4bb0185010e31c80050006000431b804300ef40fc20540438082458c31c80051f8a1174001804300162f9461780f112ae1992021c041000a458c02186390126000431d807712ae05dc01a848100f212e405cc13f179501de8b1804308ba000c0308bf117ba2f5c86084b301e240a403b8c65078a2f8c21491910cda003c115407780062fc4259845d21822f5c31c8fc50c1e185c2d084b902ae2fa415e881a808718e47e280030002018425d8bc518ca00d41e28fe517c62f745f28bd717b6010c21480f100ee19d43a086bb12124142002c0030e5e02e400291570a6a255c48a80b9000a455c29a86390c76023c0008177022601041be8c0100c218dc1178bad188e00fc0449033018a12848c1854d194d08be05c800522ae14d431c863b011e00040bb811300820df460080610c6e022c11780c5094212b42579004845f000c397915700c21a243a08675045e169c8678ba0845f1a243a0867500c2433c5d94005856e02e40208003000218e431b85c30752255c00281ad08163f845e34005808202e415b85c307520df44ab865f0172170c02082b7075212c400284af20990016887808b0c7218ec047800102ee04241be895700c20314344868d0e821cf433a869b1482134c002919700e500160458061018a1a3439e86bf0d121d04368867f0502000c39782df200216f42638381045e118400281f10656027c5dc828f16e5134e0308bbf0cd2309a258c6390c76023c00081770212255c3f186c08753000c0008bf10a6a2f745f38be517ae022c25783a9215e102a1d4c0f10122000c39780610c760314344868d0e821cf433a86bf07522ed419585c9045216f40f786f4875303c400183a902222c445cc43a9800201bc0a342b781720104001872f0752455c29a895706fa0ef448a85350c7218ec047800102ee044c60084052142018425882b7188e2eb4044803f018a1a243a08675192201d215bc639000218dc2a68c0100c2022c06286890e821ab433a80030e5e18e431d808f000205dc089903702f21c5415b87070b4e25441cf81cc896314d44ab80030e5e294c23e8b1d0b4e0efa23ec5d117a10ef662c8c3b0b4e31821d4c0b90082000c2e183a9077a102c23e80790e290ef602080b90b860ea431c863b011e00040bb81090066255c1be86370bae153405c85c300820ea4047895706fa18e431d800102ee00cc08485d7096202e402085c30752255c337837d080a42841de846b221e0a04269466f8116294a333c4f9194d134e202860f0c2e1684030880f20023ffc2c290a706da17221dec3a9011e255c1be86390c7600040bb80330212175c20290a100c20ef426987df0112404a2ebc63b01c209fc33343a9880a183c30b85a12142000c31b863d17e22f745f38bd70b0a0ea43048be914ba17dc1bd8b2287531614045800317ba03c43538bee82af024400180610c76038413f81ef070208ac205866d085e1c5205cc0410172030c05c847d0172000431c86370a9a010405c86d306fa448c165916300c2055c6129197186a02248728ffa82af010405c81570da6023c4ab800106fa18e431d8177004e448c165803522c60ea4332841f0bae))) (q (ReplayFast.packedGroup 6 0x2dfc0a78487065627c215ec00301be18dc06e85eb01a218ec36b8003038606d40068405010e055c1df833904d6132461a81f5057913260da863f0a2a171c12683b4857b01940e181b501ba037c31b85ef0afa067c82c8c09057a32c21dfc5610c7218dc31d8c4917ee053c626855313fe2bd41bb8a4c875318ec5c88c0919620e560be8487121509ae2b080010c7218ec7c98b6b16d22d4c2a98a4c845f18e431d89d1139611844e3400d801a0546000822c801b183c00180df21e2185c2d080dd01a218dc31d800d186232ac864839501be43c465590c90c1e185c2d0863f0c7218dc0da81c3194e191486e8aff0672054c623891b0b820662006c00301be43c42e1860f0c2e1684850908f010e067c06e80d10c7e18ec0a8800d03720ea4117825b22a2170413d827f03320a040f7826b077e30bc5dd8bf522fe303c1e0810f02fa011c074801909ee026a1dfc32b178e2edc5b9858501d20e02135c26b218a430c135c6390c76273c5018153120d08be30786170b4218ec117826b185e309461b83390b4e245a1d4c60f0c2e168431f86390c7630e45e88c9f065632f42c189cf140645940a985c10332241a006c1510006037c87880dd01a218ec1d4800d077e09ea0a8c00301be43c431f81b50386054412683b5090301e42e3439597920cac4e78a1314320ce41b885bf188e278c40c8a1484d70cac2408339177908be31d8b39028b0ce4646413f80022d6c19c84d6813f13242e3400d845e3132001c003000204fa001c0030c7a027c642800d080a42bc1ca826b18f6181464085f30d6d0036006825b013e416c8a88c17008e30ac0328003222631dc04385c30c76024415f827f03de31d41e081451786043c0d380190cc21d0c34580c501da31ea04fc003001a170412d86370c7a027c20290af028a0e5430285d7195230c46558ca30df617cc2c086451645175e31e86050936114c2eb865d0a6a0cac35b8c330be630da32ec6370cba286c2e585bd143d175e61c832b0c7232d487f8593090e27c20aac00116de12bc5ac806502a9027e001800d028a2d0c31e85c1093602448a882bf0c7609ec140827f010e06a42eb860f0c2e168484781ef04b6027c32f8665049a30a2332c63d093618dc1958bcb16e62f1c2438a3f0b0a0ddc564465f8b82096c31b865d0cca45fc32f8c328cbb18e432e8a028ccb18dc2c28c971716197e24389f50b9627e232eca1308c227ca04fc08717a232d487f86a5193e043c04f43bf877e14d432e43bf8c1e185c2d08639077e30e46178c35186e14542bf8a02877f18e45ce8a0321860efc64f45d7a142423c000815516cd051631d800d01220afc0a2827e82a3183c30b85a1000218e431b8b5916de2d947c9815116d5000e31d800d01220afc13f85d7098212fc0018bed17ca051427c8bb4800700342eb84bf098218ec04882bf04fe000c63f8c75028a2a522ebc63b01220afc13f80290c6e46742f54003801a024415f863b04fe000c0a285d70bab17545e445d78006423c04385c10c76024415f827f03de09ec140915108a6043c2eb85150cbb0bc42e345d79962326460f8b91013f0f04023848701da027c00c84f7a05e1a0a229c63d093618e431b863b0de62f2c5b9836f890e28f4560837713e105160198029028905560008b5916d22d545a582b9008e121c07680e5a2c2027a006c6170c1e18ec00680e520da06a45038c771856310464290af0b4e168463a836f0b0a055452d40e588a62f84072840a88a7281c072d0af0005003682e8001129600348368b3901ca08b431c86370c760ce42298c31179232ac19589d70c8a3f8465344538672101431c863b09ee114c2eb8a5108fa169c1958c388baf101427b86390c6e153429a45d1849a2f02229c405097a114c2e6c5350b9a171c53d83b118e114d628a86f3065630d227bc3390c7218dc31d89cb13a214542d391151975039600080e5045b14d45b040e58c1e003430b85a1167241b44a5863b067203946188bc91956432419589ce81cb2ce4006906d1296055c82e8339045a039430786170b4218ec2408c390b4e1b7461483b11455120631d832b178e2f4423e867c845b0ce4850908f01ca08b461c8c3309022fd2116d08f03ea0cac5e38bb717962f4423e858501ee08b2072c60f0c2e168431d89d1139e169c07244d7800218ec5ac8b4f23162dba269c6390c6e31340a78645140900364a580010c7a0b14006872f17c22f9c5a88bd7176a2fa403481030656134c25f80e3011a135c40f44d3976a000c5f284f917d900364a584d309ee01bc20284bf215e0b1431c863d001a040c071808d0936174463b826b18f61c245c345d18c7218ec19c87c30fc21fa43ee86f308c20cac61844f782ae4174001800d09ee14d61268c6289ef000c87883390a6a174437984f70ba9174631c863b111513de31e863b0de6145461a8c990656274423084f7138e32dc24d8497009607b229ad08f0ac2174437985350bab199c64a45d18c7218ec4e58a77186a0cac5e64535894214543798c351812208c087832b01ee419a006c0010c7218ec5ac8b4f16c23e4c00644d3858a000431c863d16b631046238c25177a01a4081832b09a612fc071808d0fa21f3426bc49b08c21f2a269cbbd0006413a235c46b1975131e17680e287530ce431b863b0752169c53186450fa9) (q (ReplayFast.packedGroup 6 0x317428a856118b6154c5398a4d06e22bd2006c00d01be18dc06e813f0bd50be65fa907d16f904fe00187d8808318fc00183b7027d003600191630352021c000863f0c7a00345b38c31188e01940fa833908a611ac02084c105f20a7c1258c6680830ce4618806518b2458c0d48087194e01043a1868b19460ea607c84a7018901060008b670202021c35186c900820a0485490f902f20ea45d6446b988e31640008b670c7e18f431d82a3171a0a1407582690d921d0c34580c51946126c2528931192a1314245892f089a3222229cc470672316431f86390c6e0edc602839f21c20dba20bc5a30e8d0dbe31c863b144e18dc5188533194d057634780c4817b18fc31e863b0546066405e833902ba0dbc28a8c0920fa2e421b7c6390c76289c499839f050a2de20aec6390c762fe45c18c5d02fa145448640bd8c7230ec5bf8bf7189a05f41cf85151221027e00086390c762d6c5ae8b531f260ce405e400d800618fc31e800d013e309419c815d06de130420b82f9053e092c6144417984e3094619863f0c7a18ec151849b16fa121c142893086df309419c836f1869057604f8c250672000c613863f0c7218dc31d83b717ea0e7c513851521c230d204fc003001a027c876815c877f128c4a442f98096023408080690c2e183c31b863d0166125c040844d0c1a16742f2415d80ca458c0d4815d05f20ce40fa836f1962128c1df436f82ba012c04681010c7e18f428a836f04960a7c059849703da157453b43bf8202021c62e80f9018a1a2c3a186a30d9209a414090a921f205e45d883a9821a056217cc04b011a040403491630352021c31f863d1876313462480f9095a1454062836f0d12092c3a08081053e1c1421080b3189e120c2fc84d482bb18fc31c863d0c760a8c24d815d06720ea417c8c5b19620a1428a8932875318fc31e82a30c7218ec5c18b910a2a24cc838824b06df18fc1d985c685f318e431d8487126228f4142851518b9057631c86370c762dfc6268c490a2a0dba04fc003001a458c31f86390c6e0edc04f90e1029f03ec03281a9010e04fc19c81f502aa1a2c3a186a30d9209a414090a9029e05e40ae8159021e1bca0aac15118b6301c65880f522e1054625180c501f203dc5fc414f81f601a431f90a9201a065a09fc5610c7230ec5fb8c4d189202e61cf85150aa629ca04fc63f00060edc31c86370c7a126c0cc90e10c7e18f415186390c76158404f8339075214544868a3d149a289c499809903962de204fc56118762dfc5fb8c4d1892121c1cf855314d500368b181a9010e00045ac8b6916b62d7403280f909460ce40fa80c50d161d0c35186c904d20a04142828316962d540468055001a43e407e8b4d015e04340bc8158801b0ce431c863721c209aa001c63b0006034406e819f001a2f845f38bd70116019415c809f20da2fc48a885c104f612bc5ea8b750502011c05c80e501da2fa205cc48717d1027e5eb82b900ca2f9c045819f01be037406886370c7617bc5f4857d094602e42e0827f16ea07bc04f40b997ce2fa425180dd01be18dc2f7857d21e22f5c0008b51033e032c06b80d10c36185c30c814f01da03dc5ba8bd3009602e40da813e829f0ae40329028801b00340a8413f831e020412481210822082401c40b981be18dc06e84170bd5027e0768380801b00340008b67049a319a006c63b00060374068813f04fe00dc019802104f60a0431f814f037217040cc915104b6183c05c809f001a021c0cf80df01ae185c31e861902aa126c30285990aea1064227844d0c5e13bc1ca865d077e0be41958c33147e45fa1dfc63f03320ddc51b891c872b32d45ca8487158904fe001814f0172027c2e1813f0019071e2d3911c827f04fc30b860f0c7a18ec3028599038e0ce425886170c1e166431e86050c7630e45e88cbd0656273c11789d3092e168c22689c4838f314461283950b02313a0a7c0b9013e00342028003038e053c12d85c1080a185c30785990bad053e1df83390b9a053a1dfcc51184a2ef419584d2829f18e431d89d11396169c2c940b98006070c0da809f0c7e053c12683b501710af628a8a7b08d5053e2b080010c7218dc5b78f9316d62da45a986450aa62bd204fc00d010e000c0cf80df01ba034431b85ef0bd615f42f8809f186232a403282b9029e2f24087832b057a07d47fa8230857b18ec36b8c46829f328c202819f01be035c0da81c3180a0adc6538b93018a1a243a087050f8a108421c91091911027e00180df0c6e03742f580d10c761b5c15e800301ba037c31b85ef0afa17ac0068087033e055c04f81b9029e0e5419c83bf177630cc5fa8063021e128c07b80c50d161d0c351815902f2105e17a90ee877f06e400083bf065617445a743bf83ea019406e80df0c6e17bc2be819f01ae18e431e863b045e27444e58231092e119436183c30e2e1a44062828f089a105a1cac1b9010e067c6248bf7184a2ef425180f700ca0cac2e4414f8c7e18f431d849b0332053c19c822f05f20cac6198bf5072a2df217cc63b176e2f2c1ca8b72829f31245fb8c2516fe2ef4243817d0656241204fc2bd001a101400180df01ae000431e81c7013e0be42e38f93029e14d419c822f092e113488442f981be18dc06e85eb03ae0be4877409f8c7a114c24d83bf067208bc29a832b013d0efe31c8c49184a) (ReplayFast.packedGroup 6 0x458c5ee8bd301ea2f9c04581a500ca2fb487e80c50d121d04382839f17da2f4c07a8be70e5e18e45f485610aa629cc2308fa1057b17e45f7426f837243b203bc1f101f2128c15680650c6e0efc1c086890afa1d042f285ef0da217c4165907b05bd00360068b3e80830b2c2f74015898218e431b85f10bd603742a6400d810e000c00081a922c600340208015037201dc5b38c3118b232ac6518065095203e42fb80c50d121d04368870504de09a6080806903ca07ac851854f04d109be86a8c5880ef000c0068041002a06e431b807704de2cec257863d0c12458c0d48087000218ec15e82d316b242fc6198069020217dc0f281eb2146153c040842109b21c2c3738693077e1fac1b8883e85a7000c00680410c6e005431e860900ee06e41378b3b057a185c3078599128a42bc861837c857b185c3078599128a2a32117c637045e0dc44fc41c78c760ce40e3426fa2c606a40438c61187232d403284a301f2031434487410e0a03e40008b6f020201a40f281eb197a428c2a785f904d3020421084d880ef18f430481b922c606a4043863f0c2e183c1ce83b300ee2cec2cc894504d242fc61982e30db21c5c34882bd077d09a60dc863704d22c8c85790c284d318ec134837720822972134ca150b96286a0aac0c50bee3e6a0a2c0010c762d6c5b483390b4e448203bc39d0c7218dc0dc800116de318461c8cb50202092c25180f9184605141378b9505020a0c8548c5103c209a42a44015801a000c00a8cab194e19146558c591862185c30786370c7a0be200ac155001a000c03b801505a630d430b860f0c6e18f43038599197217d42c08a8d06fb29741b88b2285a7185c307863d05a501de03b8cba82ab003400186170c1e18dc31e8155186231646558ca70c8a0be63038599195217d42c08b2282ab000c31f83b30082003430b860f0c7a055417c8c3505a7181c2cc82d285f3055400a86170c1e18dc31e86070b320b4c65c85f50b02453452e42e1851203ac80042d38c7218dc28a86450d6e2c0c136c5bd15fd055600086390c2e18f45b78c391976092c28a857514020cac5e881b500022dbc034814a828b308c075828904dd00566308c5d0a2a19146308c270c72185c30786372112005205cc28312650106006800322c606a4043863f0c6e18ec1db804101a2037405c8c3118b232ac6028065073e03d41368ca703862f244f2832b138627a419c85cf0b7e311c50e82e08173010406e80d10c7e000c1db800d0c7602e40e1814504f62ccc14085c722c606a40438b3b073e03d44f2846502aa2cda137cc3902ab019480041458c7e0edc8b1863b029e05545fa8bf7181a2edc195814482ab171c0d48087073e03d44f2846508fa018c062868f0e621b940aa85a7167105560d48c3918a20cac892414f8c760ef48ac911c8173000c006815518c202e462e40418c7e000c1db800d22c606a404386390c6e01046188c59180a01941cf80f5029e09b4653854d094209ba136cc05195606a404386390c6e18ec8c18645018a29f4518868902a61d0435681d10aa6328a0a7cc59180a0e7c655863f076e18dc31e863b188e0ce45158a31027f16fc3048a2c808318fc00183b7001a458c0d480870c7218dc020813f02aa053c5fa8c0d0a9a01947de80910c76038413d8c07050203e4522414fa2c618e431b839f04da053c2a642bda15e423a0a7cc390c2e183c31e84bd0c1230cc2d0814e84db03d41cf81a9010e18e431b826d095e1534137c065012218ec070827b05024002136c39f0352021c31c86370a9a09a603280910c7603848a9827b05023fe20aac003001a055431c86370c7a303460485150c8a181c2038c0a82ab18fc1db815501722d1a0aaccbb0a2a1bf209fd1630352021c31c8637184e11b463080b918ba04fc2a6415180ca08aa09fc06517f2024431d80e1097a09fc62d8c5703de03dc7f840bd812218fc31e863b208a09ea05cc6390c6e145460840418c7e000c1db800d22c606a404386170c1e18f416980b9008202ec03480bd011a03ec07184a1097a182484785a102a20ce409f83bf0d161d0c364815503ea09b461c41558c7609bc2d38c0d073e297c516415198a22fdc624839f029f17dc54640bd8006003431f83b7017218f431d82a316720be4001800d0c7e0edc05c8b39008218e431b854d03ea019419c91630352021c25084bd017a1d0c3458151027f1bfc64b40bd8672021c364826d04d20a145ca40bb800218ec5b78b5b16a6169c19c90228083000c006863f076e010405e809f22c6053c15e8c348173458c31b863b077a309c61d915908da31843f38a63145619141ba826d18ba1d0c35e90af219a315a006c0030c7e18f431d800d01220b2c13d827f005207e415380b901fa02ec31e8003001a0b2c31b90e88177038c25f86170c1e18dc31e860d06f902e6006863b0596024413d82810006458c0d48087017230c462c8c0500ca0e7c07a80bb200102e6001800d059618dc05c80df223502e631e863f01220b2c31d827b04fe07e415381ef00520a048b181a9010e000405d80b90982038c07d845316b902e631f83b722c606a40438639027e114c07d80e3097e1584847815518662fd405c8c3482ab021c0d4916302aa1a3439e86bf0c6e18f44ef822a88a700045ac8b53212201941cf9000827f18e431b863b17f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c4075804501361a0c39e86b9041500664ab80430116053431b803b225630ac5ff8c551902305c0d182ad01ea07c400c8fe501ba037c0df8c7f222e0e042be85810bde321200cc1f1055a022c0a6872f0212044c5d3804900ee0e041158463003101de04585810b06321463a84bf00ee31ea01dc63f076e255c02181430116053439791630b8e11942338461034a06b411680dd019602f45fc8bf517e60cac81291890d861c5c348866b018a03ac8d2810b007502f60d6916312ae010c05e9103038e03d41cf80c520021a24140874121521ab40bc81cc817b09a405e822f073e41c4800422f9706304c61d8287008e0392116c9570086458c0d2808f0c7218ec0bb8109022608b45fa8bf317360cac0f880490452006600c91390d8508b631c863b011e05dc089903702f206b48b189570086071c07a839f2071071e0218c271746304c8b781f11fee05020d2c957176e2efc5dc81a501ea0e7c80082810506443c5de4143800218fc5b08b5d028a0abc1db8142828b022c0d99037030a05e40c3895700022d745a7908516962d341578063035a01140a2809b0d021d0c34583bf16d105160008281050a443c5ad4015a2ae019c3f98bc7002a11f20a1c08b12ae00045ae9091169e2d4c03181ad073e050c0df8b6b095a031434487410d5a074c29585c6828700044ab8b4f00c6022c31c8637206e05e40e686b30e621a3c06284a1095a15345b541418216050a006c001001a09041218b5e813f00d4200403b80920062006c00300020034116808f0c7218ec0d981770066071c0828187029a1cbc4ab809f017200ec0a0863d0936051201dc957029a1cbc0d98187013e183c07b86310c2e092431e857501720bac17f803b223e319c31e849b0cba0e5204fc3b1049a027a0e3c63b2281050631c863b011e05dc013814d0e5e255c31e82c501c6126c26084bf0baa02ee05d85c6817302e45e040f780022d7a04fc5c7000218f45ac8b67169e0cac230849b013d0036000822d000605344ab872f0c7e003412683b501ee170431e849b028104fe09f85c681ef000c006824d01ed053e026814e828b0514633414f811e18fc31c863b225d05162e3847d08c2027c1958c250b4e30e207bc63f076a000c0ab8c670b8e255c021814d0e5e18f4045846508c230f45e081ad0172027c24d91031852401c36187170d221a7c062814302162e6c07b8bae807718dc01d41418b8e319c09fc461178202e404f40bb88c2027a05cc32b1851027e11789da8087018c0328bba801b05343978957011e000431c86370c762d645b38b53169e019415c808b034a0cac0068b6f095e169c5ad910f22a2170415f827f05022d545a5803301d2011c0728fe508c206fc502864516d500360458065000218ec1628b69051e128c062868d0e7a1afc006823103de07d413f8b5a801b0b1400086370afa17bc25f8b6d0b062d92001c001000600345a8824517bd00360018001013e003400191570c7e18f405d813f067202e4122823f053e319c0a0860d0086051431e860d0372183c30b90af0b2e31c46358a6514b9051631d8c5f077a318462d85f314c1050619c86390c76314c636851512660a0c60a40b9827e0ce405d800322ae00040a08145017208f45af40b980022d7431f86390c7a18ec5aa829f0171051600080431f2505060008b5d16ce18f45b78609028904fe8ad80028177000c121800104822d7a006c00d0006000404fcb61048a318a006c63f001a0edc00191570c6e18f431d809f18b23014623839f067228c4515836f008604fc655409f8c7e00341db800322ae18f431d809f0176050411f829f029e071c6068c23050624b20a0c1a90c7e0edc8ab837320ba18f461d8c5117ee12bc07a839f047e181c62785f50fee0502134c0f501d22e0a05dc003001a18fc1db809f018613041228480813f455c0008b5d013e010c05d400d800600041358003000209a40068003048600045b7800122ae2d6c31f8241076a071a006c003000209ac00182c10c6e003426085eb0be200548ab905d0c7206a41378c4719460adc64a8ca9056a019c252842d018a2a44344426f8352000c1608637001a13042f7857d002a455c82e824300022d6c1478b6916ca2db415a84a300ce0f042169098801b000c000800d04d7090c5b0426984862d9a006c00322ae090c0064015897e26ea006c00116b60ce413540038c7a000c0068be117ce2f748b1808b002a09a45f484a301f209bc5f886090bee2f7c5f88bd700ca00045a886170c1e18dc1258bd50b322fbc0f8858116460e041bd8a5c84d300540068bd700ca2f9c045800317c2458c2058bed04d22fc43228be701162f740008b510e5e18dc31e860917d20de407c83a90bee11843448acd0e82126c24b8705009607b47d0855117d509a65f690fd17c2102c5eb806522c62f740008b510c6e18f45f480f907521a243a08705057a2f7c1258bd50c1a2fbc0f885f9070209a42be80dd0bcd0af65f0840b17ba01945f683a90d121d0436880f9073a0af41714015801a2f5c0328be70116000c5f0916317ba1cbc31f863b076e2f4c0d2839f01ea0b4c00a906d17e2024425780c50d121d043689001232a0a042de845f04f900565f08bd70e5e005423286fc802b022c00a80f5034a01947fe42df81223e32169c003001a2f8431f83b717ae) (ReplayFast.packedGroup 6 0x1a361e5820a880716b430643f987f2008c201468b8c2e190a344c62f0c2215d2343c61f0af11a0e26d84f08d030c1c7dd467f89b613ca33ec221064d19e61ae821b065119de10780388cdf0d74321466d86ba0c8a335c3f10af119a60f083b48ccf1c6c2ab466582d208ba330c56b0071197e32086048cbb0bfc1dd465b826213ca32cc56b0ad200e217dc4db04510ba617482fa8bc317842ef865783be158232ac5e101c5077e0ef81d901c5191608281e48bf304cc19345f58682190a2ebc21b064117561f584ee86df0dbc38845d183f209e22e7c2f107651736328826a8b930b241a49110801f019437c90972032427400781508b8f0f0c2258fb2836311bc54b83c5093d06a60d481a70b8d06a60d48e2b035e3a3a0d4c1ad035206c471745c7835606a472f4075878210d420387fb00e9170e02580b08b83033c06685ea8b430474183816e8b27188c0fe80390ad2089a2c7c113036606140b745898b12163c311455185860c122a4c5af060914d61e783cd0c45149e1b283208a4b0f1c1fd43af875e190a0c9c1930c85148e2ef82688a431844318444f889e020228fc675094e0e5227bc1b70721135e06e81e489ab16bc32144d3870a038a09ec139027a045419044c9897a0122262c4bd030d12c682b81ce895b0ffc2d9849a89431bac1d0448187860fea23fc03707f911f6094820d00710a86150839088f7194c1cd447983fa089a150c2d104d10a761508641053911b61f2849688d7015407e829b032602ba234c65305a20e6208dc03302360c8c1134467834205ec01f807288c71a0c22fcc2100ed0f261be83a2878f0f241e38622824b049403b445386f6155a20ec2ad008f03ac02382890839107e210850e883b021483942e1810a0b821c0c0650701106e0d19034883318ec7e3440d856642d2205c4451f6901d6030807482b3021c0ac415b810e056a0afc08702bd101e033840c877f022c234409d810a0272050c08501410ef639f870c87531cf4394439f8e7a1a5a1cac74120f10df637886ee86f71c8c39043798e461c4a1b9c73b0e590dbe39d870286a71d24392434f8dce1cd21a6c6e70e150d2e39886b280e703bc030807285f318dc7ef42d381223f4215ec0911f9d0ade0498478816f023405b40b3811a02ca15ac09308f50abe049847e847301b411c427f812209fa13bc09104ed09e6048827884f7024413d428f81223e2a13ec09104f909be31b865a84db18dc32b426b8c760d32134c6370ca908c631b8658845f18e4290422d8c72148a115c6390a4908a631c851e841701bc20c408180d20202058c08d016102be04680ae816b023405a414780d6051a0f6c63b06a5073631d834e838f18ec1a541b5811e3e1a0b8c08f02e105be047816e82eb023c0ba41a58c72149a0cfc06f0835061e037841c802b117400a41778c4e18ba0b9c3cb1f51055e02881ec829f01b47c1414b80022da20a4c00116cd05160008b64828700045ae414180022d4a09fc001169903d60008b4a81cb00045b040c580022db2039d14f00e502ee0358148817303c458840ad86c616dc14f40a380d606d40a5409ba0ca1b2203cc1a900ca0cac8a5407780c201ca024c06f083d010e0dc854c80773edc2a54015800645b400182c30c6e18ec1cd80df072618e430b860f002a010c58182ff0bd62c042cc803b0f2d010e00a80430e5d0056001903117be000c16186370c760e6c06f83930c72185c307804305fe17ac00a404380060b0c31b863b0736071481880788077171457d40198dce1c0200ac5990f2e1adc2df826c801b1d0435040038032319c001801918c5000e00a8003036640dc0c28187011605344ab80190e5e003431f83b3028a171c23284610076455c1b98bc100c606b4021823f20e230545d28b85009203ac0724043801a0064629403b800605344ab80190e5e003431f83b3002a06cc0c3863d0172126c05d40158032318c001800d003203dc045814d0e5e18fc1d985c708ca00ec8ab823f06e600541b98c5317f606b403180f5073e414c80040158116255c5db8bbf034a0e7c00a403b800605344ab80190e5e003431f83b30b8e119407b808b011e18ec02180b922c604fc01d807701ba067c04d8c5301462fec821863b01ea0e7c80080c513861a34131873d17421a6c0a040a3800618f4881849a8137255c5db8bbf01ea44da03bc957029a1cbc09f814f00d2023c31f86390c36185c31e863b206e05dc0198113033a0c8c07d80ad044e15cc1f38080803300340018957000200645b38c7718b22f24122824b22c6018c6188c1b065607c411486c30e2e1a1c03b81b3030e40dc5c68179010a03ac1448047013501de001800d003200045b382451862092c60d81f118ee458c4ab8bc900c60cac11486bb0e821b4462c814d0e5e18fc31d83b7180a03d41cf89c305ba098c140910f188d00660a6872f12ae023c31f86390c3618f431d808b028601a4122824b008600640d98187020240dc0bb82a702f2061400f910f064e02040ab8077014641c40e3839d03c205cc04586390c6e06b40e69001094212b42328549186a0cac49341cd81f203ac5c741c78c1e07ac19a80bd8a0e18ba051c1570c7a18fc1538043011618e46138ba31706304c61d916f00920a1c0f88229124e1b0c23087170d0e028a03bcbbb177e2ee45b98b9720e2)) (q (ReplayFast.packedGroup 6 0x206640d88270a2225242ad894f103213b403789bb1e9610d47ab49bb80de10bc4abc4471ea120660778001084201bc03580270036206409d8139063a05e43218951137610bc73089571d5926ee077806b1cc63abc4abc1a3126d2546015801b07fe16cc1fd494f80021084037802b0036251474d842f1d39252600084210056006c4a4842f128a3d524a4c06f0056006c7a7894589da0ffc1fd85b30b3d24de258869892670c6c3214927885e10d449349319f7e3582413c5110ef2209a497cd551e9a11047b2492b925611142238f6492573d7c2248f62903701bc034881b1223337470e84471c3d206e40d842f1221206e034881b19bd14462a784ff083e144421087790a1e24aa496c4271a9524ae0348d5a922f01a46ae49158ace15d22cfc027003604ec3f481388a23167c20f89170a22249c27f8914924f10cc7bc4511922e10843bc8511123624762148f56923701bc7b1491788421de422484350a1e24560378f5e8b3f107c2cf8911886a388a2cfc41f00de38722cdc59f0c22166a486c0d7121703240f54909807a3fea483c44908663c4a482cf05086a3c2a447cf0f08523c22231c03d08c60272445c88b1cee05fc6c8488b830205ec6c3441f9116111c222841f08421de4037850f1ec9222e27f806f083e01a46aa84210ef2143a422c1f10fb9107e3bc841e907f00ac00d85af0b5a0ff2288c4ed0a21107e034842d085e10ac20f8d60906b20d4661817f19ed20d60c0817b1981207e03780691a6610b469b481b80de01a4670842d19b92056037806b00d233d42168cee8ef31d7c318862710361de440a806d103e3af2414c5ad0ae520962da864290471dcc27f87689037036c06b881a903f160c791481b8c4a152a40cc027003604e41b2813a902f0ccc0f5481580de3c42407c70f2291114e229874e8ff70dd432587f787421fce1be87508ebf0cc43af47e38fc60ffa3f5c3570c851fa61b286428fcf1de420487688d0f16d4110868706411f8e037806d0fbf159c2ce47dd855a0e023ecc61d0c4208223eac1f1057605423e8c04b01f60202362c0cf019a194c2f742b7878a0ada2e9c35b0c8510361e98622869f016c1fe840109da116216dc5850116169c0fa838102a2103436282db069e174a3e6c4bb07a60ad2388c3730e211f2e42b809910891f16312862e8f2f18ec1aa86428eff14147ee476b836e1afa3a4c6b30e651d063208199032e014c059473d8ace15ca39dc30b025a0c9a399c52d0a2d1c8e2de85a88e270f741f78038813f007c04f470b86ea0e8a384c057016d1c0e7868d3908523c52378c6f109591bde04680910b6a088415246f1811a024417886e1842a0a72289c215065112b63b287630dc21c0c3ae87090eb21bf406a80d1011e1bc42898153095a18cc312854d1d121bdc131853310751bde048808f1cfd12b6047808d1b06026428185070ed6024c0468031003a12b424c46f18dfa1bcc37887230e251bc61bb86f10e161e1a378c36b0e821c2437b86250de218cc2ad82308e27034c06880911da60e6c38587708e071b8438487630dfa035406980d101221e843c687030df620f438988210e160e6c42085eb0e6620e2389c7a10e121e340a9871310711c0e40680990e0602340488dac8dc31cec39e88390e0220843d0808d011e098c37081530f1a1ef41b0813303351cf639d881485f318a417c473b8dfa1cf429487470e861cea3a3c093011e08b239ec6fd0ec61cf43a1c6250c611cf637e80d501a603441cd854b0e791d06069802f04721cfe31386308e7b3bfc1bb87868e771cec40b852f10491cee295853310511bc6016801d076a1bc41ae81368e6b3e24324473386ee1a92398c5ad0c851cbe17f860c8dfb0ccc3c146fb8b5e1c32378c6fb0de20ce437e472d8a0213ba394c21705391c96046808f03351c261b0808d011e1c22391c2630efd1c866e582871d551bf6046808f0dfa1bc238bc287050636c238acd99050a3aa2389c2630dc11c36049808d09351c2e049808f0a7208b237dc0910df61c2c0be817f1bf51c2e37d808d0122358c0bd8d8c8e1307840cc470788c2145a380c093011e1c02382c08d011e0662381c26310711c0626d822a8dfb1bf41958dd91c4e06046b646ff82a63a1237ec08d011e39c46f681811af91b86048808f17b10cfe131833f0b560dcc37046fb811a02440478d7f1ce606046f746f986ee1ff237bc82506ee1f3203ac4ab00e91bc6046808f0ddf1bc43778dfd02fe363a378c6f11ce91bd612483ba8de700b406881468de337cc0c08d848ddf05ec0be8d668dcf015c05946e5840a081c31146e38c46081c7dd408981120aac89646dd837a0d240b746d9836e038a247c48f0c851b5e08281b901c51b4e25f81868da30afc14581f904ed0b0e0db82c3075a0e42027c04f01011b2e35f80e3011e3eea364c2ad05623832361c2ab055a367a2f9c5f3156105660d3810f02b11b0616183908d7f024416480e28d7b04747f146bb8d96451a35cc1f5228d1ade02e803885bb033c06686530bd5026e15582dd0136451a0ddc5f705c504660dd8119028d1a3625b868c8d671c441b985bf0b511ab614c86a781fe02ca352c2630b7e3b92351c5a308123d8a350c5590d3f0dec3a7469d866618d234dc21506411a5e089816e8d2718742b9469185920e62347c4db09dd) (q (ReplayFast.packedGroup 6 0x9ac0f6835905a50af630f859c85730c1c1ab826a853712ec16585e88523168c589428d885e0492140c281156616f455c42818b8a16fc55741cf839e3efa0fbc1cf1aba102c6b041cf924e24aa0d7c0fb0b8506b626d822e832706fc34b418d8c460f1c0acc56f0071052e1cd839906aa3eea0a2c1ff057903ce1b1868681e30d9c2cf40ef83ee08e205cc5e501c2179a043c057015d01de043810f034e198a000c06b00d201dc000881519e50006000807700d610bc21a8e6c80ef000405c8429085e10d403b8f56817301dc0a54089845e2a5a03bc431084201dc2a7850f00ee153c00084f90ef101de218881f00021084015801b0ee61e0431685030fc61f9a02fc51d02e100fe8a386cf0111009e3bc8780801b3c9478c85a71dad00063b6806f10320004447876c800300043b6802700ee036406b80c900de01b402f803f02161d4c07783ab121a07942ad817901e6111c7628ef31ec20ab407880b9035e19d400683950a620e440ad876f02d23a52079c06f00da017c7638f631dea3d9c15680f3017206bc28f40ef807e01bc03680ef1d8e3d8c77a8f37055a03cc0d640ef80de01b42238ec51de63cc415680f1035900fe037806b007d01de03b83b1084201bc077812592ae10ec2208f6281df0364064802b003620fc18285b70b6a0ff203cc2470ae901de03b83b100de01a40a280d901ae032401481e50c860d6c1b38277048e03bc2238eb11b9a01e477340ef80de3acc7748dcf00f30a1c3ad4077876201bc034814500ee01e406c80c90532152203cc0d70192064c0f240778192006c05886ad01660d9c41340278eda009c0378e9f00de111c750403f9cce111c734402780ee04943b68447004e0004077803f039e01e2092c54f083d01e6037806b1cd101de013876d000201ac0378e67021603bc01f8124804f1db400080ef01ae0324037806d00d6009c00d8179030205ec03b8ec51cce373474a81a3015e05bc140833700f244f41468eb11dce1a640f882b30d7501e601380d702de0cdc035806f1cce01b47628ef300f202e449a86751e621b1c36e86b91dcd01de00081790eda111c0c0806f1b9e01dc064801b016202bc2db882680f301bc01382ad05720acc77786dd1da101de3b6800100de0324036806b0036056403b817902f601e421d84470682222c73e8e91016202bc248829105363a4c7408e790116128c71682b3083501e60378dcd031a3a5203bc0790a9e1db400080ef007e01bc03580771cce073e0d184b080ef1db4000807902b2153c077803f00de01ac223834100ee19ec1a581cf03460684716434180de06346e7415980f215842b286410eda0004091842101ae00ac013801b012a06043ab835b032a3f8c28e849b02b210ec1a0893707f50d060c080ef00de3d24243846282b301bc03588171ccd01e61a0876d000203bc01f80d901ae01bc036806b00ee19d4805800d0aa63b147338e9502f605642338079066e0e743cd43418eda01bc0c683411b9a111c6e74553883e1dca1a0c001030206342a981a30eda03bc01f80d700de01b4013878b083e3b1440b816f068a0d047738f31056624d240bc06d00de3b140d180ef01b2035c014835b06ce0d8413b8ee7056624d43cdc3911e611e2e0d180ef0961154e000806f00d639547338d75083e154a0c6c0d70192009c00d818d103602ba2a9c0d900de01ac01481810f160d6c1b382770f36391414282871c96091c719445f88be1ac220fc553083d1db6034806f1aa61db42058d5482ff01140bf81268edb205c3c085030ed9244630e84f290471a4c279481780d201bc699806900de108406b80c91046355428787791aa624c440b8d02829701bc034814b1a92354c21c8d56829701a40a5891b1a9d052e2138423122d0006488814b00de01a40008d491aae01bc034892d8872354a48dc42d12590006000814b122213e4035806919da109c67a44b1896201da488c9c3088210ec488891a938724440a5806f12af255c7a549498b5a1cf2488c435085200040a5806b09f239920a5c81f08621084015802700362444276894907fe04ec18e85750c2e052a488c0691222000403584f919ae10d46f349bb885a3382488c06f00d224440378069028a10c4210814a92a3098c7a2494f8b8a24161ba8648903f01a44a7881f120a34d240fc94f085e207a4a7c06900de34cc40cc8191e1d24c62a98772904f01bc03481450c8510c60378069104e102c218888f1aa510c621884331ab9209e4138951111d209e037806912610006413894f0002249a4a8c435085e3de24a7c001104e223e037892a835b06b449a4827800201bc0348fbf1aae01bc0348fbf1ac201bc0348fbf0856357240dc35902dd167e2d886428a230d7c153414b89da167a000c81b000214440a58421104e108c447459f9292167a447c069111e353c4a4c4ed12a1223e03480c500d2223c6a74945802a0522447c4ed0b3d209e40d80010a22245c0a5c42100d200ac00d842d084e352c0a589448a23000440d842100de01a4015801b028a354c2888439128a3522288c00100d201bc6ab4001904e206c2888001111e24de2818780911f10a421d83d700de01ac013801b111e3d84733855b027604e474f831d02f203bc0d189371d61241621a8f1e9033111c789400190360004210806f0056006c40c89451209) (ReplayFast.packedGroup 6 0xf1415746778b661a4a32dc3550eae28b22fac5730b3f0fc427985b301b6187c2b583d30d562a5c08980df0cb605c22c9c18502e115661f884918b6615ca053c123014e1244157859f135512462c980a709210d0e0e58558814f029c09189ff1355029e2c984db045e048c2d780a70bea0d0c4d543e58a1e13ba1a1c6110b5e0fc42b940a78246164c26d8431045e11cc23a89e90126029c4d541f785760e02053c4db07ca200c2d783f1014e2524279849f00a602bc06680ff031b17bc30541238b26048c0c685030ab906360c685930246124423782af097629441e98fc5104e07dc1a1449181b616bc50389f9152e00dc01a802307a21c3a0c6c1230b26136c117818d0c4a28c42d785f4831b164c218812309b608bc4e8818d13c60ad425d84910c4e166c33b860a8923164c26d822f031a10c44e882b5097629441a1c45d133d06362c984db045e048c31d85af0c860d0c3bf89e90862024c248862713820fcc3c5818c933f26c44cf896b135112462398490938316bc4e589ce892318ec2d786430922197a4b5c52f1471048e0918a3d135d24d62b786229203014c3ddc0ff015d196e049865b00720f1424f818b09e51aae7dd826b059209e22f3d0e3093d0dce06f89348247048c3cb85ad135d060e26d84ef0d060f1402d83fc824726bc4ff89af0b5a164c26d822f029a27a4218809308ba11d423983f109e6252409187bb12d6240c4da80a7149e26940c186ab06e6179c2d489c10b762402055c56b041e15d2053c5ad02d60d6405380aa8beb18ec2fa8230949f158487c849e93ff16b44ff42118ad608442ba49c782e6166a1f2c5af07ca271c4e5c4f300a6127a49ac0cf1395222e2d8888a8b3f16b449a4593931a164c52785af0b3e2622529c5cb0bce40543244a518b5a1812527c59308de26440fb82af07a612ec7e2882708ba26144c9898b0a6628e2522c9851326261c522898a949b18542ce4a458a5a28e2520c399038d28e62f39015147128fe2d78604947b16b42cf4a398b96191a51bc279038d12c634a84b0946b185430f85968b3f24d44fc8a968b27164c2d689888693167c33d84bb069128c631d86250ea607dc13482b50f9a0f4411783470c4528b61c382e8945714bc3234a2782d60e3c11786130461287e123860c940b13f43e249018c7609bc13486130bea08ba3adc3010c19164e2c98a07120119de12086308b2726240498717140a27a42c984750eb619840bc860d227a19dc24f46618af615d41fa8660943b0bfc1d943a98752427234ac6950c191dae3028491a2d21832052c35b13d211cc0b48553045e1874310841904d615e4164849107ea09e40cc80a500521daa2c9c63b07ce164c2b9857b06b605a450dc61f08311f9e03c86308b270f9c24f857321c6187c3f3806f0b2519de1fa86768b270f9c24f85730af6187430880550b25220e1ba888292af0c0430540a5814a255a50cc2cb038d131e18084c6942718941344a078c76174a502c9ff1311280e02a80b6940313f40bb455386b6154a206c3d1081927fe49a89fe8bcf172c2d445e58bca179c35c835b02d2255a163c2c704f1179601980350bc927fe15a89f9897618124fac1af054d27ce49a82b493e337e46ff817d1ad527a6271816d045d279658d8375141d278e1e584b7056912c625d85ee87930f243a842e9896208c2055c2e90156084414f40ab85d200e405582a2823f0f4408f8fab152d277e0e588d693b70204129470f81261c3c01c49d781be0e62428c1cb10a11c3e1e2870e93a3008c1e289ce8cb70fcc32d49cf89e6044c09b49cb83ca15824e3c3e50e2a044c279480580022012401c00110051c561f2870f826e13ca053c16d04e61c5401c80a707e6127a333c70f0ccd270e0198fe281b700ac06d492b937a24ac4d249578276066a06dc0db152d24de0f58198926b0f4c49a42c7857e0b1a3ffc2070ffd223e4c2888f131924d61e285728eaf0e1c3ab4931897617aa447c88f132524ae4cd87491381249e1f3876e9237159c413476d85e21db240fc533103d245e2e28646911f263c3a489869037206c570488b86b218ec321483f8a1218d2413c6270b2d207e2048f689037171456c45238b7e172c56d41f78c4a148a0e7c1cf03ed20662de8ade902f10242c34815877a13ea3ffc1f90ae91f9e1f384548fc7171432447a98366038a3cdc3f5093d1e2e00087a88edf085c2bd476d842e0a9a3adc0010ffd060e0e58182858f0b2c30341ff83fe0b1c13f475784de08c4314829a8ea71894118471785ea183238ac27102d6038a23ec7450c910b6e15582da8237086423e41118222046a37bc7170e2906ee07c81ba8683187c1a0417f821a05fa36ec43512351b3e2d7860c80bf06fc02f46c786ea192a234c1c508d119e6196867886970c1c1a546bb86c61bda147c2c7051d1ae62a485e701651a6613c82cb057e182a343c46f056a136c1e284f28cf711bc15a803707a2199413e4675849a182a2f3c0210046179613c80e105690d26134826f0c260d2411745c382d208b22cfc6410aa705a411786211f75152606680cf04f200dc15a4531897a171a28fc4cf0aad12c630a81c688cf14042ae446383c21582218c16903591086318862f0b32165c25e85c7047a15da20fc6130c65102e3138fd8872b141427786130c5d0d2e1ab81c68683)))) (q (q (ReplayFast.packedGroup 6 0x179406480a915d603241ad830f132502a605480c901b624ac55f881308c21d2408f8ae681b714b406486b312f2036c2308a3d0a8a3292359c35b061f0c1c40a411f86b60c1c08f89970f3616b418788290d6615d2447c4b908dd205619885d68d6705948aa4667843615da316c35b060e16cc1ca8165132e047c3cd85730aea0f847c8448388320c82054c0c90152232206dc979130a2634230888e815303244ca8483015216cc38680db07c218b44c38995090602a42d9863b06b61cc438680db07c218b40648923131a25bc4c78993130a259426885bf05b214b44ba85fe8c5b16cc359835b060e0d2c7dd81bd02ca199c33080290c59199e109862c8907032445980c9117e120c1ad80c90cce0c1c402814d0c7622f44cc84cb09fe20524cccaa3154e11843a48731154918b61ad8307023e00e431680d907320d2a45ec0c91179265e0978225064d199e4c38985131a25bc4c98461099629145008666932b03242f2899712f226144c68461111e26545224997865e20fa4cac5ad0c4e25244c1c915130618c24bdc16906b625ea02bc0fd00ae066a3d9c5bf1209036e05485b301b61eca4c1c05d0ace0fec1e1823d0b39260630a86308d233eec348826a8bfb0b642fe4769804200cc3b4497f87de15da4bdc62109c61aac010876883f716cc1ad89c107ea1c340fd49758e6e3e243234973819e152a4b8c38714e525b625c82b4814b05a4052822c925703244c8430f8b5a0e544e0830d061e1c4a486c1f914bd242e2d68914904716b42bd46678a5a199c39948058f6210643558021006e0fec2bb40fd832e066c07e80b29007008401b83fa8fff014412947b5843a15ea3d9c5730f3715ac2b48a7c83f70d6c3d885b30ae615d41f081fb14f902a62d980a90f351ec630f856b0d551da609d81308eaf0344401472380021da238dca79038d1b9e014820904ea038a359c7ff0c5b1ed453e45f581c210c67d9859a823f023c01786aa81b7036c24b40c986b603241f883e307ee047c218830702660c8c3928327065e084c20c86e714fa058448544318c760d6c08f873101920f8c1f8843107ee0fac2fa86250f8a274427e8a57121a1c6a2fac0c907e20fac31d835b023e1cc421883f707c6151435987570f7e17d43bc878b1eee139c276872514fa295c3168f1c823f03241fb83eb07c60d6c08f830702661c941938213100a29f238dc7b30f6229f208fc0c907e20fac31d835b08621cc41f182af134a143c08f88230bea3db44dc898308c2266a218c4db086205a411584b914b517d626784d112d90e5635587ff1f75047e27f897681930d6c2fa85e50192047c2fa85e50c760d6c3988625072a136c380843102d2150c2778529045627e427e845d13c629dc329891b10da21d443384cf0aae1c6c39588730e4621c21cac5f5072a179431d835b0e6221b43c5890d9046219c267886b146211844394823930226644db897508c2132c5184815a29214ac33347b788de1eae25c84bb142517d61ad8877060e04cc10d83268b5716f42d5411f86b6297408f459f8972152a2cbc5a3136904ae2ce8597046e17aa08fc35b023e04ac2fa80c9860e04cc19184f30e4a0c9c19784dd09be08947c880c9121a167a2fac11f025618ec1ad87310d6617d41ca878b89fe21922fac11f072a1e2c08f863b06b61cc409586b30f7e15143ab87ab0bea134465747ab8f7e25fc4b98a2d1eaa155c21388150e391d5e3df87b70f56189c7e287568f5726044cc89b712ea118450d478b823e18ec1ad873102561acc3df85450f1614147be478b8c760d6c398812b0d661efc2a2878b0f563dec26885f48f7f14bc295899c8f6f26044cc89b7137e26cc29589fe8f5725fc4cb8a2d0a563dea3c5c981133226fc4ba853309963dea2fac96d14c625c2095c78b1f99047e08f85f50f5604cc09546b3932a25ec4d089a71346118435947b581b209e23d7c3b5048e0eda3d5c4f50a1e13cc26f84dd0c3a0d6c39285f5023e15dc0958f9100d201bc22a413186b6299413581b7032d04ae4dc899b13061184495411f8a8a0d6c2d68949023e15cc2bd861d0c3e15ac2b484f308320abc09581310266023c01c8fab01b21ebc3df87ab0f6e1ec43da85ef0a5a172c2308f728b3f02cc0ce411f8b5a0d6c411859f014e19ac1838213044a04cc20c811f09e51c1613581cd012229e20f5c0c701a207ac3824a7d86b629e401c8a7b82ca1aaa373c35b0e4a06740cb86e702ca032401c4a79861a0c3c01c4a7786b60c0c0e680cd0d7224da539c1cd04d6024430a89f894d70e1c1da4a65832e066c07e81ea94c7133c2308a3094c30b641d04a5f857e09e24fcc38706060734165826c8cef0e1c11845f586b616cc33b84f30bea27e424e45f58b6617d252ec4db0e0210c40b4822b0972200c2a54a5b87e20f1415a4a578c760c342b5862294ab11843a44a4f847a18c2518c52b0cce3e02516c4cf09962ad250dc4cb1edd27fe2308a38904716b441149f9831627024e8c61309ce18ba4e7c61309d218ba4e5c7f70c91208e24e835b1382062c41149c18ae6286c2bd48238b66208a4d4c59d0b32267e25f8fb2900703740e283028eaf159c3ab478b86b61e2a359c5330d66145a3c5c5590b3f18742cf47579236167425d82cf0bd517962d98a068aa7159c2bb40a58aa617942d980a48d27) (ReplayFast.packedGroup 6 0x1aca4cbc365132d271631b87308edf16d43b7466b8b6619aa108c5b5042124ae1ab892a861f189c18742f785ea085412c42e785ee0b9c07149c380b63f2409c49c18c4a09a41688752937f085c48a469b86c61a6a246c5ad091926e61b18642936f016c1fd49b58a7e15824d9c1e3135919562ef865493630b1436b49ad87160e2407149ab8a7215824d3c35514d514b6296864a934b037406f85ea8d1716b443b836504361a2a4d1c08d012612724d0c08f012608aa4cec2ed0bba182a3dac5ad07ea1ed2397c5ad0e5d266e10b868b8d1615d24ccc0fb016526562b483e30ae5264e1b081e10cb9263e2bd85750ad20fea4c6c5ad07ee1ed2403c1cf100d262e2c88622930f0d840f0819c90f70dc443d480587ee20124c2c1b31fc5232e4658a98832b06dc0ca497d88de000a4bdc03902ca1c123fdc2250ff525d61b2819d033204a44ba47a38f46049a0a1d0eb028525e61f184dd09e525d6047803892e316b42ba496f938609da4b4c80f0c151bde37b8ecf1b5e0a2475349238126248a3a0c1c504d5059e0b3874092cb190c8a2819892bf152c11642bf857e09da19fc5cb067d24de407860692570c1c1914925837a3f8a491c3c50071247e632800291af14cc2978af28693032c1a447fb86ca1fea46ac2d10bdd209e41389589197299c1b68a2087470dc41d148b389c6059c45988bd92da08aa459c229045e0ad40b38faa912b058c11747fb9f22204444a47698ed21fea44ac129064520ae1b889c4905303340658396904f2ca41318a66902f10b42238d32902b15d430f85690ad60c9c409c12900712046184830b007120161b283e31009203e06680cf0bdd201609987b68ff728bc1bb89e68aab3bec2aa8e968f7f059c11547b78e760c9c18480388f6304cc1944757920a1d5c32447ad86da22523cdc52f0a66232a3bfca2506ee27723b4c3750eaf0dc44ea464d86e20cec3a2864c822b045408b86228e930ddc77f474189c608ba269c53312cd0e0e1c184d28a930d6c2a483208e6f138415a41b1893606c42388fa68e6b188427747338a9a157238fc5d106951c760b4822a8e2307640c286908dc7033406583988d730f0c0cf41238976048a359c32d0cb91a862cf83208cf716f440b46658a521572323c53311f118b61ad81610ead180619783b48b531fcc32443c986ea0f2448244fb8c4e02f21a4c0cf0a9902961ad838f02c209aa014c029014a26bc0528029060e0d6c27d8133064e0d24415882d0b5105662b6815888db16bc23645e582d209aa2e1c3df09e516a610c820d0b3e3e1427984f107b6143a2cfc20d043200e22a4c419030a0c8a28cc5af093d13ee052802915ad00fe155803e89cb03e42fb82b11ffd12362ec8604890716e4321436f86de1232210c7350e6d0296052802911ad0de616c87f686930d6c0198a7a855f12f42cd41238126247a052c029014a21ba054c52b11a90296054834900520d6c183832f014a0c8c0a68169030a0ed41b588cd11d614bc325880f0e950326350864a8153032401480a90692151446682af136214bc4be89ab08c22954652812313590abe0148349019202a42a28421119a0c1c475852f116e239431d846114721ccc6528379055e0f441e9874f0c461b1c3138a0888432a0c5448a6d14ea11842978ca5147211bc7ca82af09760f4c4138a80877b0cc431940a98152053431d835b09aa0d24064802911d614bc1de8a8515ee45241bc874f0d8e28321dec02901920d24054814d11d614bc1de88cd0a320de43a786c70c8e16fc50543bd8a5e29d48a483790e9e191c2df889a815300a41a480c9015218ec1ad84d5060e1082098c7d104a502a61ad83490d563eec31d84d502621a4413a80cb060a0514010841901520ef43bf89da826304c4064835b0d5600dc01989cf09c910864b48925136226b44af87bf05b21fea202c63b0dc61aaa064c349019210843108404884305a41ad866504561d5c2cf440582d20d6c7dd84210eae1a42064c3490192101426d897a880b05a41ad822b0cca11cc3ab854a81930c1c1ad816901910ef61ad87690d550e5638885a886930c0c014886e86070cc43a140db8c1a092422a40c9883202a61988fac814b0c1c19784828053032405480a5130e204401440a5815205a406480db12561eb4052863b06b61cc44c781690f6225c44b285e50c860d242948a0512f2133c49182d90aae1c7438f83bd0ce213ec30085ff080a15fc2dd8827131507ee27f88a2805300a4316839480530d6c18380a902d21aac014862d01521acc0648302814b07ec0524421845a19ec35c854901be24da181c50b02d20ae41c7835b01920c1c7dd82c9028a1aac01b802908321ec42ba88050692150432886530d96166403f804908b102961ad8169019202943ab83030d2218841d5c59f04550c0e06480a5125618ec1ad864302d21d5c2a580d501c2033c25c83030e8208ac1d586130c610e561ad830702d2106415c8fbb1f5a108415c835b060e3eec1648399019606dc3a08394869305a41a4822c884305a41c283ab0f2e1d0406785490a96170a054c5e50c760d6c39880c90152036c4958987131a1edc4c28979131e11842678ca0861f159c210411f865e1d0a06dc0c90d662322054c0a901b6032457140db8d6621ca054c8bd0152036c0648ad081b7032435989868153)) (q (ReplayFast.packedGroup 6 0x3c020e8c32d1439070e1e8851b152d06ee08a803883470e1c1d941938456064c11441a1804211fa0c0c053016d05fe10b85b50a2105f610b85b50ae905ee1878a1282ab0fc42774151898226c209fc1bf0e81019e2d1867a80c70184031806719dd049e32081988097012c4cc410d923e0f14001410b86ee0cea084c5b5137d041e2d9857a81f73bdc2c18eba81d302e42f484c104610306165827e817f3d141b68672812b1fcc385407380ca3b247ad85851ee901960328ec30afe3b2a032c5830b023d7202fc2d10bd500260e4800909da1592022c3e30b71006e01883fc802f0d840cc400981d2002400b8095130e006c022854f073a042c03281c903aa1ac4357839f218e049c0bf809d021215848b38cf319c6121c02f8cf080cb153c1ce80e90036011400b845f03a9006e0e480e90012005c2b28501018202fc0e485610aca14c401e80730342068c00d811900ca3792039c39d00e502fe0748009002e07242b285010182158429880be818302544c3884881370cbc31a4017839215942808503115e03a400481c90aca140428184ed013619042b08531030205f40bc8095003606fc06085b50b6e005a060c1c90aca140c0fe83f111d102fe66e89bb19bd026e0c0813f039215942b0853102fa05e404a87971f7222bc00d81bf202e147424d81fc80cb10bc6f04017802e011e0b7802b803e074a00dcdf51bee10bc66c4017837e023c2da85b700360ff40158035002d006e0df808f0036007c00bc1710a6e0b9c0838383076d004e0df816e801f070c4a540098392159428080170392101c2b2850101f613b44c385610a62040c1ce854f00120914125809b0cea166c0078013008e01940d18e4f1c9a392c71c8583085a17ca032c08500ca384c7008e151c12384425281f10b0607da032c181021607447278e4b1c6238e4358858321961f52023ce510216385a009c047018201941568013021a02fc710410d8302042c20e8e36817f389470384a505c1004e1568065010a04342c284b30fba02fc17080131c6a1394702410d855a0194086818102161074719410d9c06387425482e0818303040868e0b021638ea086c2b1010a019c25982e1017e3a92060ce3f0216383205fc2b102a9011e2cd80c10346043402381bb0bee1b6c05f834d02a213642168e3c817f166c6f08e6b03022462023c1a3017e38d40238de4821b068c05f8e371bd2011e0c08046801f166c08681ef055a05ec00781a31aee35ec6bc85f7085a161455841ef9b4a369c6d18da90bee10b4456400f801e12942598dd482f737346e78dd10bee411a007c00f1ba6375c0a8c5f70b0a23ba007c5830ef6003c422842d1b3904366b88db31b6e36ec6dc8da103461294216857f0576003a04dc1c9080e1594280800904960cb412280fb09da261c28185610a62040c06780cb019a0e74879810d02f60e94329864306920e6c2e4851d066e0a7415b827705ba17c4407857d03de026c6b88db31b6e36d46d58da10346129404581f305660e0204dc6c305c61b54865809b02a2367a04dc1f30506026a0f7cd6f1b3636546ce8d971b26068c04581ee856f16bc16e4277920607f643080991175042e08584e483df07d425187dc82f7014412583b7140a19041aa817b202e05bc28e849b03a700d41fe410d8392101c2b28009048a033406785610a6243cc27684e7020604340678641076e194c1a4822b091e1a1a086c1c9080e159402885010012091406680cf0ac214c4879824b065a03ec08187970c1a17044d5864f021a05ec0d883fc82f724542f4410d806e00d451240098392101c2b280fb09da261c28185610206153c1dd83b906aa2834004847b073a35cc0d181d30d6a418c086817b1aca35a40dd8d6a82f705ec42a410d9b1236040dd8d8a8013014420380fb020607242b085650a62139c2768a0d07760d541af835d0c7e19041dc89870a06033c06580cd00d20e742a7839b135619443298609001207bc13b81b1056e07f4086893c83fb018c0d184e503fa074435a90631c1e38640dd8e1a83fb02140e4817d13e237c46fb8def0952286a0f7c1c90a9e07bc10186e503fa068c27281b1056e21540be89f11bda37c46fb8def1bea3a1c25482da89cb068c0c080450f46074a0fec0850d9204360c08e290342074435a90631c8e397472b85f71415002604281c907720424009870f040607f400486c9021a38a2004c009010a1392387c0c70e1e00e411583490ca2289618883c689cb068c085810f1be237dc6fc8deb09520a24272447b8196033423d46c99bca37846ef8dd91bd2376c25286c9034216141c04a1b850a1392506c1c907760d541dc89870196033480b89ab073524f66f28de31bbe37746f484870bee0a1449e44078392101a505ce471c820aac171415183e20542203c051010211442b24017929602ec065801f0101004625b83cb0091003e00784070022005c1c04a09878a25b2502c157076e2806320860c93ff14e4117495586aa0e0c1a5895507651486198821b13020c8432085210ae927e61ab832693bb19042ba49d58c72190a3c2c05d12450dfe0d9816e81430f0425580670116069c1bf915d003242cc86383bf228e054c050477993aa1de2013c7850ee614bc01349d58a5e1e124e8c6290bd5273e31184e9064d1db61af876c83770ac40dd46b386ba) (q (ReplayFast.packedGroup 6 0x1ddc06380d3012e00fc05083050b5a020c048808f01f211ec0f686150c3e1f9a07cc777018e034c04b803f01420c142d68a070746020c017823901a200b400e839901d6091c09b81e50efa0234048808f04ce051c2c18d211a1603e466e4147811a02440478d0d1a0a336c07cc287106a1e22075c777007e020c069802f04721d0c4198d110b0634ca050c777007e025c0418091011e139425683a709b203ac7dd40978eee16d401f808301aa034c068808d0122023c3b6817d05ea187c30885e906a20e44136834d09f21fc2041c08d0122023c04185b50eda05f4126861f0c220d4407c408381a600bc11c8249049a020c29083a30fa61fb441984b3095a02843fc408381a6031c04183050b5a15d430f8611012e03e631880d301a20e4401782390fa61fe43f6883301430db407d409781a60344048808f03da05741cc40838122023c20383a7095a3eec4c087bc807f1ddc06980d10122023c04b817f074600fc0418387029618547ec87bc810705fc1d180d301a2031c00e8091011e0e643de87c50e86123c12580810c8211447dd80638c3e15da01fc7770a22025c050817f039a0cdc069802f047203440498083005a0244047814701f2057c3ce8265007e34a46958d1b19fa343c67484ab056607d40d38380807f018c04980830122023c16b828505b200fc67d8d2319ce16940d384ab07510996049808d010602440478cc919a633446608ccb198e32fc0fa84ab034e1f720afc08d04ca057c133ccd10b06331a132cd290b06343a0afc06301aa034c04980830122023c01f857f0b06343468b8cf919ca346414282ab0956069c2f485f11ffd00fe03180930122023c6a88d211a02345467782b303ea0a140d3810f0f3e451c01f86cd08ca097c0af417f81a60344046839102fe12ca0e6c097074607341c387a6839b028404b80d301a202440478399029603ae1a686151fb220ca050c0970eee035406980d10122023c2b380eb048a144425981cd01420e640a58615025616b43cb40a189660e1c3fc87950e8608f4050424581a60344048808f0fbe0af4314814a839b159c06a8091011e08fc1228575121619047dd8615130204ac1c387f881d71ddc2b3809701a603441ce8399072218a41d1859d01d609140aec7430f7903ae3bb809701a603441ce83990ace18a42ce851107220e8c3de8743047a1e3c050c08d01220e7c0508cc50506332a050c285050e342204bc777012602340418091011e0a8c144835f0eaa1f4c41c87f908f6073437987ed06720db467f8d1f199e34fc6938ceb04ca098c13380eb09560f040d3810f01420574331846104be025c0ad41cd811a024404781cd07a2129432087a1122a08f468e8ccd050a349223dc0d3005e20cc11c847a8a370ce41b685831a250d7e1af877688f72d8c2c18b56869b034c06a85ef005e08e423d834c89f3034c06a85ef106220dc3e7882f0b7e0dd46a344a981aa034c48d84a90b5a17aa22fc45f08f620ba19cc091011e348419c8d0088f7160c23d44a98ace189c2ce8a4f12290d7e29087608513035406980c7003a12a414487c50e863f54040824b091e11442d685530bd10a261af84f901220a241b8851b0a421ee42c2c263187d146e288875c85131f5c14485110f490a261b6883b011a02441318daf1d9e0a24753821b0f8113e627c8764891f031c00e848e86bf13e4151835f0fb513e6048808f03da073430a861f0c8218c4125857486bf0a8c3fa87c701aa034c288879504c613e42d6835f0a360ddc3fe86251faa17a42b382450b39146e0488c3e89f31fd43ca8263018e00741af848f8496020434484510af50d7e3fa80d501a602443a186310ffa189c1bb848f0fe10a8e0468091074a12b42da835f054512a641c87d301a60094018801d012200bc04784e50ff214443d084a9047208fc48a890b0c8220f438282d90fda0db41318ece895314443d084e50ff220e43e98091095220cc2b384a50b36167437987ed0b7618a41b6826310823b6c72184f90c9912a63fc8091011e146c254836d0fda07b40e6854f8c3e277228dc21b0f79144604680910e51139637e84068953023404880fb049612a226cc38705e212b2259c0d301a212b41c844a9853a1bdc3d042bd8c2a0af2252c59b0122023c0f683411499128e049808f0c2608aa247c5ef0b963b9223fc0d301aa17ba23dc0d301aa17bc069802f0472024c68b809108fe34642bf882e88bf1bcc069802f0472035404885ef08be11ec23f85830f9e20dc1bb87e488ff34342d38d1888f7347c2d38d4688bf034c0178239012634fc6788d1700ca0cac3e7441d86ea34ba203c3a5080e12b21d2c091011e0e92203c35f0b9d0f46048808f06b207321d2c35503990e8e048808f06ae1a0207cc08d0746332c07c8cd4874703ac0768d2c873f332468382891a350ce619c8d3c869b35642c08d148677035406987c502ee17ba188c0911a42024c6a88d590b4e20e448d882e861f16cc33042e78d1a126a171c037006a0c42170c3f1122219aa16ec6370c5224d216dc03509c2004e115801304510ade31b864285630d6415882730e350ac601c816d0e090ab62398537045109de15280ff016107f61b18215053d07de1b885a9074507ce080804e83e308e412741ef82a21812054c79b015223820eac7ab13e5074e75f8e5b0656) (ReplayFast.packedGroup 6 0x71a034c069009a06ea073c26d02a208c2042c0e701091ade306849b01fe021a111c5b50446084438946b5865a264a358c62109ba137c2cf8264810f126c043849686a70d4c38c85568d5f033c06f81e48d53055430e866a8d0b073451d401b803a006a340c2f5080519f60db82a0835f06bc14e42238ae61964111857a8bef3bec77685f71e05194e32988da85071f34114426784ce0a0a33dc6150c36188415543518a56132c1a8467391ae2c1a031c21b00c505fe216817e85b711d416d454980661522334c5b7124d087e1b1821e880f0614203466386ca2052186c30d0dcd19861ad897a8a93007c4594433860e1522088c01f022110962a18a2685f30f0c17c426184c2095a143c661050e10cc21584251a9519864978661087e10dc6a946619e9611146a4465390a2226a1a1c52f11061a7c1a1464d8c4e245411e87de807706e401d46098406094a300c37122861fcc32545fb8a0613c22fcc4c10bd517ce3138567122a293c4d445cf841e0efa2e4c2cf04ad16a607f81b08b4b16340a781c681cf039c59085cb164d039e2df85c5163d02165928b2b0b7a2ca2030c08500c2039c4844595854e0a741ac80c0884310842fd41ef83de18320fdc1fb117d15562aa8efc8b270d6c0b486aa8b1b0b3411c4587837a0e622c1c35d065e0c8430a86328b03184c30c89330c6515fe281863489cb139411841a386aa068a04ec2ef013915f617e83ba8a37194c26088d48a2f180c321451186ba180227cc6290a7a178c13443e787ce041a1a9c3530b0d13961da83b302a209b219ec74b0dbe0cf20b7c16f02ea06fc11444d98a6a3eca26bc021006604e2255c0cd09ad12a6019803710060c3c1ff44a7825e04a40ac44a58c5208c2150c2a10461123e1b6837714d111ee0cc8053032d119613185aa8083010446a81c688bf19641108336889f0d8c11087b6883b044c0b84407822606cc0b843f380a602c21e6c98106450c4e31883130c450f0646b8b0e85232ab41488b18877f19642bb43b7825e0c42031c0631fcd0ea62bb857b0c3e190419343a787e613ca1d2c56712fd0e7e1798252826f00d40118136872b19041d9438195e214bc582436f84c6102476a435f86c219a21a8c46106de1c1a1a6c4bd04bd0ce61b1830b025219f219bc5b50af109961b285f88217098c085425f838a152a10fc21f026a0c9a0f5c1b312de24ac089859282b70b4436c40ed83d609941ba8377111102761b083b6803301342274007894e03b4243851502b61aa412f80190d0a0efc003809c832b06f40ca4311860e27e217cc3cd09e50b5e25c851d152d0b061608238859716342ca86228567162c4c542ab8dca09fa151c4bf00910a6e1e386b685130b2c25d829b056a00dc13f888b04f1070e25c81c2850f0a1c6a6842f1ea50a1e21184291ab507f62d882f503f90a163b4828394222a241b68a5884cf099c4f083771451099e1ba8371139909960f587ad113d0986077825883d707ac443425d8ed2232a0fac35903e909160b582b883eb0d440de81c683d721ec43e411d823a05ba0e6c3751055069e4fe8a4b06da29c20bfc42f0846353a0afc2ff04b1057609983650e49051e0498091011e07b4310822a8277098c05fc2d9017d025e2d98096824b086c48540f98a02159204bc3f11345025628084f08107034c068839b09c900b604a86c6804b1c04012808d006200b400e802f027225d409d403d807a1e0a03ac3a3095901ce1b281ea80e311841ca8516807f03540688093011e257a01ec03d01aa00c4024812b0ec100f603a87610746034c068802f047201dc1c8803d0fda1f6c3f283310e861fbc09280fa807b1d8403b8075007e01c401e87f900e61fc203bc3a30de100f603a8761007e01c41ce803d0f0601ce06980d107460e44017823901aa024c048808f06621d0c12a8077042a03e431884a30a9a17bc03980831d82145404b8798807b034c068876107460e741c88075005e08e401f807110661f3c198836d04aa00f410a879d04c620ba03ac76100ea04ae198873e80ef01dc37c87c680ef04941b687d6807b0234048803c80eb15f43b083a3007e023404887ed0fa601dc2cd8a35025612b43d084b30ff20db441c8263007b36bc01e80e70126024476e80751db504ae0468091042a1a6c120829c80ef00fc3b083a300ee1aec41640778de61f4c3f6806101a6031c049808d0122023c25687a109661fe41b6812b107a0c1416c8e831d9e3bbc6d88ef11c92098412e84ab0782039c01e8076825716ec2ec88391082098c0858745120904961b883750f8503e674685831cf503ae21a8124814316cc38640978fc2098c40e4083810616042bf8eb681073bac2c18eb8807f1ddc06a80d3007e020c04b82490486242c07540978ace05f405080f901a6031c1828097121608ec12240f98ace035406980d10122023c1d283870296185417f812a8143159c050817d095903ae3ef89d10b3502862b380d301a20e440be809781a6031c182890b05f2091c25487d30ff210744204083807e1ddc069808d012200bc11c8083012e028407c84b3028e03ac123815d04ce057c0bf82870f221e4c28d879482ff342c2c18d0482bf34842c18d0c82bb12cc04887e50f9e1fc4417879d04c60db468f4147812e03e42598777007e020c06a80d30bde0d3422f831081f3))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc1128754901314041b6471386ca0cb40f0871906be1fbc17882fd006a008c2dc80b30cde409c0cc46a78c3e0c2418587130ccd018e33c8fe700c604bc404405980b20a5614a86a6902b0fac3db48138cf23f9c03184d706161c4a408c32d09f11df601a82b489f318a427c877c874b08941d2480987ba1db21c3c3870e6d20162df8b14870f09cc1c3480187d6208a08ac62b02291ffe29781ba8f9f3bec77c8eff1d0a001c6de41fd85ea16c41b181fd029e08543e747fd8bbe182a1cac54305f50b3619687f481df0bfc12c825701de0b3c16683948ff70d1c0de87f98d2e0c8a3fac13306ca01b419187f387da0f6c3b647ef8fe2086410687ee8bcb0d6c3af85e48fe30d942938329025e1db23f7c3650e361db419141dd85fe28741dd81b7133a0e6a04ec0cd0196033c0ee839b01391f9e20884548f971f2c4404587860e0d5c7d687e50b0e10623f2c30706ae3eb42e881c68fbb037413c838483470c240d14385870a0d2a098c3630b6207f410a82f5029e04c415342838c220a0a3aac2130e6d17d609989790e1613c426f875485bf14e43ee4235873e08d410482df0bea09ea3f0c3490ac11f761a382308dbb0f8c184839e81d703ac36e892d1a911f6e40b8d35086a3c3a3ecc7d104b11f5e2958af88fab00f43e142a18e82058c29c82a08dcf086c373471f81ba0e1438f477d89ca1bdc3be857c894b167c18842838c3a14e414184a48fa7033c18247cf93ea094a248c3e10921067608a813880b3015402c819c8f93159c3ef83c313511f1e18084028f87131c20147b784361eda3e0c4df0f711ef606780ae8f73087410780388f6f00f42bb83a90f5b15a42b5839e889f0e7c22743af875e15823d5c53b0ac1072e53f884f039623623d4c709009602d405b845512ae008c15147a7909a22dc04c885e8df318ec37c46b7947e16bc25886b68993131c129447b899211520ddc1bb15d90d860d684b90f49005e0eb836102c611ec0598016872b0e5430340478cfe011c0d647a589b6064a3d1c7370c451e7e065897289c718e426d86228187030c305434f869e1152061c0c3056508b627084e3056a0dfc116479d8b5e1ada1cfc135073d16a62d785a90d9d1e6e09681588f3301743ff47958a9a15821cfc12d00710d5603f839e82d70e8c18383551f860cb420c816b0ef6078e0f1857c8f270c1c1aa8fc3065a0864296c41912560dde0898138867b0c1c196869a82a70ddc296815306791ce60e886b30d0b06dc39c81e683a30d740e8448f82ba1ac21b6c13302ba1ac427841cd839a27640e6848f14450736342836d039a27ba3c8c6e504f91e3e0e5809916ed1c5e015800089ef150c3a981bd035907ae2d8871681d303a4136415183d60542245c73709e10bce17282f301c5122606682cf13b509be27b826e890b12242458487090a36fa245cf0709163702244cdc31e2e12247844741924a3f8c29f823083371d040cd47898b720ada1c3c2350fb10a6612a825102060202144c7d10532094a0d1c4d7064d05461c3832d02a2068c4d3824505fa079a0f5c1510a720a220a8c38705720544183832d0346269c34d82eb03d51b6607f80b48003000436c46f180021bc237bc0010ded1b3600086cc8d93000436446b180021ac2073c00101cd088e000822289cb000427241ef800207ba263c001098d113e000844e877f00041df445f8002117a254c0010951195e000865682b300040ac44a78002129a04ec00101390a6e000829a8f0b00043c2415b8002056a158c0010561196600086588f0300044d6477d800226ca3bdc00112a9195600086548cc3000433046638002198a3bcc00112451dce00087fa870700041c1476d800220423b4c00110091d9e00087b68b3f00042cf475f800229e2187c001061d1c4e00087128daf000436b46bf80021afa365c0010d95077e00081de8bc300042f0411b8002046a177c00105dd1d760008fa28eab00047c840e38002038a01cc00100711cde0008f848e4f1cac39344638a7227fc39b822c859314e423140c184fe0304164826c83a718dc0e946a1865a0d7417882150d411d1629e84628d43144c12c90d1077519de32083208cb714e42ae44a58a7209a2174c0010d410a2633b8613070e1294137835505d208a415b865b0b5e0a222e7c0010b9d1d064c2819c8e470f7c277471b800204bc409402786ba2604190400180021e0419987230e36009c3c0471b8f02141c38d472989fa1a7238dc6350f011c1e38383228e330d84858470f86ce0c9a27ac13309e91c2e099870704c9054618381508e0f18842784705826613ca37ec5e904d100063c0875f000113d613283678c4213ca06cc13309e9035e1b38824800300043c0406f860e1792036c13306ca01ae2798621064500063a180011f3e1de43b9400181b2035c3a183990ece1d0c037806d00021f24404837500d618c431380fb1001009e3a1802683a716c44dc406b80da01ac0e946f986ae13520dac4db03691bde4d684e482ff05fc6ae891d1ec50a360428f4682ff0a340bf8d568de705b41b445d58c2614142ea46f1811e1ea2373c5b312291b6e134839a872f03441d183968db33e1427946d5882228d2366c6390c461b2627184e100711b1e2b281b90ab91b0e2de80708a270d8c2894347837a0d1c08e41bb8a662c2a0a8c38706aa) (ReplayFast.packedGroup 6 0x13d40a1825705fe0744106835d0b1a13e40ee83070b1a0acc30540098d4211941ae806b00ba01d410986a100ea1194013806b00ba01141ae820d03c60ba43d680b10b720f1433780f5000600240a183ad028101161ae84ed064601d430d876d07020114337406b88ca1a8403584ef00ea13d2035c35d0d42009c232806b026a140c10d820d023e0a440bf80c50cde03be07785a6823f0d74232820d004e01ac09a80770f5a086c27483190d4219b408f825705d615b40b985a7128a19ba08fc20d023e0c641ae823b046e0eec1d981db02960e6c0b58406823f09e413e80cd01ba038422f40ef82e603ac55640278d4211941ae80ef1f823eb41948309095a04d43d6811f01de3f04232862109de009c287411f89da0f0c2c187da81df11941ae811f01de143c10d8219041a1acc0e881b703ce031c3d6883308ca047c35981d1036e079c06384f507ca03be077811f88ca0d7408f821b043208341ce80770f5a20ce1e18713839e229a1cec465023e01dc27a84ee861f0c3c457421384260f8c3d6411f8a1e11941ce811f0e2520c60b980ea905f3edc1dd47ad8eda1eb2416c4cb09a222e2415c2430579207612481f307751d264f58a9f14661d2454f85331535205e07588ae8ff70d7419783ba8ff3434419447f59eb23d4c2238d4c804f0cbc01347f180b606723f2c05b07fd1f6e0e788ae81df1cfc07747bb806e3eca195ceff1cb20cac75e46478c8e233a3cbc49f08dd0fee1fd87738786073a3b3c035004604e238fc13d06511c0e18383110d56016c1bb46b1819a03740f3456d8ada166c49883d48b3b1ac42ce428b8516243237ac0b1019a0aaa358c5351f5613620bfc2570b1a0eca075c0eb02fd1a161dd8685076513fe27f8447086a373227fc4ff085e374a2d3c5b90f76126227fcf6b1eb6169c774442b8ece10ac22384391a6110ae69b843b1e15102e0278081026a0ca21a6c7db06990e06276836f87be1ac2187c4ff11bd0ba61ae84f509de13c41ef812d061e0ba2140c9071a6a10ac69941ad819e020208fc1ad023e1e5a0ffc281115906b6281809a823f0cbc31a811f03fe06b21a6cd371e3e10bc78941ff823e102c05c807703fe0cbc205835d069a14447db81870c621854190832303e613b438141ff89ea07fc290832f06ba18ec1838fad1256106438f8219041a04b4276841d0eaa190c2dc8475045212643cf80ae869b102c197835d0e52061c318861506420c8c10c84ed0e063ec437a422187460c1c495856f044109ee3b98380835b07fc205832f06ba0d3428883b31f6e00ec08282eb030e1bc43f2827b035a0dba1a6c1ff0a42102c197835d0c6201dc3f886130c1e18543088fad1256106438f820d09da0e7c20e86430b7211d4114834d07a91fc6807835d0ff6002c39481ad030e0dbe1b7885311fa2374448815311a11f6630f83d48adf187c2b6856f0f5b0e7c191436f93a628541b789288f4713143698a1288cb1194464400fa006003c11847038e0616f42df88f288cb1484460406780ce217c471846511191c9e52382631281119639384648f2f1484453477b84c6250a1c0cb0d0a660e023b9c52b07011ca607090bc80170714005825e8e27226c389872911ed0e9616285e880030fac1d28553063a0002394c729065e1cfc3b988f51f3a02e479088ed0b8a23e23b9c5050a422b4a389c89b11ee23d438988aa8ed313141ea46798fb619e23b3cf1f1a6a11047844713865e1c4c46d84d118d10886274862281e703cc11082f185e20ca2389c32f0c6a140c46246458aca1b1c32242af8c5a15342ed82ae80cf239c03388e28e1f136c33b83c504550b3e167826c8003084c00047058b421fe2370c30b061215e41f083f500711aee4bc870f07ee1d9a2d4c5a90eb91ac618783228cef136c45e81ac8cd711d41154663957a133c56745f587c61db22f2c6c703c906160c2822e891f16b42a343398b5a265c33142238d760ce411143d187d6086c35386770a8d0cde2478704844b086c11242e187e2041a04bc66b012e1eb4170421f86c61cec1e883370c3e087a227c6bb0b6a2654108857b07ee113a1d3c84d13be2262187c621074d0b360ae82cc828f051c2f241ab805e06aa152c491061d0896152822485bf185416f422582ba08922e1c15d0fe90d6e0ae85f480df0d6c0374549806a1522248c569092112a626e85c288bf0e8c3bd430d805e0c320d5c0210951001e0d5800687a31aec22f42b187a20ac233dc7730fe119e67858f1308463c7a0fac35903e90cf6099867902ba0cb435886b50e250bc602d813c82d70c1c7f3816a83ff0cb42898135067a0bc433d81ff0f2d0a960ae876883eb07d4520427f854e0a94172827e8cf71a6c10a824f0fa2020437080cd0cf50ad63d282b501be1a5c1b042df8c420b7c4ff404781be011a314c6290c6e1e8a3cbc2150fb21b8226fc62109be13742cf83248d631ac42e187ee855b025439640c39f6e079c08080c304ad05ae3cb816b055a16e23d1c1590f45122e1068219063a122a3d8c3650f610e5e06983969027086402d83288f3718842e183a68eab0e7c2cf8328874f0c241cf83a70ed919f633e82308cdb18a431b84f5065a3f0c336862304321e6a27ac32d06ba188426f83ed89ba0ba204ac3ed07b60e7c39b809480c7018c40940178196005a112c13309ea)) (q (ReplayFast.packedGroup 6 0x86410680090e72003431d86130c3a1cdc0ce400d83ce1ac4061807f04c1002e00c8215002200a400c821500ea0834008871b0136003418c8219065a00ec31c80170d9203bc2c783b90ff6002c315840d045100ee008813300760cb400881330032003410d835d09fa142c3fd83b303920dac56788eb0ffe032208dc5bd100903be1d5822e8137002400882cd065a1cfc46440118032086400881390226003418c8215065a0d7420c8684802301dc00c820d065a00241ae84f5025a1d541ed84ef013604b41ae807700320834196875500120f6c27a800d0632086c10a821909fa141431580ef09c60f4c3d28229002214a41b5821311fe192c3a7837b16322b1428f88de81df18ac18c835d02821a1204dc12d06ba01dc00c820d065a1d5400483db09ea003410a841101360044077823f08a9026e1ae868480230ee41a586b104f1003600c8215002200a40088009059a003401dc69d1191005e27081630cd6005a006c0770032004408d8009059a0bf4175832d0a1618c4309800d007607cc071858f08ee08aa01dc1d7112a0714288400d865a00640048011059a142c318860f042a086c17586d100ee046c17e8249001a038c7c7840f00750036196801900120b3428586311f4a086c39f80df03ae3e5c28881bd0376239404d83cb0019026e19686311f4a1844307861300120d7404d83d90fd2066424983d4813711bc006403b971216e2008c01905fa01dc106821b04320cb4004835d227a00442cf87ad022600ec0a582b9070612dc464809b089612640a4414b8076004419681d10e7e052c02441d1803201dc008832d06ba083410c87ad119100ee00c82490012116400c807700220d74106832d04321eb410a81d100761ebc3c9800a83a30d7400c820d065a086403b80110f5a08543c981d0837706ec29787d683a30cb400c835d041a086403b80110f5a142c39f859f0226045c10d814b1f2e02240d286d10152003447240118032092403b83190432002401a813909ea0f6c0e8869d0022115a0e8c019043200d409c80090a0a01dc27a83db0632092422a8011882200441e7862b002a188a00cc32d00120d747d683291f8201dc30d86150c3e0c24164806900320bfc0e882510b1a07742ec86d480330cb41ae83291f82186c30a861f061201dc1648069001201fc35386211f5a006416884e507121bdc1dd840f105e063c33782970b720f6423883d4865f0f04295867285a30cb4004832f059a0b42197c32d00320d747d6868485d311dc2a082288033002400c82cd065a0b467e08615053718c44644019865a3eb47e0830905d60d74194861b0c2a187c03b82c900d2002403e807f0c4204f43f9801909ca0e2c37b8347081e0d841ea812305350066196807700120b2403e8fc106ba0ca409e87f30c4213bc004832d1f8218543188077059201f41ae8329027a1fcc30d861f061201a4168807f0d4e188400c83d508ba2c6c47b8b0912d62c4a168c41110550b261968259065a3f0430a8631065a3f0400480770d4e2b5c19682eb02e63f04184830b00ee00241ae87550fe61f9a155c8571086216442e885b02a6218a14dc4b904d1013e0278081009a0ca214bc2ab053905262428abc828718e431e8003021a1e5a00ac0030292050c11d801483e707cc3fd4213892e12642db85a7220d07ce002851082e73f0412a8309047105ae1fc881682971ca47db851081b313b44e140c59e7610ec79540a1839e120402cc05902d6112421e84431a9501b603680c5085210ec798406d9e5234ec2178f2680b305ac02c843f086e357202ccd4f088a3d5a013c1f30ff10026004832d004e0d7440e832880130cb4013800906ba04bc868857d0101009e06c85210012028406c802706ba0cbc02c850903c2158439f84c5069a229a02cc15d070201b2013c00901b20cbc01380590a42052a02cc71903c20d741948059130d052e004812f01b2009c197835f0e3207840a5835d02e60a540cc81bd12ca0a5c2dc4173865e0d7c38c81e11f5a149c30d87e90d5a049c0de86bd05920012013c00901b20cbc0508509004e01b206cc1730143026c00480d904260cb414d83e1014219ea14dc0d9053601741ae800904260cb4168883307fd0b460ae813306dd0a6e004821306ba0cb4194812905360284152429b86ba0364196881300121c2c1ff8773115d084e06c800904260d6c1ae832d10260fec457421386da0fe206cc00901b223220bfc577075215ac2b4871a82d71fd40b58439087635820b5cd5b08823de20a5c16b0012052c0b9817f065e009a0a5c09b02d600241ae868b119204cc385814b09e105ae0b5800902e60cbc036817f8d6a14220b9c0090a1a0cf4287416b81360cb40afc42b115d002619680088283050431d835d0dca10141c2841c8297186426e805d09aa0ff20a0c30706ba1aac3ee841c823f101c2b24101915a228426788a481eb0ea409a83be81df15b4168859a818b34f42118d40801311941ae800908160bf408083ba816318ac14d406b8a8a01140548f76808b20b446e84cd1169009e1ae86310c6a18542768322801311941ae86a100123f0419480750c360c2409a866f0f5a009c1ef86dd02be16e2013c465004e00247e0862109de140c30d866f06ba0ca409a861f0d42096417f857701dd002623280270d42002403a81d105fe) (q (ReplayFast.packedGroup 6 0x19c1838fad038e1a6c106827880cf006402780cf000a1b8c3e88143019a040c033869b042a188430a829680cf0064027800b0a06033c00286e30fa2050c06680c70206009c04d83210646083410d839f09d222bc033860b031a162412e807681370064027800b0a06033c00286e30fa2050c01386210616026c26a8561115e0d2412e801313c601da04dc019009e001437180c700f61db4005850301360ca417c8979047e0af4148811384ba3c0204dc019009e001437187d1018e01ec3b6800b0a06009c276831900ce154c2e0815280cf032c06780670dc6050c241406785b61e5200cc0670c6a002c0338019060e24ac7d682190d36140c034406780320c1c4958fad04321a6c03380698272044c20c4067803224ac1d18fad041a019c10c873709de0e7c1e1821b0e25019e04d850c80b3037401f82608033016400280d1018e07941c98019004a023c07687650eb21bfc3b8405980ce016419186150c6601a4464405980d20164079c52111910166034876700ce1f9431a88af00b2019e03480670a26085409e802305e203cc286812b033e19e4550406780ce0ca419186210c36185430f83130291019e0a4812b02c61adc0a48521114e0524095852100d2231403388e682c705240958521000a01a43188615064208645018139006a067c451839301da238c3d384091b8d057e05c815384ba052e0428f0282931434034c09b0e0e026c096814909de052c034415185023cec6a1842f1e65052e36e85d6829318841f6409b8016140c04d809c8247158444787688137002c276850302bd002e00281e900160e8c1cb8019004a01ae3b187750f0e1d943ac81530ee10066046808f01da1bbc3ac400b80161a6c30a801900d618cc464406b8a120066005869b0c36085431083070c2a026c17b83090a260e7c00c81410e460444319862100d504460c187a48033002c289869b06120e7c30d82150c420c1c30a809b000a0e4c27680c50cf20f2c3d28545015203b479e8f2d08763512005c00b003218d446440198016142200ac39303d203b4377884a801700640058fad04360054034c63511d1005600283070b0e3eb4066840b05da083403485a504ad002e0058635002a02760068328802b002c31a800d00160c8430a81228017002c04e83228017044410682190f5a00d400c800509da005487180b7001616bc24b80c51f8a19e200ac1110632083410c87ad006a1cdc0028393003200540278249047e033c3058143101e15bc0a5859c802b13b428c8319006a083400283930176031433c83cb079e00543d286230a8a052c0c380e1047203b40548dc906561f2a088c321013b1854318850e8033001400c83071f5a24ac2c3820d043604b41cf80dd01c200ec04e84750b72275204ec54b05f501a631d814b0441006600c804f01961c14034820d04321cdc10d80050f3e03bc1c9826703763bfa00cc069041a08643d680350436001404e811109521a0c05b8018822300d410682190e6e086c002839301da229c08884ee813b01a410682190f5a00d439b821b000a027425480b7003219fc3bc8012813b0014034821b0432031427681490c1e052c32185b90cf202743de81868297189c287414989da01a418c80050436083410c80c50f5a0e4c13380e50a6a19e2034c3290642185403481238246050631086dd09dd048e31988e882231de41ef87a5008a1514091406986421cec19484ed00d2013c07a85c1019616840028393020618843cf80ef04ce0442091c0a91e7904462fb827b1dfd01a619484ed06420c2439d875501ea0ca400280c500d2240412c40c9819a08e2062c4fd112e21fc45288b106862122034c32904b2001427681350cf201a40c380e10fa501a601f84ed072619e41e584150f4a169c24e854b01da02a403440c3818a350a04ec4990d1a19e204dc04f0fa2040c0668296812b044405d408384ce01de78080759dee10b477d406b861e143c453872300d501a60228f3c80c70e4c187850f002303b4008403f81ba032c182403b82e21a4200cc0ed072607a40ba86ef109900462a280a91e85002618281f0800b00141ae832d00ee00640f1800906be1d143c04009800a0c0c0068009000a0cb41ae80770032204431b83291f86185430f830909ca01a41c48172801300140a8832d00120d7403b801903c600ec31b8037006a008c008813900c6144c19186210c2a187c16f84e50dee0e241c5853d081e1b6c09183d507b216e43374019800a0c0c006801880770bfc50e87fd0f01005e18188c880170b6c01f8038800b0d74196800b000a0ca41918077041a1854008829a800b00140058009041a01dc008821b065a3e7c56b40118012025427a872c800b002c004832d1f863eb4310861b0c2a187c1848083055a00440ce807d000a0cb412c4005865a3eb400b83ad000a07142b0800a802f0cb41ae800b1f5a020c0048fc30c3e188418482ad0c2a186c008819d00fa0bac3f881e3076a076c0718017082605ca00bc455001100461af871903c200140e28560801b086c474400b865a002c1ae83230c2a18c4310800d09e22322006c32d0016006410a800906ba0c8c30a863100ea188428587f309e5002e00c821506ba0cb403a800b05fe197450e800d00520274394815b0c1500361ae832d0016287432e81b705fe006410a80750632) (ReplayFast.packedGroup 6 0x148400383650afe02563b387e480c70164027800900b2001c1ab836306ca1904044809b21c6434403180948137001c018800900b20d9404484d703050256868804d0ac204e4040811703260d22044c6410a061604277405980620014003835700b1020e1fb85f480ef1704081403182560034018406d81a603541314063893e15843b3896c8063001c3208915023500461b383248017137c2794009800a001c1ab83650012086c076839303d20522004c0070c82002c3868009064a187c370800700120c9400586410e1a1e6c00880b90c2a0d5c002839304ce18c40eb40118c8204ac48a8ad6801300c400280090016001c1ab836306ca190407984d70ece07ec28487e50bce232404180110c661a5c30980ee80230e4c00840098062001c005800506ae0e4c1b183650c82025c09a806301da229c00486b909da0542004c3930011018e87180810bce126c06580cf0f3e0f7c27586970111011e12e81d68063001c320812b122a001400383570726143c18782671df9002e005804f000e002c290800506ae0e4c0188267008d00260368187033e03840678037001100c6003800b025602e400283570726018c04d800b0c6a018c0038365000a002c09583570726036403b8037006101de003836501b2018c09a8005001604ac1ab8393027a060c0d6818680c7001c0058521000a0d5c133404f93020c92023c18d15a900c60cf813c80170014003835707260d8c1b2863f0c82002c19286210c2a0c2c3c8825d00622454457804f09e6011c0098076808f1a4c50480470d0d013e0b98ae68017001400383570726190412e8031122a002a018c0b9010a320a005cad7000e00141ab83650a1e04440314007800a002c0e88031000e0c1c7d6888b0832161c219816102d203843ca4007800a00c41c980bb000e1354307863104ba039412486ce800f02ec10d81d100ea001a013c23f1485001e0e8800b0176086c10a8219013a049c31a86310afe07cc30986150c220fe41918007009e128c3f783d5004e156c0c24027833214742b04007800a074400580bb0436085410c8095013a049c2bf86310c2a0c8c076812907f2184430981f30c6a08341c98179004e001c7d5820b027a229a003c0ed07f20e4c091855b130a001c41888a6800f3c0477f8485000e1d2422084471e51049e464813301fa053444988f711fe218419f88f0823704ac474410f83e2066a05dc00b0642185431880618f622322018c0311f5a086c0e8806100eb3e7c4744061813a00c41838fad041a002c002821b0d3610642c3859302c203840c3854d0172229c46688e511ce23ac471811b103d00c600580310fde001404e80590a421dda02cc25d0726052a018c00503a200c47cf825d072602740a540318016027401884e1009e00141c980ed01723c04781807503fd013e0f384c5045100c602783cd03a2013c2908035000a0e4c04e800b004e043c34d80ed01ca190c2dc86350c62016430986111fc63f4c01881e70786131424c818f0ac100c601a8fe30b7200dc13e80bb006202e41c9817905020f1424a81270ab6130c07182a9114e06a411081dd096a191c003806109fd0a061ea80eb08ba22ac14088a8821f260402740079a7e33ac67f8d41199e043c003428194a622c20a9c1a91ca63a1408787ce809f027405c80050726054a013c04f004e1f820f9c2950166012c0f941f18166032c7f140c983060a64064804e80bf038402f8a1883c7166c2e081e2813b04ac04e800b026607c213dc13315ad098e2f5826283a3002c0e883070d3600a213bc0e113ad098e048839310721e843f68841107a09743524257898e182a11fca6f13ee24fc4a88aca84433ce47a0842f1a8d084e571877b149107860f08523103507ce0668260828718843ec413d828604f479384391e61050e79b81431e7d07c609588c883cf024c1e587ee83a300141c9800b03a2148431886150d36149c191820d0266069e13e81a683c70b1418241d1801607441b688c883a3002c28785c30a15069e0d381d083c32ba440c8ae483bb351479a842f1e79076e13b829e83af0a4414641a7834e1dfc1b883751391074661f872715a506ee1848182831b198c63c418384b20b0412a4175810a2c945478905142d05ce5618edf0e4e2b8a089c7a104c61fb203bc32f0a8a31f2005c00b00ee3e7c08941638bca15920a5c0b90295040e47b889311f6218435288fe80ef01dc08182150432058c0028103043605c61c9801981da0062054c0ed072607a42a280a905563a6477082630ca5058e183852c822701dc464410380ee0c8430a8103077a2322081c6150c62142a041c0dd0196002203dc737055901de03b8219041a002c04181030646044c1d1807a8227002c03b8083000a083410c863502060c8c03d803d022501ee39b807a82270e4c0894149874e3a5a081c621063213c2041c00b00ee1414006407b873e0f6c277407780160c8403b8fad000a18541de83930e6a1fcc01e811280d71c0403540778642187c19484ed0cce3eb4002800b0a0214141c9806784ba00660f483a717f9002e0058019004e159400c804f0196001403d806700ee1c7c10d80cf0dc60334081850d025625a4041414388463cba09ec42d084e3ca2041c1870bda020c0e6809b83fe3c0a03bc30712560ddc34840678032013c00286e3019a)))) (q (q (ReplayFast.packedGroup 6 0x88c1838357000a00fc04e80c68063001c19888ff000e0cc400080310056086c1d18311060e18ec0bf8059015a01d438d40658b562b8a02cc005000e0cc4015821b07460344000803102fe021405c804d00b20dd4442405984360edc1d1831102520894183835706620a940d589b7016216942c987790786168c0328ab7153a1184554404d942e05d44a6837506f100c6015821b044a0c1c1ab80070662001437385530212200c01486ab00c6164c0b0850d0e650006003833111fe0d5c1d1802b043600c400083eb0e7603d2000c031000200ac10d8311060e0d5c00383310346033c2d283ef00990006015821b06220c1c1ab83a3000e00140848001013a02ea018c0d10056086c188830706ae001c1988059010a02a402d80cf07c60fc439d8031015a23c406a837513da168c06240d58162168c45740ad84e602b2067c37704d63eec1b5825b15ba1f8c3a5872b0b5623da054c0070662016404280d10056086c054821f0f6e031447840b18fc610843a686710bfa24ec266893e8153016418383570056086c0d185a5009b0d5c015821b03460c4418380050cce151c30e86110b6a10141bb804d01610166015821b06220c1c1ab80050dce154c084805b138602741f1873b015213ac218859b019e020402c40d1800a001c198889c818f114422581e304a502b610a8311060e0d5c00281f51f76033417280ad053a062c1f940c5910a253c3a686710bfa2182059c311043208341838357074600142cf866102ca1b8c34880b30329030e119809a817f046434881c104d5022612681ae80ff2a4c4f38939021628ba03ec5d1013501be4ac8a6716562a645108827017d017e03e8252807f00141ab8307062200a4388809d007e01fc037859b00be17e42b1406f87460c44253830706ae1044209871b0ac604fc186403f800a0d5c18383110e22094c044803f08b2158c03784130a9902ee26b86ab06ee01f4058c25314be02240e340a980be269449885f9013f0bec01d409d846e051404dc1c7073202560e381bd1f750226371855080eb18ac1e3406b800e0cc456b406793ca2a1a031c0e104ee28da02cc3c3000a18ec1d18031059605647d9820904ea1f4c129403187460e7c252402b800e006e19888e88033001c00ac3311191002e287836c80131b4c30240078012001c1b183650c8200c400c801300161b3c32f83010962021a009c21b12e2187c192400b8026001c1b1836500161c2400c8031000a0d5c00d809f00b23e7c31a863108a2184c015820d0f0a05bc00a405980362b5a015c1bb0649006e01880090026026c00380190c560014320836500b2002c1ed83570c7e01ac3f984df064a188c10685708027002c0188009000e1904027801307f2200c10d81828027001c32080090062002c027806306c60d943848019000a0d5c1c980670036068401584df03060afc3c2801302de01d42bf81e901da02a4377884680eb002c0038641001200c4033801b009e06840c1863f00560c5c05840678436263404440638c0e1724130400b800e0d5c002839300620064004800b01da1904302806308aa036c03e83251e0200f43b684b10285018e25f876a8017002424780190062001c1b283570c82001400586310c2618542798325107e011c13380670726018a033c2490c19018e78088a300c634ec21a8f2680c711042138d3c80172b5c00c8005000e0d5c1c983650016023c04680c701a209743c681e50ddd00660048007063e006403a806700c620044644063800e0d9400c805b06c60024320831f00ea1d6c0578067006200141ab8393012a1d9c26b840100c6060c367844d00ee090c15f80ed10c202743908ee2812b001c1b280190012190403a8067006200141ab839309da01641428095089a18341218f01013b07a42aa80fb03963a5a04ac0070062006403a806709d60c7c31f8255030618ac10140758032016c003831f006200241b28641011202542768635000e19040048031063e006402d8075011302ac3ad8081030501d600c800706ca025400c805b000e00c4004864100ea0204180893680eb00642768007115e016c18f803100120d8c1b286410eb6060c05781a105ce073a00cc007063e0024411809d00ea001c00486410112013400c4089800e0c7c1b2808909ae00c40c1409d800e0d9418f8009104600141ab81708113001c18f800900620d9431f8641000a04d404e8059011222bc315875b053202040c180370406067c2748286813b001c18f80091046027404d88e8813b001400380090c820c7c3ad8365026a00c41ab8081030600dc04e8635033e03ac062409d87260c3c457825d0a1e030a04dc5050c69016630685010c89013e02880198eb60202004c009000a001c1ab8393009e3e7c0af8005000e0d940048019009e01dc7cf836306ae00347cf805880ef01fc2288162809f001c1b28357000a013c290817080cf18d4282812b06ca0c7c26b806388a2060a027c8c9000a0064004800706ae0e4c1b283eb00cd00660048005000e0d5c1c983650c82151c0278f9f0031016612e839304aa096411b828f00ee0c12027c0070c82151c4744009800a001c1ab839306c6013c106821b0012069a023c4c506e6061a004c04f0436001c18f803100120d5c00280470a06107c2fd404781720e4c023404f80b2013c004805900c6) (q (ReplayFast.packedGroup 6 0xcc4032806f91f622ec47888d311be23dc29586c280d70a4403788fa80cb0cc44748001001e07f4198806d062a0d8c10a8637000a16d4108817d089e151c308805b0a4a019c035837703b60d54135825b07e60dac15382d511f62274250872b00ca2b72037c8a70a1e0c3c5618f7880db0cc4007821506c60c9c30f817d11d101ae060808900ce094c17280e90722037c29f86fc80cf08e42c682ce80b311ec2b0404f8e6e0ab438b402b935614e4357822d08c608a43be837e801f0cc400788e88037156c33e400f8002006c007831b1389003e10d801b12e20004308800f06620c4401588c8807701dc027402b92e2184430f861d131a2004278850f050600ac09087830cb1006e00a800100360c6c3c48331003604d4096831506360c7402c8005000218dc03383a30cb20efc27584ed0c4600ec031c1e900be227201dc0630075019e1988005007d018e380865b09da0efa02fc861117621543c788de8077157408f85cc803700ec00d405994061b6487180b5016e094c0668021047100ee000821b07520c4401d861500a6020a01dc21b07520fac1fb83e30622000419883270c8202ac2ba861d0c2213c4007850f050600ec090803900a7034c25980e8808b23ec430889d1176215416c80991701010e31b80d715ad01061c880e8807f224c47d8861110a227409d88f68077405c0d981bf0ac100c615089fe8057405c0de81bf0461009e0228100803f131c367401982ba0cdc099836507b61fcc2cf83268003007c015821b000225c430b812500320134098401f800a001c1988019000200ac12e85ad01560e4c13e889310c2161447b40198002007c340801f000218ec078801f000200640fe801f015a085418883a3004e0e7c00c83070c7600040038331006200ec2364031803e000400c8130804f007c10a831106ae00042d882f5054e014c05680190c76001c1988767027215c408a401f860e0e8c000801f004e086c19c4027803e0064183863b0002001c19886f900d604cc19b80750165007e00c8005003e0c1c1ab804101c2037c03184bb098201f4019809f0345007e1ab8001004e007c10d88231002068c381401f8002009c4ab8019000e0cc4002801f006214040b14031962e0e9c5898a0f16362a1c2e583c8803f001c000801f00b20c4200fc02700320c1c1ab8001000e001418e84d70b4a018c00f402780320c1c1ab83a30002001c0028675004e086c2d680ab007d009e00380010cea009c02c80010df200641838357074618ec0038331000a00fc0d1804304a60bb431580310136081c4e74027800e000402c800706620014000867500320c1c1ab83a3007e068c021825305da026c103803700660084013862b09c5010e0a780c2807f1694031803f099100ee315840c8063159436384ab0d2206d404d84ef034209e2013c03b01be2a5c013402d8d5600fc20e40198c76000400c80f100320004002830706ae0e8c04e8029005a17742ed809b0cae174413c8469076e00dc0a382ae805b000400c8029000a0c1c1ab809d0746166c016895708262674071862d0cad00b60008005060e0d5c04e8019000e0cc402c80290df2166c4f1830706ae0e8c1888265094e1c442cc850d0c26157c38e82ae803300040f580190002049418383570c76001c1988005013a00c42ee85db0136174400f802d0c8603e423385010c06010c347807704a500c6002830706ae027400c8001024a001c4ab859b0062104c3058163048e140400f4059848e182a018c005000e0cc4016c3a71612283c58d8a870a5e00b200fc311060e0d5c1d181a30d5600fc1bb84c700bd00660008307074618ec00c801f042a0bd42d880ad0b2a0c443e8805304a61644159858b070e067200fc00506ae0c1c00080190bba026c003863b066202742e882791216008401b899f0df2190c0d0860304a602043718aad00ce04f200cc001111600041838357074618ec002809d0b36271c01886f90032190c2d680590d2201b401d841d0066007c38b406d85f614dc12b405981be1eec01fc0dd04f20252018c005060e0d5c04e83a3000e0cc400c850f0916001c19889c70002166c002830706ae0e8c188873b026a009c17d813f097a095a013c50f061e07a405f803b0a8a0cbc0658ecd1ee23dfc7518eb51cde020415d808b095e106c6af4001800e0cc447d80050056001c198800107260974013803f017202146428f47102a0134018806e809b086c1f383630b6a088c3b7817d04220fbc30e861104fe1bd40ed403184ba00c44a1804d05b21fdc3f1403f800a001c198802b0436009c000825d0aa604241f5806f006201644a183790ead009e0028001000e0cc401380850726097405c8c82804f00ac01f8225000a001c198800104ba1b9c084806f00620164571894305b20e8437586ed0dd21b7c3388f89004e17fc3d984cd13d901662df8ae2807f00140008393000e0cc412e803f0172021447888af0b463d1a01fc0010056086c0038331000a24542b3855302121904036803f01060f8c11a86ba807f09741c981a304fa084c61f4031952601fc2df847c8003001c198802b04360344000822500620f9c111803f010a2bac183835715ba01641ba89fa80b319243a587510e560df45308953127e16ac529825b08c23eec0b48946807f00ac10d83b707460c4409486590cce) (ReplayFast.packedGroup 6 0x16bc00f86390fd6029c28e8643140e11d4239809300d2008400a81c503da011c30f8a0100660fa402889a91f660904318804880671464480867f1311008631c85af0fd6029c23980930c861dac2a18014803f16bc00f8639068a190a00fc5af00d201ac1638207040a11cc048806d038600cc010853b003d00ce2d786390c0a193c311402180d200a403585af08ea01b40e182c700660084239876b00de03bc12f82450e2a2622037c207040a01a40a2854b027e0d5c4d48627135d01b631c87eb014d01ae2d7849b00d216bc50380870b5e18e432180ff140101a61ac85af13a9019e43a86cf10ee1d0c123886905c221ba01bc5670ae6171c3264023806e008c11340658c4e260c39e406386ea272a030c8f104ba03ec780405f8b5a29443a184c10e7e1daa020c6c90f7e00e200ac4c71401004e02085b502121a0410b8669042205f408382e10c220fd47dc805b06b2017c0308013002a231c03188c30b46228a031c39303c203b47a34015802a019c06682e513b5004e05c80130029018617088c880bf085c334817d0c220b8400085090c5e264202dc5b5133501664be864280af224c47f81f71139014e29784531455013e30e861f0241013600b886e801b00f411e8637009a013c02987c50c4a019c10180210066080400684e7054a1492029c04f000208f402689770b2e26f44b886110ad6019a027c04f00020cd40268001002e21a2027c001066621da026c00110dd012e78d84871b8901261a688ae808f1d7c0f64045921e248430089128087000419a40418c2e05f201fc1b703721d4a00dc62500361f1200ac6250082037c29f80148077044c41c4015802a284a01ac52b00e100c62d680ab0f6a124401c402f8b9621ca00cc0190d521f040aa402d8a5e155c34f89168057171420b402581ba037c2f7401d8a6601c2006c0210019006626e8722802f17547eb4013858a1222008c00108f1003601785ce800f007426340058cb21b32000c00106062324003800507460c1c000800d026a04b4314820d05ba13ac2a988e8801b00140068310800b001c09588e9000e00140848125007d001e00383310e860002007c4c70c19002e89e860c800f00344748007012e2322003c00b000e004c005800f001a3eb2007c00b000e0c0c008800b001e08540304015938217a2007c013001a005447480110016005c1b283210d4e003a00bc00500e5003e008800b06ca0ca4097800f06410056008800b000a005410d821904f60d9419180fd0c2a0c2c0188740802b002c008863706ca00141948321025e04a430a830900ce0a8400a801704a2145c161826c802f002c008836506421854194812f0612019c15b85b90532014c35340158c86066402586ad049d00460058007002a002c00883070d363eb410c892b06ae01a200ac30300160044183869b1f5a280c0028063001600447d6892b043208341d18015000a196c03d8539008e13b445785611f6219e200ac01100163eb410683070d3624ac1ab802c8023002c00880068027002c3a140118606232400a8011000a004c26d82b5025a04d43d280370ef213bc287801703a61ea40314017801600540088005002607a401284db056a00dc09681350f4a1de4277850f07a211dc00b82150d361854033825105e60e942a18268802f07a40c0805f150d005618188e900160052009c02b0023005c009801100161d0c4748783026a04b410d865912e201ba009c00b00221d0c474800b002601ba008c00b0e8623a400880f2802b086c192854f0651004610d85210c6e002c00280150022004c2d6897110462634400803b001204b432c84ed100d00561b18824802314840058005002204b409a87830cb20f4400a86210c2a1b740a0876d0036048a00ac0050a421e0c09a812d0cb2086c19086410af213b42ae85650a7a1e0c0c084ab0dae0112008c21b0a42002c19280110f06020a007c3090191002e007800b02660052005c00f06ca0cc400c8215064e0c2c005800f06ca006410a832706160c2430a831100020cc400282b70062019c0cd82891012010a00cc331001a003c1b280350662006201ac035001e0d94000800500920c4401883268093003c01a80010a720d9415b87250436091c2dc85e10c1500c629c81670c4218540184035806a0cc40064035866200d4007836500330c9c185800b91920cc400c800a806b003c1b280010e4a00d41838311014a083412380490d32182c0e385e10d8a1952024c0350622086c00783650f12000201ac00f06ca1c940008331000a0134106821b0432092c07e810f006a013c2008049114e1434050404980b2116c2ad845500920a8c070826e809b003c1b2872500020cc400283270c2a0c2c3a0819b01fa065c02b804b0046006c0bf833708b6067c0b5400f8662003c0fe806d00ea0194026805b00d6232402d800503d2009418a8363042a0004212807d0112071c1c6807f073e16941aa82530d9611dc03b407f806e01fc4f1834e80ff136c31b82fb00ee1944304407d89b60854000814f04e209cc1aa80e305d20e7a03bc2fb072a1504179405b862a0d8c10a80010c6e16d4108817d089e151c2d2861d0c2215a402d852506aa0ddc15881db071e1afc2a081a50f9a09a2026c3310002003c036863711d208542da844f009a270c2a3402b800a00aa03ac00f03fa))) (q (ReplayFast.packedGroup 5 0x181420184c1058a001c2f784fb10ed001e00285ad0c0a1f1c294853f0c9e02f400a4005800a000c2b24005801216b430284c10c1a0014281805f00ca091c3b5898f0a7e001a004c5ad0c1a0c043028529000a002429f8014801316b4055860d05ea0b1c30284c10e5e0004870868b0ed606fc0e2890b1292016411d853106d20af40f64005800600144d589b50ac21bec2d685a8800b000c2b285610b5a0014528805f0d2a130401b85ee800b1a2c002890b0b5a002401080130f6a02ba004c005000615842d6890b093612e43b540058006158429486fb0b5a0044005849b0a3206c41e282d709721eac00286cf0eba0b5400482ef10520da412e831f0dde0112005c5ad0015004600185610b5a275400581b080130a4c02d40038b5a0024306801104760bfc123801d0c0a1a542ad8003003e281c0ec81df0bc21b0425f85db00c1007e00485ad0c1a0044123824901ee1cc410e828b0d020bfc000801d020a181434a800306d21abc378815b0682011c2b983dd132a143200ec5ad001218342ad80110df61d1c123803d012602340478f231e3e3c6c745804b0a2a202a004c003002216b42ae81ef0c1a0234049803d0df6091c406804b1e3d000e2d6801d0ae62944306800300120cec0f7855c800740ec00184bb021900262d6801d0ae6055c2ad85070c1a041434a8a5100221cc41d7846b00f21d0c39f80a3004a1dac1cc800903ca12ec1a68179140e06240e68152803b00442d6801b8c22287c31840118b5a242c008868912e2156c30b860d075e041400d86af03ca00fc3b5401b802225c430b85ad0d121cc4000855b0c1a0ebc05182d514a216ec485861d140e06440c4801b009e08bc23f8031003a21cc43c806312ce258c2698070803b21cc4ae8961003a256a00ac5bb0caa1bec41c880d00e22082008c40300220ec4021401194a2242c2d68575104615ac008851b0aba055c0c140118b5a100c2dd872f020a242c0e48011004a07945038056802316b42ba82f505a6184430f82c5020a08c42ef80e703721f543788ed903da00ea002c5af000a18e42e94005803e01240e1800500d218e42d787eb002a008c16b847300a2190c019801100aa017428c405183f20b1a024c0690f39007e03486390b5e1fac053879c802b00543a389e9006100562d78069000a083c163801503861e7200ac491000a087431c873113421d7c018816d045607b42398014800b01a42d7801f12e21ed430e861f0c2215ac16389a1000a05b44f4822b03da11cc0e287c2803f007c035402181fe24da00fc01f0c7216bc3f58473014e147432180210067029c049861503da00560e280148043) (q (ReplayFast.packedGroup 4 0x2443a800310d216b452885bb10e61234438886710da00d443581d505f614a400b88650812132c3e284fd06a5002600385f110ee189443480171f96002443280270f461a8c4384009802e0022003c01310ee001c438800910dd001e43c801310ca003c43a800710da13443c5802c800f21bc43488770a06004c432800f10ea21e43b0800700321334433401390ee004602688688017168c005400f90d20044433800f009a21da008c8770b5e21bc2ac801b05c1003e007886d000621ba007c8790f16219443784cb10ee0024029802f10e1002e43880098c4e00247e588688013159c313800910ea25c44a487c9047a1cfa004c8650012219c43684cb0f16159c313800b10f218dc0bd87c50e86178c284800f07ae1cf42bb85b5049603ac4cf84d912f204dc01482e2801f21b400488670f162194265800b10f21f14284817b0bc621cc313876106a221ac27b8c8b0ace138c1fb83e30f92296c387875f0402010408e400b80a616fc4394009892216cc2f94007802e140c00388650cca00aa003c17710e1001605580050f3200e2002c57b0ae615a43dc4003800e001400185ad0ac2159429b860d0ed600244858949134208ec29886130fbd002600285ad0006158429b87ab001d001e00280031355001600280030ac100162d68001000a) (ReplayFast.packedGroup 2 0x221dc00880050006219443785b3000e21a41f8873d0f4621c42048c9a800b219443780070006002c033400390de21dc3b08007001221d4246800310da16b44338a510e8621cc43485bb0bbe265401a886b13aa13dc33b800f1fb61a0400684c7000a1524379400f800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38915 : (runProg 6 (evenMask 217) (s38915,get4 s38915 0) p38915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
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
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s38915 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4494,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z5482 u50 50) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z6320,Z1763,Z1763⟩,⟨(R (R Z2904 u54 54) u64 64),Z7084,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4802 u12 12) u76 76) u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1076,(R Z5638 u50 50),Z1076,Z1076⟩,⟨(R Z1923 u117 117),(R Z6596 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3373,Z7336,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4942 u26 26) u42 42),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1227 84),(R Z5832 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2279,Z6772,Z2279,Z2279⟩,⟨Z3670,(R (R Z7739 u28 28) u116 116),Z3670,Z3670⟩⟩,⟨⟨Z663,(R Z5370 u26 26),Z663,Z663⟩,⟨Z1578,(R u58 Z6057 58),Z1578,Z1578⟩,⟨Z2620,Z6921,Z2620,Z2620⟩,(R (R (R Z4042 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4644 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,(R (R Z5508 u60 60) u91 91),Z908,Z908⟩,⟨Z1818,(R Z6396 u116 116),Z1818,Z1818⟩,⟨(R u121 Z2963 121),Z7157,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z271,(R (R Z4838 u12 12) u76 76),Z271,Z271⟩,⟨Z1125,(R (R Z5666 u42 42) u50 50),Z1125,Z1125⟩,⟨Z1977,(R (R u58 Z6653 58) u104 104),Z1977,Z1977⟩,⟨Z3441,(R Z7472 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z436,(R Z5056 u60 60),Z436,Z436⟩,⟨(R Z1336 u122 122),(R Z5866 u60 60),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2344 u110 110),Z6822,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3762,(R Z7765 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5399 u26 26) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6124,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z6960,Z2665,Z2665⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4732 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),(R Z5538 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1834,Z6460,Z1834,Z1834⟩,⟨(R u126 Z3208 126),(R Z7228 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z4862 u12 12) u42 42) u50 50) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),Z5731,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z6715,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3503,Z7602,Z3503,Z3503⟩⟩,⟨⟨(R u43 Z509 43),(R (R Z5271 u42 42) u50 50),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1476,(R u58 Z5926 58),Z1476,Z1476⟩,⟨Z2441,(R Z6851 u104 104),Z2441,Z2441⟩,⟨Z3866,(R Z7790 u104 104),Z3866,Z3866⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5417 u26 26) u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z6196 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2828,(R Z6995 u28 28),Z2828,Z2828⟩,(R Z4312 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4782 u12 12) u60 60) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,(R Z5581 u117 117),Z1028,Z1028⟩,⟨Z1879,Z6532,Z1879,Z1879⟩,⟨Z3319,Z7265,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4888 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1206,(R (R Z5783 u42 42) u117 117),Z1206,Z1206⟩,⟨(R u121 Z2126 121),(R Z6746 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3594,Z7657,Z3594,Z3594⟩⟩,⟨⟨Z628,(R (R Z5326 u26 26) u91 91),Z628,Z628⟩,⟨(R u126 Z1542 126),Z5996,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6879 u116 116),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨(R (R (R Z3988 u12 12) u26 26) u76 76),(R Z7824 u104 104),(R (R (R Z3988 u12 12) u26 26) u76 76),(R (R (R Z3988 u12 12) u26 26) u76 76)⟩⟩,⟨⟨Z800,(R (R Z5437 u50 50) u91 91),Z800,Z800⟩,⟨Z1744,Z6260,Z1744,Z1744⟩,⟨Z2860,Z7046,Z2860,Z2860⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4510,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z859,(R (R Z5494 u50 50) u91 91),Z859,Z859⟩,⟨(R u43 Z1773 43),Z6340,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7096,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4813 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5642 u50 50),Z1088,Z1088⟩,⟨Z1931,Z6608,Z1931,Z1931⟩,⟨Z3382,(R Z7359 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z387,(R Z4965 u91 91),Z387,Z387⟩,⟨(R u121 Z1270 121),(R (R Z5841 u50 50) u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6795,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3691,(R (R Z7743 u28 28) u104 104),Z3691,Z3691⟩⟩,⟨⟨Z681,(R (R (R Z5376 u26 26) u42 42) u50 50),Z681,Z681⟩,⟨Z1588,Z6072,Z1588,Z1588⟩,⟨Z2651,(R Z6927 u104 104),Z2651,Z2651⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),(R Z5515 u50 50),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,(R Z6412 u28 28),Z1822,Z1822⟩,⟨(R u121 Z3055 121),(R Z7178 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z291,(R (R Z4844 u12 12) u76 76),Z291,Z291⟩,⟨Z1129,(R Z5685 u60 60),Z1129,Z1129⟩,⟨(R u7 Z1987 7),(R Z6668 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3449,Z7513,Z3449,Z3449⟩⟩,⟨⟨Z472,(R Z5219 u91 91),Z472,Z472⟩,⟨(R Z1340 u122 122),(R (R Z5871 u60 60) u117 117),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2401,Z6832,Z2401,Z2401⟩,⟨Z3795,(R Z7771 u104 104),Z3795,Z3795⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5403 u26 26) u50 50),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,Z6140,Z1637,Z1637⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),Z6970,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,(R Z4266 u26 26)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4739 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),(R (R Z5549 u42 42) u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1838,(R Z6476 u104 104),Z1838,Z1838⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7239,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z4866 u12 12) u42 42) u60 60) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5746,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2036,Z6719,Z2036,Z2036⟩,⟨Z3519,(R Z7621 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5303 u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1487,(R u58 Z5950 58),Z1487,Z1487⟩,⟨Z2451,Z6856,Z2451,Z2451⟩,⟨Z3881,Z7797,Z3881,Z3881⟩⟩,⟨⟨Z758,(R (R Z5421 u42 42) u91 91),Z758,Z758⟩,⟨(R u65 Z1695 65),Z6212,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2833,Z7006,Z2833,Z2833⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z4789 u12 12) u26 26) u42 42) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z5597,Z1044,Z1044⟩,⟨Z1893,(R (R u58 (R Z6549 u28 28) 58) u104 104),Z1893,Z1893⟩,⟨Z3324,(R Z7276 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4892 u12 12) u50 50) u60 60) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,(R Z5787 u42 42),Z1212,Z1212⟩,⟨Z2166,Z6753,Z2166,Z2166⟩,⟨Z3614,(R Z7671 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z635,(R (R Z5346 u26 26) u50 50),Z635,Z635⟩,⟨Z1547,(R Z6012 u104 104),Z1547,Z1547⟩,⟨(R u121 Z2541 121),(R Z6896 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R Z4002 u12 12) u76 76),Z7831,(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨(R Z807 u76 76),(R Z5442 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1751,(R Z6276 u104 104),Z1751,Z1751⟩,⟨(R Z2874 u117 117),Z7052,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4562 u42 42),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R (R Z5498 u50 50) u91 91),Z897,Z897⟩,⟨Z1794,Z6356,Z1794,Z1794⟩,⟨(R u121 Z2955 121),Z7121,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4823 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,(R Z5647 u117 117),Z1110,Z1110⟩,⟨Z1957,Z6620,Z1957,Z1957⟩,⟨Z3388,Z7370,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z415 65),Z4983,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u91 91),(R Z5854 u50 50),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2294 u76 76),(R Z6808 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3738,(R Z7751 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z690,(R (R (R Z5380 u26 26) u42 42) u60 60),Z690,Z690⟩,⟨(R Z1600 u91 91),Z6092,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2657,Z6939,Z2657,Z2657⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4700,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,Z5520,Z943,Z943⟩,⟨Z1826,Z6428,Z1826,Z1826⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7204,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z295,(R (R Z4848 u12 12) u76 76),Z295,Z295⟩,⟨(R u7 Z1139 7),Z5699,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),(R Z6680 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3471,(R Z7547 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z484,Z5224,Z484,Z484⟩,⟨(R u84 Z1435 84),(R u58 Z5890 58),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u43 Z2412 43),(R Z6840 u28 28),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3823,(R Z7777 u104 104),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5407 u26 26) u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,Z6160,Z1649,Z1649⟩,⟨(R u126 Z2813 126),Z6983,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4286 u26 26)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5562 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1859,Z6492,Z1859,Z1859⟩,⟨Z3256,Z7247,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4880 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R Z5772 u42 42) u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2047,Z6724,Z2047,Z2047⟩,⟨Z3545,Z7636,Z3545,Z3545⟩⟩,⟨⟨Z606,(R Z5307 u117 117),Z606,Z606⟩,⟨Z1498,Z5968,Z1498,Z1498⟩,⟨Z2459,Z6863,Z2459,Z2459⟩,⟨Z3886,(R Z7801 u116 116),Z3886,Z3886⟩⟩,⟨⟨Z782,(R (R Z5427 u91 91) u117 117),Z782,Z782⟩,⟨(R u65 Z1703 65),Z6232,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2842,Z7021,Z2842,Z2842⟩,(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4794 u12 12) u26 26) u76 76),Z141,Z141⟩,⟨Z1051,(R Z5616 u42 42),Z1051,Z1051⟩,⟨Z1898,(R Z6568 u28 28),Z1898,Z1898⟩,⟨Z3335,Z7294,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4896 u12 12) u60 60) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),Z5820,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6758,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3620,Z7699,Z3620,Z3620⟩⟩,⟨⟨Z647,(R Z5355 u26 26),Z647,Z647⟩,⟨Z1557,Z6032,Z1557,Z1557⟩,⟨(R Z2556 u117 117),Z6906,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R (R Z4020 u12 12) u76 76),Z7837,(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5456 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z6292,Z1755,Z1755⟩,⟨Z2878,Z7057,Z2878,Z2878⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4630,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),(R Z5502 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1814,Z6376,Z1814,Z1814⟩,⟨(R u121 Z2959 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z267,(R (R (R Z4832 u12 12) u50 50) u76 76),Z267,Z267⟩,⟨Z1118,(R Z5652 u60 60),Z1118,Z1118⟩,⟨(R (R Z1972 u104 104) u110 110),Z6644,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3422,Z7458,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z424 65),Z5048,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,(R (R Z5860 u50 50) u60 60),Z1322,Z1322⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z6817,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3758,(R Z7756 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R Z702 u110 110),(R Z5394 u26 26),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1604 u91 91),Z6108,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2661 u116 116),Z6950,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4716 u60 60) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),Z5527,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1830,Z6448,Z1830,Z1830⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7216,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4856 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z5704 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z6704 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3491,Z7577,Z3491,Z3491⟩⟩,⟨⟨(R Z488 u76 76),(R Z5245 u60 60),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R u58 Z5906 58),Z1461,Z1461⟩,⟨Z2430,(R Z6847 u28 28),Z2430,Z2430⟩,⟨Z3829,Z7781,Z3829,Z3829⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5413 u26 26) u60 60) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1657 u128 128),Z6180,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2821 u117 117),(R Z6990 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4300 u26 26) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4770 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5576 u50 50),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6512,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z3260 u128 128),(R Z7254 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4884 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,(R (R Z5779 u42 42) u117 117),Z1197,Z1197⟩,⟨Z2055,Z6732,Z2055,Z2055⟩,⟨Z3550,(R (R Z7650 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨Z620,(R Z5312 u60 60),Z620,Z620⟩,⟨(R u126 Z1535 126),Z5980,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6868,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7813 u116 116),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨Z788,(R Z5431 u91 91),Z788,Z788⟩,⟨Z1739,(R u58 Z6245 58),Z1739,Z1739⟩,⟨Z2856,Z7037,Z2856,Z2856⟩,Z4371⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4798 u12 12) u26 26) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1072 u117 117),(R Z5628 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1919,(R (R u58 Z6581 58) u104 104),Z1919,Z1919⟩,⟨Z3353,Z7313,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1223,(R Z5827 u50 50),Z1223,Z1223⟩,⟨(R u43 Z2207 43),Z6766,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3649,(R Z7735 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z652,(R (R Z5363 u26 26) u42 42),Z652,Z652⟩,⟨Z1568,Z6044,Z1568,Z1568⟩,⟨(R Z2611 u122 122),(R Z6915 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨(R (R Z4030 u12 12) u76 76),(R (R Z7844 u104 104) u116 116),(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5463 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1759,Z6308,Z1759,Z1759⟩,⟨Z2897,Z7067,Z2897,Z2897⟩,(R Z4464 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4498 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z5483 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1764,Z6324,Z1764,Z1764⟩,⟨Z2908,Z7088,Z2908,Z2908⟩⟩,⟨⟨Z194,(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),Z194,Z194⟩,⟨Z1077,(R (R Z5639 u50 50) u117 117),Z1077,Z1077⟩,⟨Z1924,(R u58 Z6597 58),Z1924,Z1924⟩,⟨Z3375,Z7344,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4950 u26 26) u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,(R Z5834 u117 117),Z1228,Z1228⟩,⟨Z2280,Z6786,Z2280,Z2280⟩,⟨Z3675,(R Z7740 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5371 u26 26) u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1581,Z6060,Z1581,Z1581⟩,⟨Z2623,(R Z6922 u28 28),Z2623,Z2623⟩,(R (R (R Z4044 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4646,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z5509,Z909,Z909⟩,⟨Z1819,Z6400,Z1819,Z1819⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7165 u104 104) u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z272,(R (R (R Z4839 u12 12) u42 42) u76 76),Z272,Z272⟩,⟨Z1126,(R (R Z5668 u42 42) u117 117),Z1126,Z1126⟩,⟨(R u7 Z1981 7),(R Z6656 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3443,Z7483,Z3443,Z3443⟩⟩,⟨⟨Z440,(R (R Z5198 u26 26) u42 42),Z440,Z440⟩,⟨(R Z1337 u122 122),Z5867,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2345 u110 110),Z6823,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3763,(R (R Z7766 u28 28) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z710 7),(R Z5400 u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6128,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2672,Z6964,Z2672,Z2672⟩,Z4249⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4734 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),(R Z5540 u60 60),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1835,Z6464,Z1835,Z1835⟩,⟨(R (R u126 (R (R Z3210 u110 110) u122 122) 126) u128 128),Z7229,(R (R u126 (R (R Z3210 u110 110) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4863 u12 12) u42 42) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z5736 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2024 u104 104),Z6716,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3505,Z7612,Z3505,Z3505⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5275 u42 42) u60 60),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1479,(R u58 Z5930 58),Z1479,Z1479⟩,⟨Z2443,Z6852,Z2443,Z2443⟩,⟨Z3868,Z7791,Z3868,Z3868⟩⟩,⟨⟨(R u71 Z749 71),(R Z5418 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z6200,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2829,(R (R Z6996 u28 28) u104 104),Z2829,Z2829⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4783 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5583 u117 117),Z1032,Z1032⟩,⟨Z1883,(R Z6536 u28 28),Z1883,Z1883⟩,⟨Z3320,(R Z7267 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4889 u12 12) u50 50) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1207 u20 20),(R (R (R Z5784 u42 42) u60 60) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2128 121),Z6748,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3609,(R Z7658 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z629,(R Z5341 u26 26),Z629,Z629⟩,⟨(R u126 Z1544 126),(R u58 Z6001 58),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6889,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨(R (R (R Z3992 u12 12) u76 76) u91 91),(R (R Z7825 u104 104) u116 116),(R (R (R Z3992 u12 12) u76 76) u91 91),(R (R (R Z3992 u12 12) u76 76) u91 91)⟩⟩,⟨⟨Z804,(R Z5438 u91 91),Z804,Z804⟩,⟨Z1746,Z6264,Z1746,Z1746⟩,⟨Z2868,Z7047,Z2868,Z2868⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4524,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R (R Z5495 u50 50) u91 91) u117 117),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u43 Z1779 43),(R Z6344 u116 116),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7100,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4818 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5643 u117 117),Z1103,Z1103⟩,⟨Z1937,(R (R u58 Z6609 58) u104 104),Z1937,Z1937⟩,⟨Z3384,(R (R Z7360 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z389 1),Z4968,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5842 u50 50),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6799,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3696,(R (R Z7746 u28 28) u116 116),Z3696,Z3696⟩⟩,⟨⟨Z683,(R (R Z5377 u26 26) u42 42),Z683,Z683⟩,⟨Z1589,Z6076,Z1589,Z1589⟩,⟨Z2652,Z6931,Z2652,Z2652⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4686 u50 50) u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R Z5517 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1823,Z6416,Z1823,Z1823⟩,⟨(R (R Z3069 u91 91) u107 107),Z7179,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z292,(R (R (R Z4845 u12 12) u76 76) u117 117),Z292,Z292⟩,⟨(R u7 Z1132 7),Z5686,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z6672,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3455,(R Z7537 u116 116),Z3455,Z3455⟩⟩,⟨⟨Z473,(R Z5221 u91 91),Z473,Z473⟩,⟨Z1358,(R Z5872 u60 60),Z1358,Z1358⟩,⟨(R u43 Z2402 43),Z6833,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3803,Z7772,Z3803,Z3803⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5404 u26 26) u50 50) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1638,Z6144,Z1638,Z1638⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),Z6971,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,(R Z4270 u26 26)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4741 u12 12) u42 42) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1010 84),(R Z5550 u42 42),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1846,Z6480,Z1846,Z1846⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z7241,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4876 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R Z5748 u60 60) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,Z6720,Z2041,Z2041⟩,⟨Z3521,Z7622,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5304,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1495,Z5956,Z1495,Z1495⟩,⟨(R Z2452 u107 107),(R Z6858 u104 104),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3882,(R Z7798 u104 104),Z3882,Z3882⟩⟩,⟨⟨Z774,(R Z5423 u91 91),Z774,Z774⟩,⟨(R u65 Z1698 65),(R Z6216 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2836,(R Z7007 u116 116),Z2836,Z2836⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4791 u12 12) u26 26) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z5601,Z1046,Z1046⟩,⟨Z1894,(R (R Z6552 u28 28) u104 104),Z1894,Z1894⟩,⟨Z3325,Z7277,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4893 u12 12) u50 50) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1213 84),(R (R Z5788 u42 42) u60 60),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2171,Z6755,Z2171,Z2171⟩,⟨Z3615,Z7672,Z3615,Z3615⟩⟩,⟨⟨Z641,(R (R Z5350 u26 26) u60 60),Z641,Z641⟩,⟨Z1553,Z6020,Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6900,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z4008 u12 12) u76 76),(R Z7832 u116 116),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨(R Z809 u76 76),(R Z5443 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1752,Z6280,Z1752,Z1752⟩,⟨(R Z2875 u117 117),Z7054,(R Z2875 u117 117),(R Z2875 u117 117)⟩,Z4409⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4582 u42 42) u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,(R (R Z5499 u91 91) u117 117),Z899,Z899⟩,⟨Z1797,Z6360,Z1797,Z1797⟩,⟨(R u121 Z2956 121),(R Z7123 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4824 u12 12) u60 60) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,(R (R Z5648 u60 60) u117 117),Z1113,Z1113⟩,⟨Z1960,Z6628,Z1960,Z1960⟩,⟨Z3390,Z7377,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z418 65),(R Z4989 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,(R (R Z5855 u50 50) u60 60),Z1316,Z1316⟩,⟨Z2295,Z6809,Z2295,Z2295⟩,⟨Z3739,(R (R Z7752 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨Z692,(R (R Z5381 u26 26) u42 42),Z692,Z692⟩,⟨(R Z1601 u91 91),(R Z6096 u116 116),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2658,Z6946,Z2658,Z2658⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4704 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z944 84),Z5521,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1827,(R Z6432 u104 104),Z1827,Z1827⟩,⟨(R (R Z3120 u122 122) u128 128),Z7208,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z296,(R (R (R Z4849 u12 12) u42 42) u76 76),Z296,Z296⟩,⟨(R u7 Z1141 7),Z5701,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R (R Z6684 u104 104) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3472,(R Z7550 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z485,Z5227,Z485,Z485⟩,⟨(R u84 Z1438 84),(R u58 Z5894 58),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u43 Z2413 43),(R Z6841 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3824,Z7778,Z3824,Z3824⟩⟩,⟨⟨(R u71 Z733 71),(R Z5409 u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1654 u128 128),Z6168,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 Z2815 126),Z6985,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4288 u26 26)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4748 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5563,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1866 u104 104),(R Z6496 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z3257,(R Z7248 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4881 u12 12) u60 60) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1177,(R (R (R Z5775 u42 42) u50 50) u117 117),Z1177,Z1177⟩,⟨Z2052,Z6725,Z2052,Z2052⟩,⟨Z3546,(R Z7643 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z609,(R (R Z5308 u60 60) u117 117),Z609,Z609⟩,⟨Z1499,Z5972,Z1499,Z1499⟩,⟨Z2463,(R Z6864 u104 104),Z2463,Z2463⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7808 u104 104),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R Z783 u12 12),(R Z5428 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),Z6236,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2848,(R (R Z7029 u104 104) u116 116),Z2848,Z2848⟩,(R (R Z4364 u60 60) u91 91)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R (R Z4795 u12 12) u26 26) u76 76) u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1054,Z5625,Z1054,Z1054⟩,⟨Z1899,Z6572,Z1899,Z1899⟩,⟨Z3341,Z7295,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4897 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),(R Z5821 u60 60),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6759 u104 104),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3642,(R Z7713 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z649,(R (R Z5359 u26 26) u117 117),Z649,Z649⟩,⟨Z1558,Z6036,Z1558,Z1558⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6907 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨(R (R Z4022 u12 12) u76 76),Z7841,(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5459 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,Z6296,Z1756,Z1756⟩,⟨Z2884,Z7059,Z2884,Z2884⟩,(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4631,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z905 84),(R (R Z5503 u91 91) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1815 u107 107),Z6380,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2960 121),(R Z7136 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z268,(R (R (R Z4834 u12 12) u76 76) u117 117),Z268,Z268⟩,⟨Z1119,Z5655,Z1119,Z1119⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R u58 Z6645 58) u116 116),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3425,Z7461,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z427 65),Z5050,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,(R (R Z5862 u50 50) u60 60),Z1326,Z1326⟩,⟨Z2332,Z6818,Z2332,Z2332⟩,⟨Z3759,(R (R Z7757 u28 28) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5395 u26 26) u60 60),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1605 u91 91),Z6112,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2662 u116 116),Z6953,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4226⟩⟩,⟨⟨⟨Z35,(R Z4720 u117 117),Z35,Z35⟩,⟨(R u84 Z997 84),Z5531,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1831,Z6452,Z1831,Z1831⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7220,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4857 u12 12) u60 60) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z5706,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6708,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3498,(R Z7588 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z490 u76 76),(R Z5256 u60 60),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R u58 Z5910 58),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2431,Z6848,Z2431,Z2431⟩,⟨Z3830,(R Z7787 u104 104),Z3830,Z3830⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5414 u26 26) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1658 u128 128),Z6184,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2825,Z6991,Z2825,Z2825⟩,(R (R Z4306 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4776 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5577 u117 117),Z1023,Z1023⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6516 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z3261 u128 128),(R (R Z7255 u28 28) u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1198,(R Z5780 u42 42),Z1198,Z1198⟩,⟨(R u121 Z2115 121),Z6735,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3551,Z7653,Z3551,Z3551⟩⟩,⟨⟨Z621,(R (R Z5316 u26 26) u91 91),Z621,Z621⟩,⟨(R u126 Z1536 126),Z5984,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2487,(R Z6874 u104 104),Z2487,Z2487⟩,⟨(R (R Z3982 u12 12) u76 76),(R Z7821 u116 116),(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨Z794,(R Z5432 u91 91),Z794,Z794⟩,⟨Z1740,Z6248,Z1740,Z1740⟩,⟨Z2857,Z7040,Z2857,Z2857⟩,Z4372⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1073 u117 117),Z5629,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1920 u117 117),(R Z6584 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3355,Z7323,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4901 u12 12) u60 60) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,(R Z5828 u117 117),Z1224,Z1224⟩,⟨(R (R u43 (R Z2210 u41 41) 43) u59 59),Z6767,(R (R u43 (R Z2210 u41 41) 43) u59 59),(R (R u43 (R Z2210 u41 41) 43) u59 59)⟩,⟨Z3651,(R (R Z7736 u28 28) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z653,(R Z5366 u26 26),Z653,Z653⟩,⟨Z1569,Z6048,Z1569,Z1569⟩,⟨(R (R Z2612 u116 116) u122 122),Z6916,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨(R (R Z4031 u12 12) u76 76),(R (R Z7846 u104 104) u116 116),(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5471 u42 42) u60 60) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1760,(R Z6312 u28 28),Z1760,Z1760⟩,⟨(R (R Z2899 u54 54) u64 64),Z7070,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4506 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z5487 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z6328,Z1765,Z1765⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7090 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z4811 u12 12) u60 60) u76 76) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5640 u50 50),Z1079,Z1079⟩,⟨Z1925,Z6600,Z1925,Z1925⟩,⟨Z3376,(R Z7353 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z368 71),(R Z4955 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1232,Z5836,Z1232,Z1232⟩,⟨Z2282,Z6793,Z2282,Z2282⟩,⟨Z3689,(R Z7741 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z679,(R (R Z5374 u26 26) u42 42),Z679,Z679⟩,⟨Z1582,(R Z6064 u28 28),Z1582,Z1582⟩,⟨Z2632,Z6923,Z2632,Z2632⟩,(R (R Z4046 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4648,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z910,(R Z5511 u42 42),Z910,Z910⟩,⟨Z1820,Z6404,Z1820,Z1820⟩,⟨(R u121 Z3045 121),(R Z7166 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z288,(R (R Z4842 u12 12) u76 76),Z288,Z288⟩,⟨Z1127,(R Z5669 u42 42),Z1127,Z1127⟩,⟨(R u7 Z1984 7),(R u58 Z6661 58),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3445,(R Z7496 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5202 u26 26) u50 50),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1338 u122 122),(R Z5868 u60 60),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2346 u110 110),(R Z6829 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3784,(R Z7767 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5401 u26 26) u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1633,(R Z6132 u28 28),Z1633,Z1633⟩,⟨(R (R (R Z2688 u20 20) u50 50) u60 60),(R Z6966 u104 104),(R (R (R Z2688 u20 20) u50 50) u60 60),(R (R (R Z2688 u20 20) u50 50) u60 60)⟩,Z4252⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4736 u12 12) u76 76) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),Z5541,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1836,Z6468,Z1836,Z1836⟩,⟨Z3231,Z7231,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4864 u12 12) u42 42) u76 76) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R Z5741 u50 50) u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2031,Z6717,Z2031,Z2031⟩,⟨Z3506,(R Z7613 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5288 u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1481,(R (R u58 Z5934 58) u104 104),Z1481,Z1481⟩,⟨(R Z2448 u107 107),Z6853,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3875,Z7795,Z3875,Z3875⟩⟩,⟨⟨(R u71 Z751 71),(R Z5419 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z6204,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2830,(R (R Z6999 u28 28) u116 116),Z2830,Z2830⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4787 u12 12) u26 26) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,Z5585,Z1038,Z1038⟩,⟨Z1885,(R Z6544 u28 28),Z1885,Z1885⟩,⟨Z3321,(R Z7270 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z334,(R (R (R (R Z4890 u12 12) u50 50) u76 76) u117 117),Z334,Z334⟩,⟨(R u84 Z1209 84),(R (R Z5785 u42 42) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2131 u107 107),Z6751,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3610,Z7659,Z3610,Z3610⟩⟩,⟨⟨Z631,(R (R Z5342 u26 26) u42 42),Z631,Z631⟩,⟨(R u126 Z1545 126),Z6004,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6890,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨(R (R Z3996 u12 12) u76 76),(R Z7828 u116 116),(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5439 u91 91) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1749,Z6268,Z1749,Z1749⟩,⟨(R Z2872 u117 117),(R Z7048 u104 104),(R Z2872 u117 117),(R Z2872 u117 117)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4548 u60 60),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z892 84),(R (R Z5496 u50 50) u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,Z6348,Z1788,Z1788⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7106,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4820 u12 12) u50 50) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5644,Z1105,Z1105⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6612 u104 104),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3385,Z7363,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z392 1),Z4971,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5851,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6806,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3719,(R Z7747 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z686,(R (R (R Z5378 u26 26) u42 42) u117 117),Z686,Z686⟩,⟨Z1594,Z6080,Z1594,Z1594⟩,⟨Z2655,Z6934,Z2655,Z2655⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4688 u50 50) u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),Z5518,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1824,Z6420,Z1824,Z1824⟩,⟨Z3107,Z7181,Z3107,Z3107⟩⟩,⟨⟨Z293,(R (R Z4846 u12 12) u76 76),Z293,Z293⟩,⟨(R u7 Z1135 7),(R (R Z5696 u50 50) u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z6676 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3469,Z7539,Z3469,Z3469⟩⟩,⟨⟨Z476,Z5222,Z476,Z476⟩,⟨(R u84 Z1431 84),(R u58 Z5878 58),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2404,(R Z6834 u104 104),Z2404,Z2404⟩,⟨Z3806,Z7773,Z3806,Z3806⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5405 u26 26) u50 50),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,Z6148,Z1640,Z1640⟩,⟨(R u126 Z2809 126),(R Z6972 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4274 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4745 u12 12) u50 50) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1013 84),Z5559,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1848,Z6484,Z1848,Z1848⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7243 u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4877 u12 12) u50 50) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z5751,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2042,(R Z6721 u28 28),Z2042,Z2042⟩,⟨Z3522,Z7627,Z3522,Z3522⟩⟩,⟨⟨Z599,(R Z5305 u60 60),Z599,Z599⟩,⟨Z1496,Z5960,Z1496,Z1496⟩,⟨(R Z2453 u107 107),Z6859,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3884,Z7799,Z3884,Z3884⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5425 u50 50) u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1700 65),Z6224,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2837,(R Z7017 u104 104),Z2837,Z2837⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4792 u12 12) u26 26) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R Z5602 u50 50),Z1047,Z1047⟩,⟨Z1895,(R Z6560 u28 28),Z1895,Z1895⟩,⟨Z3326,(R (R Z7285 u104 104) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1215 84),(R Z5817 u50 50),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2177,Z6756,Z2177,Z2177⟩,⟨Z3617,(R Z7688 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z644,(R Z5352 u26 26),Z644,Z644⟩,⟨Z1554,(R Z6024 u116 116),Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z6901,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R (R Z4010 u12 12) u42 42) u76 76),(R Z7833 u104 104),(R (R (R Z4010 u12 12) u42 42) u76 76),(R (R (R Z4010 u12 12) u42 42) u76 76)⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5452 u60 60) u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1753,Z6284,Z1753,Z1753⟩,⟨Z2876,Z7055,Z2876,Z2876⟩,(R Z4416 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4584 u42 42) u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),(R Z5500 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1803,(R Z6364 u28 28),Z1803,Z1803⟩,⟨(R u121 Z2957 121),(R Z7126 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,(R (R Z4825 u12 12) u76 76),Z247,Z247⟩,⟨Z1114,(R Z5649 u117 117),Z1114,Z1114⟩,⟨Z1969,Z6632,Z1969,Z1969⟩,⟨Z3413,(R Z7378 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z421 65),Z5035,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,(R Z5856 u50 50),Z1317,Z1317⟩,⟨Z2310,Z6811,Z2310,Z2310⟩,⟨Z3754,(R Z7753 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R Z700 u110 110),(R Z5390 u26 26),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1602 u91 91),Z6100,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2659,Z6947,Z2659,Z2659⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),Z5524,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1828,Z6440,Z1828,Z1828⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7210 u104 104),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z297,(R (R Z4852 u12 12) u76 76),Z297,Z297⟩,⟨(R u7 Z1143 7),(R Z5702 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z6688 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3473,Z7561,Z3473,Z3473⟩⟩,⟨⟨Z486,Z5234,Z486,Z486⟩,⟨(R (R Z1443 u76 76) u91 91),(R u58 Z5898 58),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2425,(R (R Z6843 u28 28) u104 104),Z2425,Z2425⟩,⟨Z3825,Z7779,Z3825,Z3825⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5410 u26 26) u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1655 u128 128),Z6172,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u126 Z2816 126),Z6986,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4294 u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4749 u12 12) u60 60) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5565,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6500,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z3258 u128 128),(R Z7250 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4882 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5776 u42 42) u50 50),Z1182,Z1182⟩,⟨Z2053,(R Z6726 u104 104),Z2053,Z2053⟩,⟨Z3547,(R Z7645 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z615,(R Z5309 u117 117),Z615,Z615⟩,⟨(R u126 Z1530 126),Z5976,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2472,Z6865,Z2472,Z2472⟩,⟨(R Z3966 u60 60),(R Z7809 u104 104),(R Z3966 u60 60),(R Z3966 u60 60)⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5429 u60 60) u91 91),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1706,Z6240,Z1706,Z1706⟩,⟨Z2849,(R Z7030 u104 104),Z2849,Z2849⟩,(R Z4367 u91 91)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4796 u12 12) u26 26) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1060,(R Z5626 u50 50),Z1060,Z1060⟩,⟨Z1902,Z6576,Z1902,Z1902⟩,⟨Z3351,Z7298,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1221 84),Z5822,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6762 u116 116),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3644,(R Z7716 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z650,(R Z5360 u26 26),Z650,Z650⟩,⟨Z1560,Z6040,Z1560,Z1560⟩,⟨(R (R Z2608 u116 116) u122 122),Z6910,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨(R (R Z4024 u12 12) u76 76),(R Z7842 u116 116),(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5460 u91 91) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,Z6300,Z1757,Z1757⟩,⟨Z2885,Z7061,Z2885,Z2885⟩,(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4636 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z906 84),(R (R Z5505 u91 91) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1816 u107 107),(R Z6384 u104 104),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2961 121),(R Z7153 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z269,(R (R (R Z4836 u12 12) u60 60) u76 76),Z269,Z269⟩,⟨Z1123,(R Z5661 u60 60),Z1123,Z1123⟩,⟨(R Z1975 u110 110),(R Z6648 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3427,(R Z7463 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z430 65),(R Z5053 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,(R Z5863 u117 117),Z1328,Z1328⟩,⟨Z2336,(R Z6819 u28 28),Z2336,Z2336⟩,⟨Z3760,(R (R Z7760 u28 28) u104 104),Z3760,Z3760⟩⟩,⟨⟨(R Z704 u110 110),(R Z5396 u26 26),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1606,Z6116,Z1606,Z1606⟩,⟨(R Z2663 u116 116),(R Z6954 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4724 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),Z5534,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1832,(R Z6456 u28 28),Z1832,Z1832⟩,⟨(R u126 Z3197 126),(R Z7225 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z313 7),(R (R (R Z4860 u12 12) u42 42) u76 76),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1149 7),(R (R Z5711 u42 42) u50 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z6712 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3500,(R Z7594 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z492 u76 76),Z5265,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R u58 (R Z5914 u28 28) 58),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2435,Z6849,Z2435,Z2435⟩,⟨Z3854,(R Z7788 u104 104),Z3854,Z3854⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5415 u26 26) u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z6188,Z1659,Z1659⟩,⟨Z2826,(R Z6992 u28 28),Z2826,Z2826⟩,(R (R Z4308 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4777 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,Z5578,Z1025,Z1025⟩,⟨Z1871,Z6524,Z1871,Z1871⟩,⟨Z3317,(R Z7256 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4886 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),(R (R Z5781 u42 42) u60 60),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2117 121),Z6741,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3589,Z7654,Z3589,Z3589⟩⟩,⟨⟨Z623,(R (R Z5319 u26 26) u91 91),Z623,Z623⟩,⟨(R u126 Z1539 126),Z5988,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z6876 u104 104) u116 116),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨(R (R Z3984 u12 12) u76 76),Z7822,(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨Z798,(R (R Z5433 u42 42) u91 91),Z798,Z798⟩,⟨Z1741,Z6252,Z1741,Z1741⟩,⟨Z2858,Z7041,Z2858,Z2858⟩,Z4380⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1074 u117 117),Z5631,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1921 u117 117),(R u58 Z6589 58),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3357,Z7325,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4902 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1225 84),Z5829,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2242,Z6768,Z2242,Z2242⟩,⟨Z3663,(R Z7737 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z654,(R (R Z5367 u26 26) u50 50),Z654,Z654⟩,⟨Z1574,Z6052,Z1574,Z1574⟩,⟨Z2613,Z6919,Z2613,Z2613⟩,⟨(R (R Z4032 u12 12) u76 76),(R Z7849 u116 116),(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5472 u42 42) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1761,(R u58 Z6313 58),Z1761,Z1761⟩,⟨(R (R Z2900 u54 54) u64 64),Z7073,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4468⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4508 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5493 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u43 Z1770 43),(R Z6332 u104 104),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7094,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R Z5641 u50 50) u60 60),Z1082,Z1082⟩,⟨Z1928,Z6604,Z1928,Z1928⟩,⟨Z3378,(R Z7356 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z386 u104 104),(R Z4961 u91 91),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1268 121),(R Z5837 u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2285,Z6794,Z2285,Z2285⟩,⟨Z3690,(R Z7742 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z680,(R (R Z5375 u26 26) u42 42),Z680,Z680⟩,⟨Z1583,Z6068,Z1583,Z1583⟩,⟨(R (R Z2634 u49 49) u59 59),Z6925,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,(R (R Z4048 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4666 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,Z5513,Z915,Z915⟩,⟨Z1821,Z6408,Z1821,Z1821⟩,⟨(R u121 Z3046 121),Z7173,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z289,(R (R (R Z4843 u12 12) u50 50) u76 76),Z289,Z289⟩,⟨Z1128,(R Z5671 u42 42),Z1128,Z1128⟩,⟨(R u7 Z1986 7),Z6664,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3446,Z7503,Z3446,Z3446⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5214 u91 91),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R Z1339 u122 122),(R (R Z5869 u60 60) u117 117),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2347,Z6830,Z2347,Z2347⟩,⟨Z3786,Z7769,Z3786,Z3786⟩⟩,⟨⟨(R u7 Z716 7),(R Z5402 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1634,Z6136,Z1634,Z1634⟩,⟨Z2735,(R Z6969 u116 116),Z2735,Z2735⟩,(R Z4264 u26 26)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4737 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),(R (R Z5545 u42 42) u50 50),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1837,Z6472,Z1837,Z1837⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z7238 u28 28),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4865 u12 12) u42 42) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5744,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,Z6718,Z2035,Z2035⟩,⟨Z3517,(R Z7616 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5290 u60 60),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1485,(R u58 Z5942 58),Z1485,Z1485⟩,⟨(R Z2450 u107 107),Z6855,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3880,(R Z7796 u116 116),Z3880,Z3880⟩⟩,⟨⟨Z754,(R Z5420 u91 91),Z754,Z754⟩,⟨(R u65 Z1694 65),Z6208,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2831,Z7002,Z2831,Z2831⟩,(R Z4320 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4788 u12 12) u26 26) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,(R Z5586 u60 60),Z1041,Z1041⟩,⟨Z1888,(R Z6548 u28 28),Z1888,Z1888⟩,⟨Z3322,(R Z7273 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4891 u12 12) u50 50) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R (R Z5786 u42 42) u60 60),Z1210,Z1210⟩,⟨Z2164,Z6752,Z2164,Z2164⟩,⟨Z3613,(R Z7668 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z632,(R Z5344 u26 26),Z632,Z632⟩,⟨(R u126 Z1546 126),Z6008,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),Z6892,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R Z3998 u12 12) u76 76),(R Z7830 u116 116),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5441 u60 60) u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1750,Z6272,Z1750,Z1750⟩,⟨(R Z2873 u117 117),(R Z7051 u116 116),(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4552,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),(R (R (R Z5497 u50 50) u60 60) u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1792,Z6352,Z1792,Z1792⟩,⟨(R u121 Z2954 121),(R Z7118 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5645 u60 60),Z1108,Z1108⟩,⟨Z1956,Z6616,Z1956,Z1956⟩,⟨Z3386,Z7367,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),(R Z4977 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5852 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6807,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3735,(R (R Z7749 u28 28) u104 104),Z3735,Z3735⟩⟩,⟨⟨Z689,(R (R Z5379 u26 26) u42 42),Z689,Z689⟩,⟨Z1595,(R Z6084 u104 104),Z1595,Z1595⟩,⟨Z2656,Z6937,Z2656,Z2656⟩,(R Z4192 u26 26)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4696 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R Z5519 u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1825,Z6424,Z1825,Z1825⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7185,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z294,(R (R (R Z4847 u12 12) u60 60) u76 76),Z294,Z294⟩,⟨(R u7 Z1137 7),(R Z5698 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R (R u58 Z6677 58) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3470,(R Z7541 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z483,Z5223,Z483,Z483⟩,⟨Z1433,(R u58 Z5886 58),Z1433,Z1433⟩,⟨(R u43 Z2407 43),(R Z6839 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3821,(R Z7774 u116 116),Z3821,Z3821⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5406 u26 26) u50 50) u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1646,(R Z6152 u104 104),Z1646,Z1646⟩,⟨(R u126 Z2812 126),Z6973,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4282 u26 26)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4746 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1017 84),Z5561,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1853,(R Z6488 u116 116),Z1853,Z1853⟩,⟨Z3254,(R Z7246 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R Z5768 u42 42) u50 50),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,Z6722,Z2044,Z2044⟩,⟨Z3524,Z7634,Z3524,Z3524⟩⟩,⟨⟨Z605,Z5306,Z605,Z605⟩,⟨Z1497,Z5964,Z1497,Z1497⟩,⟨Z2454,(R Z6861 u116 116),Z2454,Z2454⟩,⟨Z3885,Z7800,Z3885,Z3885⟩⟩,⟨⟨(R Z780 u12 12),(R Z5426 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1701 65),(R Z6228 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2839,(R Z7020 u116 116),Z2839,Z2839⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z4793 u12 12) u26 26) u50 50) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R Z5606 u60 60),Z1049,Z1049⟩,⟨Z1897,(R (R Z6564 u28 28) u116 116),Z1897,Z1897⟩,⟨Z3328,Z7287,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4895 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1217,(R Z5819 u117 117),Z1217,Z1217⟩,⟨(R (R Z2183 u110 110) u122 122),Z6757,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3619,Z7698,Z3619,Z3619⟩⟩,⟨⟨Z646,(R (R Z5353 u26 26) u42 42),Z646,Z646⟩,⟨Z1555,Z6028,Z1555,Z1555⟩,⟨(R u121 Z2548 121),Z6903,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z4018 u12 12) u76 76),(R Z7834 u104 104),(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨Z811,(R Z5453 u91 91),Z811,Z811⟩,⟨Z1754,(R Z6288 u116 116),Z1754,Z1754⟩,⟨(R Z2877 u117 117),Z7056,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4624,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),(R (R Z5501 u60 60) u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1813 u107 107),Z6368,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2958 121),Z7127,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z265,(R (R Z4826 u12 12) u76 76),Z265,Z265⟩,⟨Z1115,Z5651,Z1115,Z1115⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6636 u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3415,(R Z7444 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z422 65),(R Z5047 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1319,(R (R (R Z5858 u50 50) u60 60) u117 117),Z1319,Z1319⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z6812,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3756,(R (R Z7754 u28 28) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5393 u26 26) u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1603,Z6104,Z1603,Z1603⟩,⟨(R Z2660 u116 116),Z6948,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4221⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4708,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),(R Z5526 u50 50),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1829,(R Z6444 u116 116),Z1829,Z1829⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7214,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z298,(R (R (R Z4853 u12 12) u50 50) u76 76),Z298,Z298⟩,⟨(R u7 Z1145 7),(R (R Z5703 u60 60) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z6692,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3488,Z7571,Z3488,Z3488⟩⟩,⟨⟨(R Z487 u76 76),Z5239,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1447,(R u58 Z5902 58),Z1447,Z1447⟩,⟨Z2429,(R (R Z6846 u28 28) u116 116),Z2429,Z2429⟩,⟨Z3826,(R Z7780 u116 116),Z3826,Z3826⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5412 u26 26) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1656 u128 128),Z6176,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u126 Z2818 126),(R Z6987 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4298 u26 26) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5571,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1868 u116 116),Z6508,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z3259 u128 128),(R (R Z7252 u28 28) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4883 u12 12) u50 50) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1184,(R (R (R Z5777 u42 42) u50 50) u60 60),Z1184,Z1184⟩,⟨Z2054,Z6731,Z2054,Z2054⟩,⟨Z3548,(R Z7649 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z618,Z5311,Z618,Z618⟩,⟨(R u126 Z1533 126),(R u58 Z5977 58),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6867 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨(R (R Z3974 u12 12) u76 76),(R (R Z7810 u104 104) u116 116),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨Z787,(R Z5430 u91 91),Z787,Z787⟩,⟨Z1712,Z6244,Z1712,Z1712⟩,⟨Z2850,(R Z7036 u116 116),Z2850,Z2850⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R (R Z4797 u12 12) u26 26) u60 60) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1070,Z5627,Z1070,Z1070⟩,⟨Z1908,Z6580,Z1908,Z1908⟩,⟨Z3352,Z7300,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z4899 u12 12) u60 60) u76 76) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,(R Z5825 u50 50),Z1222,Z1222⟩,⟨(R u43 Z2198 43),Z6764,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3645,(R Z7734 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z651,(R (R Z5361 u26 26) u60 60),Z651,Z651⟩,⟨Z1566,(R u58 Z6041 58),Z1566,Z1566⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6912 u104 104),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨(R (R (R Z4028 u12 12) u50 50) u76 76),(R Z7843 u104 104),(R (R (R Z4028 u12 12) u50 50) u76 76),(R (R (R Z4028 u12 12) u50 50) u76 76)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5462 u60 60) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,Z6304,Z1758,Z1758⟩,⟨Z2888,(R Z7063 u104 104),Z2888,Z2888⟩,Z4457⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4640,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R Z5507 u91 91),Z907,Z907⟩,⟨(R Z1817 u107 107),Z6392,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2962 121),(R Z7156 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z270,(R (R Z4837 u12 12) u76 76),Z270,Z270⟩,⟨Z1124,Z5662,Z1124,Z1124⟩,⟨(R (R Z1976 u104 104) u110 110),Z6652,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3428,(R Z7469 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z431 65),Z5055,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1331,(R (R Z5864 u60 60) u117 117),Z1331,Z1331⟩,⟨(R Z2342 u110 110),Z6820,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3761,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3761,Z3761⟩⟩,⟨⟨Z705,(R (R Z5397 u26 26) u50 50),Z705,Z705⟩,⟨Z1614,Z6120,Z1614,Z1614⟩,⟨(R Z2664 u116 116),Z6959,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4725,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z5537,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1833,(R u58 Z6457 58),Z1833,Z1833⟩,⟨(R u126 Z3199 126),Z7226,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4861 u12 12) u42 42) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R (R Z5715 u42 42) u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z6714,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3501,(R (R Z7595 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z493,(R Z5266 u60 60),Z493,Z493⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R u58 Z5918 58),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2437,Z6850,Z2437,Z2437⟩,⟨Z3861,(R (R Z7789 u104 104) u116 116),Z3861,Z3861⟩⟩,⟨⟨(R u71 Z746 71),(R Z5416 u26 26),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z6192,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2827,(R Z6993 u28 28),Z2827,Z2827⟩,(R Z4310 u26 26)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4778 u12 12) u50 50) u76 76),Z88,Z88⟩,⟨Z1027,Z5580,Z1027,Z1027⟩,⟨Z1876,(R Z6528 u116 116),Z1876,Z1876⟩,⟨Z3318,Z7262,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4887 u12 12) u60 60) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u20 20),(R Z5782 u42 42),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2119 121),(R Z6743 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3591,(R Z7655 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z625,(R (R (R Z5321 u26 26) u50 50) u91 91),Z625,Z625⟩,⟨(R u126 Z1541 126),(R Z5992 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6878,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R (R (R Z3986 u12 12) u26 26) u76 76),(R Z7823 u104 104),(R (R (R Z3986 u12 12) u26 26) u76 76),(R (R (R Z3986 u12 12) u26 26) u76 76)⟩⟩,⟨⟨Z799,(R Z5435 u91 91),Z799,Z799⟩,⟨Z1743,(R Z6256 u28 28),Z1743,Z1743⟩,⟨Z2859,Z7042,Z2859,Z2859⟩,Z4390⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4801 u12 12) u76 76) u91 91),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1075 u117 117),Z5633,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1922 u117 117),Z6592,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3372,(R Z7333 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4903 u12 12) u60 60) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),Z5831,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2247 43),Z6770,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3666,(R Z7738 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z657,(R (R Z5369 u26 26) u117 117),Z657,Z657⟩,⟨Z1577,Z6056,Z1577,Z1577⟩,⟨Z2619,Z6920,Z2619,Z2619⟩,⟨(R (R (R Z4036 u12 12) u76 76) u117 117),Z7850,(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5481 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,Z6316,Z1762,Z1762⟩,⟨(R (R Z2902 u54 54) u64 64),Z7081,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4474 u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38915 ok38915)
