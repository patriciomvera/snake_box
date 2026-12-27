import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s23175 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123156845821996) (lf 90117) (lf 90117)) (node (lf 90068884532267570048622602) (lf 136354877866086) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 855760899175251980) (lf 14295916691) (lf 14295916691)) (lf 3293455)) (node (node (lf 918828892453707908) (lf 8043681236124437119030) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550856883) (lf 134703328296980) (lf 12550856883) (lf 12550856883)) (node (lf 9150593986187708924056) (lf 972859988789952534) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3187075)) (node (node (lf 118759605084296) (lf 9150666030031676768320) (lf 118759605084296) (lf 118759605084296)) (node (lf 32438948806682) (lf 134701180829732) (lf 32438948806682) (lf 32438948806682)) (node (lf 2040037) (lf 855774096536354852) (lf 2040037) (lf 2040037)) (lf 7084369463003828371480)) (node (node (lf 15235063971) (lf 1117009263874195540) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 1103500669115629636) (lf 117111747289221) (lf 117111747289221)) (lf 1728691) (lf 9150395794262824747036))) (node (node (node (lf 106663500726404) (lf 105565196386356) (lf 106663500726404) (lf 106663500726404)) (node (lf 26391299309604) (lf 1103473177297993736) (lf 26391299309604) (lf 26391299309604)) (node (lf 134154915848388) (lf 972854491231813644) (lf 134154915848388) (lf 134154915848388)) (lf 3211553)) (node (node (lf 10403111059) (lf 12214517814) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 1130507970141470742) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510329944) (lf 855766397539041302) (lf 6510329944) (lf 6510329944)) (lf 1026919677798285323)) (node (node (lf 1286173) (lf 1008916274136924232) (lf 1286173) (lf 1286173)) (node (lf 106115691405495) (lf 137999849930790) (lf 106115691405495) (lf 106115691405495)) (node (lf 137454725906602) (lf 91265773944870) (lf 137454725906602) (lf 137454725906602)) (lf 8265042148516679974936)) (node (node (lf 12148056227) (lf 128657088397396) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964805) (lf 630578715964833800) (lf 48933166964805) (lf 48933166964805)) (lf 136356019617974) (lf 1026906483659030556))) (node (node (node (lf 13221798021) (lf 8486457135990288580660) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 137997836861448) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 82468338319380) (lf 66526963769431) (lf 66526963769431)) (lf 3309867)) (node (node (lf 83418980840616371656237060) (lf 8633941019886220738618) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361651925158) (lf 134700509741082) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772475619) (lf 101165405126682) (lf 15772475619) (lf 15772475619)) (lf 704523)) (node (node (lf 6375612447) (lf 9150639012831959007304) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231119024) (lf 138001058758704) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1648378493627318318) (lf 855780693606121520) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 1008889885857857560)) (node (node (lf 10846928735012479320070) (lf 1117021358502264918) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 693629114372014088) (lf 58829979607107) (lf 58829979607107)) (lf 2105589) (lf 8043600165833586163756))) (node (node (node (lf 221195) (lf 9150593965840568942644) (lf 221195) (lf 221195)) (node (lf 12953460909) (lf 137998105427980) (lf 12953460909) (lf 12953460909)) (node (lf 103972048106303450790821912) (lf 101166478606356) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3293511)) (node (node (lf 18143619768329) (lf 109964048269376) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288703129) (lf 134703328296992) (lf 106115288703129) (lf 106115288703129)) (node (lf 1892455) (lf 12348801056) (lf 1892455) (lf 1892455)) (lf 9150287705672744402968)) (node (node (lf 53330676293649) (lf 119860458373196) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042021443) (lf 16443179082) (lf 55531042021443) (lf 55531042021443)) (node (lf 679987) (lf 12348801098) (lf 679987) (lf 679987)) (lf 126454038577176)) (node (node (lf 1515687) (lf 125359358771296) (lf 1515687) (lf 1515687)) (node (lf 1843405) (lf 101164197330952) (lf 1843405) (lf 1843405)) (lf 3293443) (lf 954857684774584364)))) (node (node (node (node (lf 286731) (lf 9150638997438796218412) (lf 286731) (lf 286731)) (node (lf 129205167038635) (lf 1103458883646619656) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 76972122341388) (lf 1744981) (lf 1744981)) (lf 3162391)) (node (node (lf 1140957193) (lf 8855355989767643299894) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 16845226004) (lf 12550824083) (lf 12550824083)) (node (lf 50033349713947) (lf 747680008897871894) (lf 50033349713947) (lf 50033349713947)) (lf 981868287690473483)) (node (node (lf 50031738707987) (lf 8633995070778330677320) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998078618) (lf 134701181026340) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1974473) (lf 792724798848761894) (lf 1974473) (lf 1974473)) (lf 9150422813661565763608)) (node (node (lf 12013887651) (lf 119860995244116) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 134704670638150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2007253) (lf 105563585773596))) (node (node (node (lf 2483101701) (lf 8486403092794760036404) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 1130500272620437512) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641470535) (lf 765688907433328652) (lf 52232641470535) (lf 52232641470535)) (lf 3227941)) (node (node (lf 14161240211) (lf 8486529194683838267446) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161687) (lf 137998776221718) (lf 65425170161687) (lf 65425170161687)) (node (lf 17248821465) (lf 101165404782618) (lf 17248821465) (lf 17248821465)) (lf 981886979388424203)) (node (node (lf 18143888187405) (lf 8412697192288196706376) (lf 18143888187405) (lf 18143888187405)) (node (lf 12886466742) (lf 134701315244070) (lf 12886466742) (lf 12886466742)) (node (lf 15906726061) (lf 972878685991010346) (lf 15906726061) (lf 15906726061)) (lf 8855337958876459368472)) (node (node (lf 125906229436579) (lf 1053962166686400598) (lf 125906229436579) (lf 125906229436579)) (node (lf 48383411142724) (lf 630578719588712456) (lf 48383411142724) (lf 48383411142724)) (lf 8121139288) (lf 9150593952646429409308))) (node (node (node (lf 319495) (lf 116560312827956) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 1103466580496564236) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882073) (lf 84667093172244) (lf 66526426882073) (lf 66526426882073)) (lf 3309873)) (node (node (lf 84023517438318590189256710) (lf 9150539925943575281722) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 137999044821018) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442787) (lf 855768597904474138) (lf 15772442787) (lf 15772442787)) (lf 15301640203)) (node (node (lf 4228112407) (lf 954875276960628812) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 134701986136112) (lf 1597507) (lf 1597507)) (node (lf 7584202800) (lf 104465953243198) (lf 7584202800) (lf 7584202800)) (lf 10201251864)) (node (node (lf 12282290339) (lf 16643981398) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 828752500516749320) (lf 1679437) (lf 1679437)) (lf 17249018097) (lf 100067101294636))) (node (node (node (lf 42334217805837) (lf 8855473082258443518004) (lf 42334217805837) (lf 42334217805837)) (node (lf 131954281685164) (lf 16844587028) (lf 131954281685164) (lf 131954281685164)) (node (lf 136903762026697) (lf 104465953177620) (lf 136903762026697) (lf 136903762026697)) (lf 3244363)) (node (node (lf 48930482233365) (lf 9150539929242110165056) (lf 48930482233365) (lf 48930482233365)) (node (lf 136901614280857) (lf 16844931104) (lf 136901614280857) (lf 136901614280857)) (node (lf 531485236082262086) (lf 6308806688) (lf 531485236082262086) (lf 531485236082262086)) (lf 7379472332187444281368)) (node (node (lf 87046201075363972919787536) (lf 8855464088253328293964) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042086981) (lf 16443179102) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007267) (lf 882809985267433534) (lf 2007267) (lf 2007267)) (lf 131951596797976)) (node (node (lf 12416491657) (lf 128657893703776) (lf 12416491657) (lf 12416491657)) (node (lf 15101173961) (lf 855758700957646856) (lf 15101173961) (lf 15101173961)) (lf 3227913) (lf 8855392013067104190508)))) (node (node (node (node (lf 548899) (lf 136350985551916) (lf 548899) (lf 548899)) (node (lf 128655344107691) (lf 1103464381204840456) (lf 128655344107691) (lf 128655344107691)) (node (lf 48384216547396) (lf 7010456379322219577356) (lf 48384216547396) (lf 48384216547396)) (lf 3293463)) (node (node (lf 3288473609) (lf 8265096208204882935862) (lf 3288473609) (lf 3288473609)) (node (lf 3557179412) (lf 1103472078725873686) (lf 3557179412) (lf 3557179412)) (node (lf 16779010258) (lf 855785094336987158) (lf 16779010258) (lf 16779010258)) (lf 954848888546885643)) (node (node (lf 102814874558611) (lf 954873077937373256) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 1103478676869480486) (lf 35738356244535) (lf 35738356244535)) (node (lf 61030076801099) (lf 101166210400294) (lf 61030076801099) (lf 61030076801099)) (lf 8412580072309605793816)) (node (node (lf 29140078338083) (lf 8855464092651374805076) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687899719) (lf 16845226054) (lf 56630687899719) (lf 56630687899719)) (lf 8121147479) (lf 7822338307344378200092))) (node (node (node (lf 2483200005) (lf 7822338320538517733428) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 1130507969201946632) (lf 130304007577741) (lf 130304007577741)) (node (lf 4353854988144777773078) (lf 101164465569804) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3227943)) (node (node (lf 29139004497941) (lf 125356540198966) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091735) (lf 134700509429786) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181475939) (lf 972862187813208090) (lf 7181475939) (lf 7181475939)) (lf 1053954470104891403)) (node (node (lf 10537353356) (lf 9150593976835685220424) (lf 10537353356) (lf 10537353356)) (node (lf 4362584112) (lf 1130500274902138922) (lf 4362584112) (lf 4362584112)) (node (lf 15906676941) (lf 855777393997496362) (lf 15906676941) (lf 15906676941)) (lf 8412634115505134338072)) (node (node (lf 12148056197) (lf 1080987063388209238) (lf 12148056197) (lf 12148056197)) (node (lf 13490495625) (lf 101164196724744) (lf 13490495625) (lf 13490495625)) (lf 17249018041) (lf 8855473069064303984668))) (node (node (node (lf 79791760533807327459983364) (lf 1053941275965440052) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 1130494775330652172) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 104457765650452) (lf 66526426865737) (lf 66526426865737)) (lf 3277119)) (node (node (lf 10201784466) (lf 123157785346106) (lf 10201784466) (lf 10201784466)) (node (lf 136901614297269) (lf 134701314785312) (lf 136901614297269) (lf 136901614297269)) (node (lf 6778798116) (lf 91264431472672) (lf 6778798116) (lf 6778798116)) (lf 6346382606463792283672)) (node (node (lf 35736342732825) (lf 8855392030659290234956) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 134701986332720) (lf 14161584323) (lf 14161584323)) (node (lf 2105585) (lf 104465953570878) (lf 2105585) (lf 2105585)) (lf 8855446045267516456984)) (node (node (lf 126456052375714) (lf 125358956118106) (lf 126456052375714) (lf 126456052375714)) (node (lf 42336164282380) (lf 765686708410073096) (lf 42336164282380) (lf 42336164282380)) (lf 17248952513) (lf 8265042159511796252716))) (node (node (node (lf 95118293049477) (lf 128654940913716) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557187619) (lf 137999849668628) (lf 3557187619) (lf 3557187619)) (node (lf 123709622395033) (lf 118759604551700) (lf 123709622395033) (lf 123709622395033)) (lf 3277145)) (node (node (lf 101715094462601) (lf 119859653066816) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 16845226016) (lf 16711622809) (lf 16711622809)) (node (lf 16711999717) (lf 792723699337134116) (lf 16711999717) (lf 16711999717)) (lf 9150359763266782461976)) (node (node (lf 2885984291) (lf 126457528238156) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853827) (lf 1103489673596534846) (lf 117111478853827) (lf 117111478853827)) (node (lf 2023651) (lf 972881979425620030) (lf 2023651) (lf 2023651)) (lf 8486276978811053899804)) (node (node (lf 1515697) (lf 8855473108646722584676) (lf 1515697) (lf 1515697)) (node (lf 131956429390024) (lf 675616911396077580) (lf 131956429390024) (lf 131956429390024)) (lf 3195149) (lf 1080958476085805100)))) (node (node (node (node (lf 1597573) (lf 9150404814656219037748) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 134699301470216) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 101164465258508) (lf 119311307530437) (lf 119311307530437)) (lf 3277083)) (node (node (lf 1812111379) (lf 981884780365398070) (lf 1812111379) (lf 1812111379)) (node (lf 134152768102578) (lf 1130496975025029142) (lf 134152768102578) (lf 134152768102578)) (node (lf 1576312652513886238) (lf 972878684648833046) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 11543085067)) (node (node (lf 119857237680274) (lf 8634031099575349706824) (lf 119857237680274) (lf 119857237680274)) (node (lf 96111964126363120197550110) (lf 1103486373450989606) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 58830449360938) (lf 101166210727974) (lf 58830449360938) (lf 58830449360938)) (lf 105563317338136)) (node (node (lf 10773132750418740527108) (lf 8855473099850629562452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821732469624815622) (lf 134704670687320) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986667575) (lf 8486457122796149047324))) (node (node (node (lf 11074084997) (lf 112162266251316) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 137997836697608) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106603593) (lf 855760899980902412) (lf 48934106603593) (lf 48934106603593)) (lf 3162411)) (node (node (lf 46732801187861) (lf 9150666024534118629430) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 1130496975293464602) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504023779) (lf 747682207921127450) (lf 15504023779) (lf 15504023779)) (lf 981901273039798283)) (node (node (lf 1286284) (lf 8855464086054305038408) (lf 1286284) (lf 1286284)) (node (lf 106115691389105) (lf 138000118399018) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129856929895) (lf 101166881521712) (lf 62129856929895) (lf 62129856929895)) (lf 8412670144302153367576)) (node (node (lf 125906229502117) (lf 1117018059967332438) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646729) (lf 828744803935240200) (lf 1646729) (lf 1646729)) (lf 2056411) (lf 7822230229749414133804))) (node (node (node (lf 13490004101) (lf 8265123228703135580212) (lf 13490004101) (lf 13490004101)) (node (lf 62126769446957) (lf 134699570249740) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287234073) (lf 101166075904020) (lf 53332287234073) (lf 53332287234073)) (lf 3227973)) (node (node (lf 1253401) (lf 9150639005135377612858) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 138000520839200) (lf 12416639129) (lf 12416639129)) (node (lf 15906676933) (lf 107764488110112) (lf 15906676933) (lf 15906676933)) (lf 8412417942723020161048)) (node (node (lf 53330676293661) (lf 1080976068271849548) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734143692867) (lf 138001461477438) (lf 46734143692867) (lf 46734143692867)) (node (lf 974931) (lf 12348637254) (lf 974931) (lf 974931)) (lf 8855464059666025971736)) (node (node (lf 12416589991) (lf 128657491050586) (lf 12416589991) (lf 12416589991)) (node (lf 15906480269) (lf 882806691161735176) (lf 15906480269) (lf 15906480269)) (lf 3187075) (lf 109962706092076))) (node (node (node (lf 94568470126724) (lf 9150422830154240180278) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282405043) (lf 16443179028) (lf 12282405043) (lf 12282405043)) (node (lf 1008925627771322520) (lf 104459913379860) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3260783)) (node (node (lf 118757524684936) (lf 125357211287616) (lf 118757524684936) (lf 118757524684936)) (node (lf 34638576050203) (lf 1130500274499485732) (lf 34638576050203) (lf 34638576050203)) (node (lf 2040039) (lf 101166076379172) (lf 2040039) (lf 2040039)) (lf 8412526029114077249560)) (node (node (lf 6644129827) (lf 1026937269984608340) (lf 6644129827) (lf 6644129827)) (node (lf 117111747322053) (lf 138001460576318) (lf 117111747322053) (lf 117111747322053)) (lf 2056403) (lf 7527082315773431414812)) (node (node (lf 1400875) (lf 131956697071716) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 747674506507747340) (lf 6107619411) (lf 6107619411)) (lf 3162383) (lf 8634058105779951190060))))) (node (node (node (node (node (lf 155653) (lf 9150611975841031946284) (lf 155653) (lf 155653)) (node (lf 90068884532267569981440010) (lf 131957099724906) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569923) (lf 76970511728652) (lf 14698569923) (lf 14698569923)) (lf 3326223)) (node (node (lf 253969) (lf 8633977046484216512566) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 16442245140) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 738672807227195414) (lf 1794139) (lf 1794139)) (lf 3219847)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 134701180862500) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876169) (lf 828755801064947750) (lf 1876169) (lf 1876169)) (lf 7822239225953552613400)) (node (node (lf 11476983971) (lf 14227783764) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 134703328510020) (lf 125908377182341) (lf 125908377182341)) (lf 9224480056518695862450) (lf 98966515908636))) (node (node (node (lf 1089541) (lf 7822320306140008218676) (lf 1089541) (lf 1089541)) (node (lf 26391299309580) (lf 1130494775062216712) (lf 26391299309580) (lf 26391299309580)) (node (lf 52232775721031) (lf 738667309669056524) (lf 52232775721031) (lf 52232775721031)) (lf 3244321)) (node (node (lf 12013723795) (lf 8634058111277509328950) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680279) (lf 1103489670912180246) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332622901280) (lf 7969849206241004863510) (lf 53332622901280) (lf 53332622901280)) (lf 1053941275965161483)) (node (node (lf 18143888236565) (lf 1053952271081717832) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935583414) (lf 137999849963558) (lf 105565935583414) (lf 105565935583414)) (node (lf 16175177963) (lf 972868786359828518) (lf 16175177963) (lf 16175177963)) (lf 8412616101106624823320)) (node (node (lf 15369281699) (lf 9150666041026793046100) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 5682227753418909384712) (lf 40136939708425) (lf 40136939708425)) (lf 2039929) (lf 1116978477548617756))) (node (node (node (lf 882795696314450053) (lf 8634031088580233429044) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7449485359) (lf 134699302109192) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348761) (lf 972859988789870612) (lf 53332287348761) (lf 53332287348761)) (lf 3178801)) (node (node (lf 1237015) (lf 105565599039546) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 137999044624410) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007363) (lf 972878684917268506) (lf 15504007363) (lf 15504007363)) (lf 1008926169741606923)) (node (node (lf 2080595991) (lf 128656283091016) (lf 2080595991) (lf 2080595991)) (node (lf 140750441922744) (lf 1103486374122078256) (lf 140750441922744) (lf 140750441922744)) (node (lf 1974385) (lf 882802288954474544) (lf 1974385) (lf 1974385)) (lf 1026904284635775000)) (node (node (lf 10847144907794593103878) (lf 15704342614) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256454401242972170) (lf 101164196823048) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 2105581) (lf 8264961094718503436332))) (node (node (node (lf 352267) (lf 123157382692916) (lf 352267) (lf 352267)) (node (lf 16174686381) (lf 134700240912404) (lf 16174686381) (lf 16174686381)) (node (lf 123709622493385) (lf 93463454760980) (lf 123709622493385) (lf 123709622493385)) (lf 3342663)) (node (node (lf 48930482233367) (lf 9150503900445091135552) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184565) (lf 16442245152) (lf 136902151184565) (lf 136902151184565)) (node (lf 61029808365607) (lf 12348932128) (lf 61029808365607) (lf 61029808365607)) (lf 85772107743256)) (node (node (lf 87045020344130017658339344) (lf 9150593979034708475980) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 16845832266) (lf 46734412161093) (lf 46734412161093)) (node (lf 64877763379250) (lf 118759604600920) (lf 64877763379250) (lf 64877763379250)) (lf 9150638986443679940632)) (node (node (lf 1368201) (lf 8634112177562782056544) (lf 1368201) (lf 1368201)) (node (lf 1974477) (lf 101164197462024) (lf 1974477) (lf 1974477)) (lf 3318163) (lf 8043735273822407524396)))) (node (node (node (node (lf 548875) (lf 128654404042796) (lf 548875) (lf 548875)) (node (lf 129205167022243) (lf 1130480481410842632) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933972369477) (lf 76973196083212) (lf 48933972369477) (lf 48933972369477)) (lf 3211543)) (node (node (lf 2214731789) (lf 9150503894947532996662) (lf 2214731789) (lf 2214731789)) (node (lf 6863008549520194945170) (lf 1130488178931875862) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51683154083914) (lf 765694404991467542) (lf 51683154083914) (lf 51683154083914)) (lf 774704900767711243)) (node (node (lf 85231410240267290920763402) (lf 8855355999663247949896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126002723126591642) (lf 134701181157412) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2040009) (lf 792724801264680998) (lf 2040009) (lf 2040009)) (lf 102264782405656)) (node (node (lf 15235113123) (lf 8412724220483030745172) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 16442441798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007221) (lf 7822320292945868685340))) (node (node (node (lf 4630585349) (lf 8633977045384704884788) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 134702523547656) (lf 97318390292621) (lf 97318390292621)) (node (lf 65427317907527) (lf 792710505197600780) (lf 65427317907527) (lf 65427317907527)) (lf 3309861)) (node (node (lf 29138736029715) (lf 8634103147273783115830) (lf 29138736029715) (lf 29138736029715)) (node (lf 531458844581576726) (lf 134700241502230) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 17181712600) (lf 855768595756744730) (lf 17181712600) (lf 17181712600)) (lf 981890277923356679)) (node (node (lf 17594132414484) (lf 8855419050058031251528) (lf 17594132414484) (lf 17594132414484)) (node (lf 12819316918) (lf 137999850127398) (lf 12819316918) (lf 12819316918)) (node (lf 16175177957) (lf 101166479032362) (lf 16175177957) (lf 16175177957)) (lf 9150485864056349065240)) (node (node (lf 12148121765) (lf 1117012562409111638) (lf 12148121765) (lf 12148121765)) (node (lf 48383411126280) (lf 675614712372822024) (lf 48383411126280) (lf 48383411126280)) (lf 991320) (lf 123155772080156))) (node (node (node (lf 581639) (lf 981883680853770292) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 1130488178260787212) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 84667361607700) (lf 53332287332425) (lf 53332287332425)) (lf 3162431)) (node (node (lf 84023517546408279848181766) (lf 116560715481146) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115288719541) (lf 137999044952090) (lf 106115288719541) (lf 106115288719541)) (node (lf 8634112179769926238370) (lf 101166075904032) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 16107044875)) (node (node (lf 6375596055) (lf 8265096220299510841420) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 138000521019440) (lf 4765294659) (lf 4765294659)) (node (lf 925744) (lf 104465953275966) (lf 925744) (lf 925744)) (lf 9150566928849641881624)) (node (node (lf 15503515811) (lf 8634085152666482901082) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 738665110645800968) (lf 42336231399437) (lf 42336231399437)) (lf 17249018081) (lf 9150422824656682041388))) (node (node (node (lf 80999653353768227677749252) (lf 9150620987438333214772) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 134701180551188) (lf 1466419) (lf 1466419)) (node (lf 119311307448473) (lf 107764488110100) (lf 119311307448473) (lf 119311307448473)) (lf 3260747)) (node (node (lf 48929945329673) (lf 116561118134336) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526425) (lf 16442441760) (lf 12953526425) (lf 12953526425)) (node (lf 531485236082262054) (lf 6308839456) (lf 531485236082262054) (lf 531485236082262054)) (lf 7822194189957278826520)) (node (node (lf 87046201075363972785569808) (lf 9150611993433217990732) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 55531042021381) (lf 16845832286) (lf 55531042021381) (lf 55531042021381)) (node (lf 2007251) (lf 7969876249829001691198) (lf 2007251) (lf 2007251)) (lf 136349643374616)) (node (node (lf 1515685) (lf 131956428636256) (lf 1515685) (lf 1515685)) (node (lf 16174915785) (lf 7969849198544423469064) (lf 16174915785) (lf 16174915785)) (lf 3260681) (lf 9150539918246993887276)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7379517383576880857140) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944578930204834) (lf 1130485978969063432) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 48384216547348) (lf 693631313126834188) (lf 48384216547348) (lf 48384216547348)) (lf 3162395)) (node (node (lf 3288604689) (lf 8634031089679745056822) (lf 3288604689) (lf 3288604689)) (node (lf 29140413874196) (lf 1130493676490096662) (lf 29140413874196) (lf 29140413874196)) (node (lf 137453652033690) (lf 882806692101259286) (lf 137453652033690) (lf 137453652033690)) (lf 10469212171)) (node (node (lf 120407060603027) (lf 8265096218100487585864) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244527) (lf 1130500274633703462) (lf 35738356244527) (lf 35738356244527)) (node (lf 61030076604459) (lf 101166210433062) (lf 61030076604459) (lf 61030076604459)) (lf 8633941001194523066392)) (node (node (lf 55528894275619) (lf 9150611997831264501844) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687883331) (lf 138003205521482) (lf 56630687883331) (lf 56630687883331)) (lf 8121147447) (lf 9150503880653881835548))) (node (node (node (lf 4630683653) (lf 918833285802065972) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 1103489669972656136) (lf 130303739076749) (lf 130303739076749)) (node (lf 4353827965996922093590) (lf 101164465602572) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3260711)) (node (node (lf 46731190542357) (lf 126456051843126) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 137999044313114) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778806339) (lf 738675006250450970) (lf 6778806339) (lf 6778806339)) (lf 13690830859)) (node (node (lf 1286298) (lf 123158724870216) (lf 1286298) (lf 1286298)) (node (lf 4362584096) (lf 138001058709546) (lf 4362584096) (lf 4362584096)) (node (lf 15906676909) (lf 93465870909482) (lf 15906676909) (lf 15906676909)) (lf 112160387203096)) (node (node (lf 15369412773) (lf 1117015860944044118) (lf 15369412773) (lf 15369412773)) (node (lf 14564270277) (lf 74771756908552) (lf 14564270277) (lf 14564270277)) (lf 16711884985) (lf 9150638988642703196188))) (node (node (node (lf 9740205138888510980100) (lf 1080962874132316212) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416622125) (lf 134702523580428) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972287513) (lf 4697882644) (lf 48933972287513) (lf 48933972287513)) (lf 3309887)) (node (node (lf 100065759912082) (lf 9150611983537613340730) (lf 100065759912082) (lf 100065759912082)) (node (lf 12953526455) (lf 137999849668640) (lf 12953526455) (lf 12953526455)) (node (lf 55531914428452) (lf 93463454760992) (lf 55531914428452) (lf 55531914428452)) (lf 7084252369413516525592)) (node (node (lf 53328528777241) (lf 9150539935839179931724) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 138000521216048) (lf 15235326147) (lf 15235326147)) (node (lf 1974449) (lf 107764488126532) (lf 1974449) (lf 1974449)) (lf 9150593950447406153752)) (node (node (lf 12416508069) (lf 8634112174264247173210) (lf 12416508069) (lf 12416508069)) (node (lf 5167939596) (lf 828759097586614280) (lf 5167939596) (lf 5167939596)) (lf 17248821441) (lf 8412616112101741101100))) (node (node (node (lf 112710479093893) (lf 131953475846196) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187603) (lf 138000118136852) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930329) (lf 12348801044) (lf 136904298930329) (lf 136904298930329)) (lf 3277151)) (node (node (lf 119307280507017) (lf 8634085138372831739968) (lf 119307280507017) (lf 119307280507017)) (node (lf 9150449853405433594008) (lf 1103473179177041956) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15504023753) (lf 855785095276511268) (lf 15504023753) (lf 15504023753)) (lf 94568200896536)) (node (node (lf 2886000675) (lf 128656551526476) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 1130511271360757822) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023635) (lf 104460987383870) (lf 2023635) (lf 2023635)) (lf 9150359765465805717532)) (node (node (lf 1450121) (lf 126459138850916) (lf 1450121) (lf 1450121)) (node (lf 1728595) (lf 693631310173995020) (lf 1728595) (lf 1728595)) (lf 3244301) (lf 1116987273641639980)))) (node (node (node (node (lf 1335443) (lf 100067638165556) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 137997836353544) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098997070630109380) (lf 855760899175350284) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293467)) (node (node (lf 3422724115) (lf 1008906378532274230) (lf 3422724115) (lf 3422724115)) (node (lf 134152566751396) (lf 1103478675795738646) (lf 134152566751396) (lf 134152566751396)) (node (lf 1576312102422495262) (lf 101165136855062) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 918833285130780683)) (node (node (lf 119859250954395) (lf 8855392028460266979400) (lf 119859250954395) (lf 119859250954395)) (node (lf 11732417495893935505438) (lf 1130507971215212582) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 137454793089250) (lf 855775193632063526) (lf 137454793089250) (lf 137454793089250)) (lf 7527172385566955733016)) (node (node (lf 10773348923200854310916) (lf 9150621005030519259220) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736550504451858438) (lf 134704670818392) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16712130791) (lf 8855392004271011168284))) (node (node (node (lf 13221568645) (lf 954862082821095476) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693858444) (lf 1103500665089097736) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882133) (lf 855760901323079692) (lf 66526426882133) (lf 66526426882133)) (lf 3195179)) (node (node (lf 46732801122309) (lf 136351656640566) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802505322647) (lf 1130500273828397082) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772459235) (lf 765696604014723098) (lf 15772459235) (lf 15772459235)) (lf 119852807929867)) (node (node (lf 2214846491) (lf 9150611991234194735176) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744825) (lf 138000118562858) (lf 141300197744825) (lf 141300197744825)) (node (lf 62129856929839) (lf 972878686393663536) (lf 62129856929839) (lf 62129856929839)) (lf 8486457120597125791768)) (node (node (lf 125905692565637) (lf 15301640278) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270217) (lf 675614715862499336) (lf 14564270217) (lf 14564270217)) (lf 2056379) (lf 9150395803058917769260))) (node (node (node (lf 13490135177) (lf 9150566944242804670516) (lf 13490135177) (lf 13490135177)) (node (lf 62126769446929) (lf 137998105133068) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769369) (lf 90164919828500) (lf 66526963769369) (lf 66526963769369)) (lf 3162439)) (node (node (lf 18143619768341) (lf 128655343566906) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622839) (lf 16443179040) (lf 16711622839) (lf 16711622839)) (node (lf 15906676901) (lf 12348604448) (lf 15906676901) (lf 15906676901)) (lf 8486204919017992585240)) (node (node (lf 35736342700049) (lf 1117004865827684428) (lf 35736342700049) (lf 35736342700049)) (node (lf 55530236715075) (lf 134703329247300) (lf 55530236715075) (lf 55530236715075)) (node (lf 974899) (lf 118759604551750) (lf 974899) (lf 974899)) (lf 9150611964845915668504)) (node (node (lf 11879637129) (lf 131956025983066) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 101164197134344) (lf 130305886822541) (lf 130305886822541)) (lf 3195139) (lf 918828887755554860))) (node (node (node (lf 112160656171140) (lf 7379562420672666271798) (lf 112160656171140) (lf 112160656171140)) (node (lf 12550840499) (lf 16845832212) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454554264) (lf 693636810953408534) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3285391)) (node (node (lf 118759605084310) (lf 126456722931776) (lf 118759605084310) (lf 118759605084310)) (node (lf 32439015923739) (lf 134702523777060) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892553) (lf 101166076510244) (lf 1892553) (lf 1892553)) (lf 8486313005409049673752)) (node (node (lf 11208532131) (lf 1035944469373567060) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 138001460740158) (lf 125908377215173) (lf 125908377215173)) (lf 2056371) (lf 7822230220953321111580)) (node (node (lf 25841543503907) (lf 136354743648356) (lf 25841543503907) (lf 25841543503907)) (node (lf 6107586627) (lf 765688905285664780) (lf 6107586627) (lf 6107586627)) (lf 3211535) (lf 119858310889516))))) (node (node (node (node (node (lf 286725) (lf 125355869110316) (lf 286725) (lf 286725)) (node (lf 102815948431523) (lf 136355146301546) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569875) (lf 76970780164108) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 385041) (lf 109963377180726) (lf 385041) (lf 385041)) (node (lf 12282388627) (lf 16844931092) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905947) (lf 828753600967917590) (lf 52232909905947) (lf 52232909905947)) (lf 702645106632753163)) (node (node (lf 50031738724379) (lf 918844280918343752) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 137999715745828) (lf 105015911211163) (lf 105015911211163)) (node (lf 16712081609) (lf 765703201084489766) (lf 16712081609) (lf 16712081609)) (lf 819738700836945944)) (node (node (lf 12013854883) (lf 8486484175180238897236) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167502018) (lf 134703328641092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2040053) (lf 9150422815860589019164))) (node (node (node (lf 872488965) (lf 900818887292551220) (lf 872488965) (lf 872488965)) (node (lf 24741830492172) (lf 1130496974085505032) (lf 24741830492172) (lf 24741830492172)) (node (lf 52232775720983) (lf 828753600296828940) (lf 52232775720983) (lf 52232775720983)) (lf 3277089)) (node (node (lf 14161207443) (lf 119858981978166) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 134700241305622) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510329888) (lf 855766398881218582) (lf 6510329888) (lf 6510329888)) (lf 12080021511)) (node (node (lf 18143888236557) (lf 1117002666804428872) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935583414) (lf 1103500667102363686) (lf 105565935583414) (lf 105565935583414)) (node (lf 15906726117) (lf 792726997872017450) (lf 15906726117) (lf 15906726117)) (lf 8486403077401597247512)) (node (node (lf 99517413499043) (lf 131955623329876) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964745) (lf 630578716770140168) (lf 48933166964745) (lf 48933166964745)) (lf 8121139288) (lf 119857237147676))) (node (node (node (lf 73735) (lf 8855392017465150701620) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 137997836992520) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882121) (lf 101165404733460) (lf 66526426882121) (lf 66526426882121)) (lf 3211569)) (node (node (lf 47832447000599) (lf 8412616119798322495546) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 134700509773850) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 101165405290522) (lf 15504007331) (lf 15504007331)) (lf 14630469643)) (node (node (lf 4228112411) (lf 131954818023496) (lf 4228112411) (lf 4228112411)) (node (lf 140750441922736) (lf 1130507971886301232) (lf 140750441922736) (lf 140750441922736)) (node (lf 925806) (lf 972874283917967408) (lf 925806) (lf 925806)) (lf 1035911484024733720)) (node (node (lf 10847144912193109417990) (lf 1117024657037197398) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175328511995280900106) (lf 74771757006856) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 2007277) (lf 8855256905078282829868))) (node (node (node (lf 614411) (lf 8486529193584326639668) (lf 614411) (lf 614411)) (node (lf 132504104607917) (lf 137998775795732) (lf 132504104607917) (lf 132504104607917)) (node (lf 136904298930389) (lf 101166881308692) (lf 136904298930389) (lf 136904298930389)) (lf 3162443)) (node (node (lf 48929945346057) (lf 112163071557696) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622745) (lf 16844898336) (lf 12416622745) (lf 12416622745)) (node (lf 65428391780391) (lf 104458571202592) (lf 65428391780391) (lf 65428391780391)) (lf 6641602569237720039448)) (node (node (lf 87046200935750735069642768) (lf 123158993305676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505183301) (lf 134704671424600) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023669) (lf 118759604731992) (lf 2023669) (lf 2023669)) (lf 128653061865496)) (node (node (lf 12416589989) (lf 8855473106447699329120) (lf 12416589989) (lf 12416589989)) (node (lf 1843401) (lf 7231979435594699227144) (lf 1843401) (lf 1843401)) (lf 3178761) (lf 8265096202707324796972)))) (node (node (node (node (lf 286739) (lf 9150666019036560490540) (lf 286739) (lf 286739)) (node (lf 102266125508770) (lf 134699301371912) (lf 102266125508770) (lf 102266125508770)) (node (lf 46734814781461) (lf 675616914885754892) (lf 46734814781461) (lf 46734814781461)) (lf 3227927)) (node (node (lf 3288473613) (lf 112162400469046) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 134700240994326) (lf 1482805) (lf 1482805)) (node (lf 51683154083866) (lf 792716002755739670) (lf 51683154083866) (lf 51683154083866)) (lf 810733698323546123)) (node (node (lf 85232590831888008332066826) (lf 9150503904843137646664) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227823600260169882) (lf 137999716040740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117024664420122824) (lf 855785095410728998) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 7822284261949826400280)) (node (node (lf 8338730055520019054755) (lf 9150593983432754987092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 16845094982) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2023543) (lf 8412616103305648078876))) (node (node (node (lf 1409392645) (lf 9150485879449511854132) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 138001058430984) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 855785093665898508) (lf 52232641372183) (lf 52232641372183)) (lf 3162407)) (node (node (lf 29139004465171) (lf 8855464076158700388406) (lf 29139004465171) (lf 29139004465171)) (node (lf 531454995955236886) (lf 137998776385558) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1859683) (lf 84667093221402) (lf 1859683) (lf 1859683)) (lf 12885426187)) (node (node (lf 17594132414476) (lf 9150566955237920948296) (lf 17594132414476) (lf 17594132414476)) (node (lf 1581121) (lf 134701315375142) (lf 1581121) (lf 1581121)) (node (lf 16175177933) (lf 7231979454286396899370) (lf 16175177933) (lf 16175177933)) (lf 109961363914776)) (node (node (lf 11611185285) (lf 14630469718) (lf 11611185285) (lf 11611185285)) (node (lf 14564270277) (lf 693629111150739464) (lf 14564270277) (lf 14564270277)) (lf 16712130777) (lf 8486529180390187106332))) (node (node (node (lf 1122313) (lf 1026919677798563892) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 134699569905676) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 972862187813158932) (lf 66526963769429) (lf 66526963769429)) (lf 3211583)) (node (node (lf 100615582834835) (lf 12482953274) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639157) (lf 134701180551200) (lf 12416639157) (lf 12416639157)) (node (lf 1876069) (lf 90164919828512) (lf 1876069) (lf 1876069)) (lf 16643981319)) (node (node (lf 6375858207) (lf 8486457149184428113996) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 138000521052208) (lf 5033730115) (lf 5033730115)) (node (lf 1974509) (lf 972881985465417790) (lf 1974509) (lf 1974509)) (lf 119856968712216)) (node (node (lf 15503646887) (lf 123159932829786) (lf 15503646887) (lf 15503646887)) (node (lf 5167988804) (lf 828753600028393480) (lf 5167988804) (lf 5167988804)) (lf 17249018049) (lf 7822320301741961707564))) (node (node (node (lf 81000833945388945089052676) (lf 126455917625396) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 137999715434516) (lf 3691421747) (lf 3691421747)) (node (lf 136903762026649) (lf 12348604436) (lf 136903762026649) (lf 136903762026649)) (lf 3342667)) (node (node (lf 48930482233353) (lf 1116998268757917760) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711688377) (lf 16845094944) (lf 16711688377) (lf 16711688377)) (node (lf 135255434215590) (lf 747687703063347236) (lf 135255434215590) (lf 135255434215590)) (lf 774702704563159064)) (node (node (lf 1335331) (lf 125358016593996) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 16443179118) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2007219) (lf 972881979022819390) (lf 2007219) (lf 2007219)) (lf 6641602571436743295004)) (node (node (lf 1351817) (lf 136354475212896) (lf 1351817) (lf 1351817)) (node (lf 16175079629) (lf 855758703373565960) (lf 16175079629) (lf 16175079629)) (lf 3293449) (lf 116559775957036)))) (node (node (node (node (lf 1204357) (lf 7822239241346715402292) (lf 1204357) (lf 1204357)) (node (lf 128655344099490) (lf 1103466580228128776) (lf 128655344099490) (lf 128655344099490)) (node (lf 46734747664404) (lf 693631313395269644) (lf 46734747664404) (lf 46734747664404)) (lf 3195163)) (node (node (lf 1204243) (lf 8855392018564662329398) (lf 1204243) (lf 1204243)) (node (lf 3557064724) (lf 1103473178237517846) (lf 3557064724) (lf 3557064724)) (node (lf 53332690034775) (lf 101165136658454) (lf 53332690034775) (lf 53332690034775)) (lf 918828887084204043)) (node (node (lf 120409073885339) (lf 8412670170690432434248) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244511) (lf 134702523793446) (lf 35738356244511) (lf 35738356244511)) (node (lf 60480320979018) (lf 972878685722574886) (lf 60480320979018) (lf 60480320979018)) (lf 8855301930079440338968)) (node (node (lf 55528894341157) (lf 125358553464916) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664485213765386246) (lf 16845094986) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7986798679) (lf 954848888681562140))) (node (node (node (lf 4630814725) (lf 8412634130898297126964) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907620) (lf 134699301781512) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1777753) (lf 972878683977744396) (lf 1777753) (lf 1777753)) (lf 3309863)) (node (node (lf 46732801155093) (lf 9150639002936354357302) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841255) (lf 1130493676758532122) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181492323) (lf 828753601236353050) (lf 7181492323) (lf 7181492323)) (lf 116554004594695)) (node (node (lf 10537353356) (lf 8486529204579442917448) (lf 10537353356) (lf 10537353356)) (node (lf 35738289045536) (lf 1130507971483648042) (lf 35738289045536) (lf 35738289045536)) (node (lf 15906480301) (lf 855785096081817648) (lf 15906480301) (lf 15906480301)) (lf 954846689658306584)) (node (node (lf 15369281669) (lf 15033172054) (lf 15369281669) (lf 15369281669)) (node (lf 1777865) (lf 972852292208459784) (lf 1777865) (lf 1777865)) (lf 9445854497302812229816) (lf 9150666010240467468316))) (node (node (node (lf 9740205143286557491204) (lf 1116991671688151092) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62126769446959) (lf 1130507969470382092) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426865689) (lf 4966318100) (lf 66526426865689) (lf 66526426865689)) (lf 3350935)) (node (node (lf 12215058583) (lf 125356808634426) (lf 12215058583) (lf 12215058583)) (node (lf 106115288719513) (lf 138000118136864) (lf 106115288719513) (lf 106115288719513)) (node (lf 6778552356) (lf 96761989693472) (lf 6778552356) (lf 6778552356)) (lf 7379400274593406222360)) (node (node (lf 35736342732817) (lf 116561923440716) (lf 35736342732817) (lf 35736342732817)) (node (lf 124258908405955) (lf 134701986463792) (lf 124258908405955) (lf 124258908405955)) (node (lf 17248952497) (lf 972885284000301124) (lf 17248952497) (lf 17248952497)) (lf 123155503644696)) (node (node (lf 11208532105) (lf 126458467762266) (lf 11208532105) (lf 11208532105)) (node (lf 15906480325) (lf 792708306174345224) (lf 15906480325) (lf 15906480325)) (lf 1157561459784024256) (lf 8633977040986658373676))) (node (node (node (lf 112711552835717) (lf 136351522422836) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959873587) (lf 134701985955860) (lf 3959873587) (lf 3959873587)) (node (lf 136903761928345) (lf 12348932116) (lf 136903761928345) (lf 136903761928345)) (lf 3318163)) (node (node (lf 119309428007063) (lf 123158187999296) (lf 119309428007063) (lf 119309428007063)) (node (lf 1531963) (lf 1130494776941264932) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 101166076215332) (lf 1892581) (lf 1892581)) (lf 7379508360984463310872)) (node (node (lf 3422871587) (lf 136353133035596) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311491) (lf 134702925660222) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023603) (lf 972885277960503364) (lf 2023603) (lf 2023603)) (lf 94568469331996)) (node (node (lf 1515657) (lf 9150639028225121796196) (lf 1515657) (lf 1515657)) (node (lf 5839167571) (lf 76967961591820) (lf 5839167571) (lf 5839167571)) (lf 3260685) (lf 11543429164)))) (node (node (node (node (lf 1597587) (lf 7379562419573154644020) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 1103472077786349576) (lf 24741897609229) (lf 24741897609229)) (node (lf 134154915848402) (lf 76970511826956) (lf 134154915848402) (lf 134154915848402)) (lf 3326235)) (node (node (lf 5570207763) (lf 1026920777310191670) (lf 5570207763) (lf 5570207763)) (node (lf 134152768102564) (lf 1130500273559961622) (lf 134152768102564) (lf 134152768102564)) (node (lf 1843297) (lf 101165136986134) (lf 1843297) (lf 1843297)) (lf 954862082686615563)) (node (node (lf 981886983818403986) (lf 9150539933640156676168) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11732417495893667069982) (lf 1103489671985922086) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 137454793089194) (lf 855775196047982630) (lf 137454793089194) (lf 137454793089194)) (lf 7822320290746845429784)) (node (node (lf 10773348927598900822020) (lf 126458065109076) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736550504384708614) (lf 16442572894) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16712130743) (lf 9150539909450900865052))) (node (node (node (lf 11074117765) (lf 8265096207105371308084) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 1130522262853320712) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603545) (lf 82465519747092) (lf 48934106603545) (lf 48934106603545)) (lf 3244331)) (node (node (lf 83417800140907063963435012) (lf 7379562422871689527354) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968320663) (lf 138001058578458) (lf 135801968320663) (lf 135801968320663)) (node (lf 15369789635) (lf 792718201778995226) (lf 15369789635) (lf 15369789635)) (lf 123151745466379)) (node (node (lf 2214846487) (lf 125357748158536) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744817) (lf 138000118693930) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129856897071) (lf 101166881816624) (lf 62129856897071) (lf 62129856897071)) (lf 9150539907251877609496)) (node (node (lf 125906229436549) (lf 1117019159478976598) (lf 125906229436549) (lf 125906229436549)) (node (lf 50032947060803) (lf 7969669054559328321544) (lf 50032947060803) (lf 50032947060803)) (lf 2105595) (lf 98967589650476))) (node (node (node (lf 109961364447364) (lf 119858847760436) (lf 109961364447364) (lf 109961364447364)) (node (lf 11215908654132681342992) (lf 1103500665357533196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426767385) (lf 101166210138132) (lf 66526426767385) (lf 66526426767385)) (lf 3227975)) (node (node (lf 13745439023113) (lf 9150666026733141884986) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297241) (lf 16845832224) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369543845) (lf 12348637216) (lf 15369543845) (lf 15369543845)) (lf 8633778871607937433624)) (node (node (lf 53328528744465) (lf 13690912844) (lf 53328528744465) (lf 53328528744465)) (node (lf 46734412128323) (lf 16443179078) (lf 46734412128323) (lf 46734412128323)) (node (lf 811091) (lf 12348801094) (lf 811091) (lf 811091)) (lf 125354526933016)) (node (node (lf 1450151) (lf 136354072559706) (lf 1450151) (lf 1450151)) (node (lf 129756131000460) (lf 101164197167112) (lf 129756131000460) (lf 129756131000460)) (lf 3227907) (lf 9150503889449974857772))) (node (node (node (lf 112161729912964) (lf 105565330604086) (lf 112161729912964) (lf 112161729912964)) (node (lf 12148170915) (lf 134702925594644) (lf 12148170915) (lf 12148170915)) (node (lf 1117012018828214424) (lf 101165136347158) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 3309935)) (node (node (lf 972878684850667656) (lf 9150639008433912496192) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34088820293674) (lf 138001058660388) (lf 34088820293674) (lf 34088820293674)) (node (lf 1974501) (lf 7231979450987862016036) (lf 1974501) (lf 1974501)) (lf 9150395792063801491480)) (node (node (lf 11476967587) (lf 1053958868151484500) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853765) (lf 138001460871230) (lf 117111478853765) (lf 117111478853765)) (lf 1859795) (lf 8412526031313100505116)) (node (node (lf 58827831877675) (lf 128658296356966) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 792710503452540940) (lf 14698586323) (lf 14698586323)) (lf 3244303) (lf 8634085127377715462188))))) (node (node (node (node (node (lf 548869) (lf 126455380754476) (lf 548869) (lf 548869)) (node (lf 129204227498147) (lf 136355548954736) (lf 129204227498147) (lf 129204227498147)) (node (lf 981901281160872082) (lf 972854491231715340) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227925)) (node (node (lf 9961448981879765155846) (lf 8486421108292781178934) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 12550824099) (lf 16442441748) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 747680006481952790) (lf 52232909840411) (lf 52232909840411)) (lf 954846689523597323)) (node (node (lf 50031738740763) (lf 8486421118188385828936) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078634) (lf 1103500666968145956) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2040049) (lf 828759099599880230) (lf 2040049) (lf 2040049)) (lf 100065759117336)) (node (node (lf 15235080355) (lf 8855419056655101018196) (lf 15235080355) (lf 15235080355)) (node (lf 7822338331541218279556) (lf 16844931142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2007269) (lf 8633941003393546321948))) (node (node (node (lf 1409359877) (lf 8265042163909842763828) (lf 1409359877) (lf 1409359877)) (node (lf 26391299260428) (lf 1103478674856214536) (lf 26391299260428) (lf 26391299260428)) (node (lf 48934106488855) (lf 747674508923813900) (lf 48934106488855) (lf 48934106488855)) (lf 3195173)) (node (node (lf 12013756563) (lf 123157516910646) (lf 12013756563) (lf 12013756563)) (node (lf 65425170161703) (lf 137998776188950) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510280736) (lf 972859988790263830) (lf 6510280736) (lf 6510280736)) (lf 12080021515)) (node (node (lf 15944730714125) (lf 13422477384) (lf 15944730714125) (lf 15944730714125)) (node (lf 12886466746) (lf 1130522264866586662) (lf 12886466746) (lf 12886466746)) (node (lf 15906726093) (lf 101166478868522) (lf 15906726093) (lf 15906726093)) (lf 8633977029991542095896)) (node (node (lf 125905692565667) (lf 136353669906516) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 828739306377019400) (lf 48933166948361) (lf 48933166948361)) (lf 991350) (lf 8634085118581622439964))) (node (node (node (lf 188423) (lf 9150539922645040398388) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 1130485979237498892) (lf 4228243499) (lf 4228243499)) (node (lf 48934106505241) (lf 855768595756695572) (lf 48934106505241) (lf 48934106505241)) (lf 3244337)) (node (node (lf 84022336846697872777953286) (lf 109963645616186) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 137999044657178) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772442819) (lf 855768596562296858) (lf 15772442819) (lf 15772442819)) (lf 15033171979)) (node (node (lf 6375596059) (lf 136352864600136) (lf 6375596059) (lf 6375596059)) (node (lf 140750441873584) (lf 1103489672657010736) (lf 140750441873584) (lf 140750441873584)) (node (lf 7584202800) (lf 882809992917844030) (lf 7584202800) (lf 7584202800)) (lf 1116976278525362200)) (node (node (lf 88859811120685952352403462) (lf 16107044950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328519691862294538) (lf 972852292208558088) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 140754267570412) (lf 9150404810258172526636))) (node (node (node (lf 1155085) (lf 125356405981236) (lf 1155085) (lf 1155085)) (node (lf 16174817457) (lf 16441933844) (lf 16174817457) (lf 16174817457)) (node (lf 123709622493337) (lf 96761989693460) (lf 123709622493337) (lf 123709622493337)) (lf 3195211)) (node (node (lf 18143619751945) (lf 954868679890862144) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622837) (lf 16442277920) (lf 16711622837) (lf 16711622837)) (node (lf 61029808136231) (lf 118753161953312) (lf 61029808136231) (lf 61029808136231)) (lf 6715389545532692463640)) (node (node (lf 87046201075363972919820304) (lf 8486529206778466173004) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 138003206307928) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056437) (lf 12348932190) (lf 2056437) (lf 2056437)) (lf 9150666008041444212760)) (node (node (lf 1450149) (lf 126458870415456) (lf 1450149) (lf 1450149)) (node (lf 1974497) (lf 855758700689211400) (lf 1974497) (lf 1974497)) (lf 3211529) (lf 8634031084182186917932)))) (node (node (node (node (lf 548883) (lf 131952938975276) (lf 548883) (lf 548883)) (node (lf 128654404575394) (lf 137997836255240) (lf 128654404575394) (lf 128654404575394)) (node (lf 48933972254741) (lf 828747003226963980) (lf 48933972254741) (lf 48933972254741)) (lf 3277079)) (node (node (lf 2214731785) (lf 954863182332723254) (lf 2214731785) (lf 2214731785)) (node (lf 3557179428) (lf 137998775877654) (lf 3557179428) (lf 3557179428)) (node (lf 50033282596890) (lf 792716005171658774) (lf 50033282596890) (lf 50033282596890)) (lf 918820090991050763)) (node (node (lf 85232590957989897410068490) (lf 112163608428616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 1130496976098770982) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 882806693175001126) (lf 1925227) (lf 1925227)) (lf 864774697110732824)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (node (lf 47833655337027) (lf 16442572870) (lf 47833655337027) (lf 47833655337027)) (lf 8121147495) (lf 109961632350236))) (node (node (node (lf 2483134469) (lf 109963242962996) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 1103486371437723656) (lf 97318390243469) (lf 97318390243469)) (node (lf 4353854988144777773126) (lf 882806691430170636) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3211559)) (node (node (lf 46732801122323) (lf 9150611981338590085174) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091751) (lf 137998776516630) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913040483) (lf 84667361656858) (lf 6913040483) (lf 6913040483)) (lf 112155958018059)) (node (node (lf 15944663597068) (lf 119860189937736) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356162593) (lf 137999850258470) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175177901) (lf 855777392655319082) (lf 16175177901) (lf 16175177901)) (lf 7822338305145354944536)) (node (node (lf 15369347237) (lf 1026943867054456918) (lf 15369347237) (lf 15369347237)) (node (lf 1646789) (lf 74768938336264) (lf 1646789) (lf 1646789)) (lf 17249018073) (lf 125354795368476))) (node (node (node (lf 9739988966106397196292) (lf 1035926877187522612) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449600047) (lf 1103472078054785036) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332377) (lf 12348293140) (lf 53332287332377) (lf 53332287332377)) (lf 3244351)) (node (node (lf 100065759912082) (lf 119859250413626) (lf 100065759912082) (lf 100065759912082)) (node (lf 101717107974297) (lf 137999715434528) (lf 101717107974297) (lf 101717107974297)) (node (lf 6778798148) (lf 101166210138144) (lf 6778798148) (lf 6778798148)) (lf 16643981323)) (node (node (lf 35736342749213) (lf 8634031101774372962380) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033746499) (lf 1103500667773452336) (lf 5033746499) (lf 5033746499)) (node (lf 16175177905) (lf 104465953439806) (lf 16175177905) (lf 16175177905)) (lf 8634085116382599184408)) (node (node (lf 127005875298467) (lf 8634103167064992415834) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167988748) (lf 747672309900558344) (lf 5167988748) (lf 5167988748)) (lf 17248952545) (lf 900814489246040108))) (node (node (node (lf 81000834017446539126980612) (lf 9150639001836842729524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 134701314785300) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 12348637204) (lf 136904298930377) (lf 136904298930377)) (lf 3178841)) (node (node (lf 396334361072549908) (lf 12885606464) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 136902151184537) (lf 16442572832) (lf 136902151184537) (lf 136902151184537)) (node (lf 16175128805) (lf 765702101572861988) (lf 16175128805) (lf 16175128805)) (lf 8412490000317058220056)) (node (node (lf 2617548835) (lf 9150621000632472748108) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 16845832302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056439) (lf 104459913445438) (lf 2056439) (lf 2056439)) (lf 7822194192156302082076)) (node (node (lf 12416589961) (lf 8634112179761805312100) (lf 12416589961) (lf 12416589961)) (node (lf 16175079625) (lf 972852292611670024) (lf 16175079625) (lf 16175079625)) (lf 3178765) (lf 981879282807259180)))) (node (node (node (node (lf 1335429) (lf 8264961099116549947444) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1130488177992351752) (lf 1417261) (lf 1417261)) (node (lf 48384216432660) (lf 7969687071156861091852) (lf 48384216432660) (lf 48384216432660)) (lf 3244315)) (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 1130494776001740822) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690001951) (lf 101165136691222) (lf 53332690001951) (lf 53332690001951)) (lf 1053936877918584843)) (node (node (lf 102265051635858) (lf 8486457146985404858440) (lf 102265051635858) (lf 102265051635858)) (node (lf 35738356211759) (lf 138001058676774) (lf 35738356211759) (lf 35738356211759)) (node (lf 60480320978986) (lf 101166210596902) (lf 60480320978986) (lf 60480320978986)) (lf 9150449835259330035736)) (node (node (lf 55528894275589) (lf 8634112170965712289876) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736542807803314182) (lf 16845226058) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7986798647) (lf 8412670146501176623132))) (node (node (node (lf 9463472261) (lf 9150503893848021368884) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907596) (lf 137997836664840) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287348821) (lf 7231979437793722482700) (lf 53332287348821) (lf 53332287348821)) (lf 3326247)) (node (node (lf 29139004465157) (lf 128655075131446) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642742935) (lf 1130494776270176282) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913024067) (lf 747682205505208346) (lf 6913024067) (lf 6913024067)) (lf 116554004594699)) (node (node (lf 10537353356) (lf 8634103157169387765832) (lf 10537353356) (lf 10537353356)) (node (lf 4362469408) (lf 138000118366250) (lf 4362469408) (lf 4362469408)) (node (lf 8855504637150434525356) (lf 101166881488944) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 8265096191712208519192)) (node (node (lf 99517413499013) (lf 1080989262411497558) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564270217) (lf 675614713043927048) (lf 14564270217) (lf 14564270217)) (lf 2056427) (lf 136349911810076))) (node (node (node (lf 10268778629) (lf 12080300084) (lf 10268778629) (lf 10268778629)) (node (lf 35737416605713) (lf 134699570216972) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769417) (lf 118753161642004) (lf 66526963769417) (lf 66526963769417)) (lf 3195205)) (node (node (lf 12215050386) (lf 126456320278586) (lf 12215050386) (lf 12215050386)) (node (lf 136902151184567) (lf 134701985955872) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789637) (lf 104465953177632) (lf 15369789637) (lf 15369789637)) (lf 7822122132363240767512)) (node (node (lf 53328528777233) (lf 1008918473160179788) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 138000521347120) (lf 1613893) (lf 1613893)) (node (lf 974947) (lf 107764488454212) (lf 974947) (lf 974947)) (lf 8486529178191163850776)) (node (node (lf 1368229) (lf 9150639022727563657306) (lf 1368229) (lf 1368229)) (node (lf 13758931085) (lf 855785093397463048) (lf 13758931085) (lf 13758931085)) (lf 3162371) (lf 9150485875051465343020))) (node (node (node (lf 112711552966797) (lf 7084387493895012302902) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691405331) (lf 138000520839188) (lf 3691405331) (lf 3691405331)) (node (lf 1117015867454554312) (lf 104458571202580) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244399)) (node (node (lf 101165338640520) (lf 9150611986836148224064) (lf 101165338640520) (lf 101165338640520)) (node (lf 34638576115739) (lf 1103478676735262756) (lf 34638576115739) (lf 34638576115739)) (node (lf 1974503) (lf 972878685588357156) (lf 1974503) (lf 1974503)) (lf 810731501582188568)) (node (node (lf 6644097059) (lf 1008922871206690900) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182403) (lf 138001460543550) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056419) (lf 118753564753990) (lf 2056419) (lf 2056419)) (lf 7379508363183486566428)) (node (node (lf 828759099600830600) (lf 128658162139236) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6107603027) (lf 738667307118788620) (lf 6107603027) (lf 6107603027)) (lf 3293453) (lf 8265123224305089069100)))) (node (node (node (node (lf 1597603) (lf 9150449850652492824628) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 1130493675550572552) (lf 26941055082509) (lf 26941055082509)) (node (lf 134154714497220) (lf 76970780262412) (lf 134154714497220) (lf 134154714497220)) (lf 3178785)) (node (node (lf 1812127763) (lf 1080963973643943990) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 134702523662358) (lf 1499191) (lf 1499191)) (node (lf 53332690018337) (lf 855766397270605846) (lf 53332690018337) (lf 53332690018337)) (lf 981883680853491723)) (node (node (lf 119859250946194) (lf 116561655005256) (lf 119859250946194) (lf 119859250946194)) (node (lf 11732412989545260630046) (lf 134701315047462) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1126029664987136170) (lf 882796793812254758) (lf 1126029664987136170) (lf 1126029664987136170)) (lf 900803494129762328)) (node (node (lf 11611185315) (lf 9150639019429028773972) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 16845226078) (lf 1646665) (lf 1646665)) (lf 16577781943) (lf 116558702215196))) (node (node (node (lf 13221601413) (lf 8412670159695316156468) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 134699301978120) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 101165136265236) (lf 53332287348809) (lf 53332287348809)) (lf 3260715)) (node (node (lf 83418980732527781374738436) (lf 8043645209526441345082) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 1130507970409906202) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789603) (lf 792718204194914330) (lf 15369789603) (lf 15369789603)) (lf 125351037157387)) (node (node (lf 4228128799) (lf 126457259802696) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272048) (lf 134702523875376) (lf 106115624272048) (lf 106115624272048)) (node (lf 61030076833839) (lf 855780691190202416) (lf 61030076833839) (lf 61030076833839)) (lf 116558433779736)) (node (node (lf 8412526040113556504708) (lf 15435874390) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 693629111553441800) (lf 58829979623499) (lf 58829979623499)) (lf 2056429) (lf 7379517379178834346028))) (node (node (node (lf 106507) (lf 8634085131775761973300) (lf 106507) (lf 106507)) (node (lf 11216124826914795126800) (lf 134699570413580) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103971162662587912732344344) (lf 91264431472660) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3260743)) (node (node (lf 48929945346069) (lf 136351925076026) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526453) (lf 138001460477984) (lf 12953526453) (lf 12953526453)) (node (lf 9003074083391570215076) (lf 118759604551712) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 8855139800492854706200)) (node (node (lf 53330676293657) (lf 9150566957436944203852) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505150531) (lf 16845832262) (lf 55530505150531) (lf 55530505150531)) (node (lf 811059) (lf 12348932166) (lf 811059) (lf 811059)) (lf 9150620972045170425880)) (node (node (lf 12416508041) (lf 9150612004428334268512) (lf 12416508041) (lf 12416508041)) (node (lf 1679561) (lf 972878683709308936) (lf 1679561) (lf 1679561)) (lf 3260675) (lf 112161729380396))) (node (node (node (lf 112161730035853) (lf 900819986804178998) (lf 112161730035853) (lf 112161730035853)) (node (lf 12148170899) (lf 138001460477972) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454455960) (lf 82468338401302) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3252619)) (node (node (lf 972878684850667656) (lf 128655746220096) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34088820293658) (lf 1103489671851704356) (lf 34088820293658) (lf 34088820293658)) (node (lf 16711983305) (lf 855774094120435748) (lf 16711983305) (lf 16711983305)) (lf 98966247473176)) (node (node (lf 12013838499) (lf 1080980466318360660) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 134703328313412) (lf 125908377247941) (lf 125908377247941)) (lf 1859763) (lf 8486313007608072929308)) (node (node (lf 90068884478223274941366282) (lf 131956831289446) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 101164465160204) (lf 14295916739) (lf 14295916739)) (lf 3260687) (lf 9150593961442522431532))))))
set_option maxRecDepth 524288 in
private def p23175 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xce45b54eb585f2233a759cb9f085a2aba758c42d1359180e301808691b70be42db85bb0a26236a757caad090e2aa2756ce87166a09245be4eab81ba0322754c5671c622b2a753c513078d3a1e1238e869bff37fc5b54e6f81c239ba752c0e11ce53a8e745824116693a8613182109d3f3a7c126824f16353a7e597824b16f93a7619788f09d3716e459c848713a93a662738e229b9337240e1464f8c6219fc327831c9d2f07c45b54e858b7216ec7428311119d3a562dc88f09d2301147484e939c8a191a748c029009d3a3e070808f047e3772586cb3d04522c32746c0451c0d3a2e123823d1689379e0228de69d13009c5384e87849e2cf26eec0451c3619d431a81c1001a00146ee4e1b808a17b43088e1a9c1f383c0e24e858b722292741c67b0ca1379e6f385f89d032d141528a9c9bdf004c0438def0bb539fe33a8640845305f41144e7d828a018473e46598cfe1962331c6550cc508ae2db85bb0456084273ec3190216194c33a861a9c5f38bc0434e7b8bf6021a73ccb3105f22d12114c5b70b7608a41094e779c8e058a73ace450be539ce04f80c69ce30fe424a848c9cdf0114047813d02c6031c70986229cbf19ec31f4a659b8e397c53280e7151d39b60358e698c8219d42fb422f845e38ea732c6750bc1398633d85fe8c0318040434aa1957e371c5504ab99b8e2af2460c26f0521159e2b38ab91cca39a46e388c115422b7c09e8047168a16e42dd811f0036398459a823d00c6024c04385fb16b21a0c31d81e103fe05cc58d4e6383c22d62730c5b70b7608526fdcb5903ea28c2460cdc70b7a37ec7308345118139862bd856f0b7e0b241618e0303a608d47314dfb8af615bc2df8e631cc20b241618e031bf539861968e611b21366631c8d9904b923062db85bb118139ae13783009c6f05cc71b8dc49cd3399455c85bd068a39a2460ce61118139a65598ab91576399455f85b7065e23fa732cab91ba137ee0e982349573159c55c85b70b7637ec4054ab99b2215ec2b78ab9157e398c1308e6103e23992731c5b7101539862db8e61062223fa730c5b7116d2ae60f88dc70b6e2ae4130880a957316dc47f857b0ade0b0c6c885b716b20c4445b45679b22159c1878e63060209d455c8dc71cc12ae610b85b70b76084455c4e6583ba0b02731ce631cca399e0f58abc9ccb2ad410c8abb03e22af2731c30f0b6e398c18888ff1cca16f40f883449ccb16f41a14e639b8e0c3c730c57b0ade16dc45b82c303c20b222b3c5670af616dc17f827504de22dc43882cd0531397e07080dd14d1181630286830bcd397613782fe9c6338c455c4e5b87ee158a520ca41142d29b653680db1525390e2dd8e429cb309446e84e5784de0a3a72ac1ff1ca7021c6f7863a9ca31a0431c4e4f81c2013a726c67f0c61392e54c8a73144a392606e80c69c8f188c722c67f0bd139060248e409c870c9c169832a9c83009c0274e3f9646139c5c345f18d0617c271ec5f90c72021c08382029c7700f403c4e3980c601240b98e231c6f07fc3178e358d0618ea707ce0f0c6138ce0248e229c63144c5634e2f8bf21a042f74e2d87ae00fc03e4e2b811a087c12f4e29806e01e23b8c7710efe06543d64e0d806e04da2f1c0930122286a2ecc62d0c6a17642f185e50cc23834029465d8cfe1972713c2b101a9389631a86750cc1388e0b981c29c430ee402e4e1f811e2b6270ec01b0429386e0278003018d38662898b629c2f01ac12e8e158be21a0c3224e138cfe1832708c60d1c1f19fc2fe46498bc61922545ce0f1592052c5454e0f8286051c5564e0d800e0e5a6fbc5bd0b7637da57ecafd04322cca705c6810c1138260238029011e0384703c04f1b7f021c6df85e49c0b19ec30c4e038b7616dc700c183042937fe2dd8339055e0c926fec5fd010d37ee13083269bf30a7c1924df786560c9c15783469bb337643164df58286031a6f9c6810c5937462de85bb065637441934df18d06185232dc6810cb537be34185fa9bdb187c0b24deb8b760c9c1968de49bd316ec2dc811a9bcf17642f2804e9bcb058c30f8de38bb217e40434de18382377e307867b0c653776063804f1bb718246ecc6810bc9375e34186049ba7374c6eac5bb064d374e6e9833916dd374e2dd85bd0656374616983469b9f16ec2db82109b9b18440b981c11b97178c31a4dc98c6a021c2f186009b8f16ec2dc8dc29b8b05cc0e04dc38142047a6e0c25d010e190c6dfc6810bf136f60f383469b77163c2d34db9888a1fd20c3c185030e160a6dbc58f0b4909e62c582789b6b094419845a9888216a26d9c3f5082536c62ca8391085d09e613c82989b5f110c2514dad8b3a16142e682d70b69128e0af84a29b57057c19942e98b0a09ec17482989b530fe42464da782b20cca6d2c5831b47006c00e84ca8863166422180c50861368621c8d9f87ea10420bfc17f02fa0c2a6cec30b02fa083a6cdc62d1b331a04321430b8b760c2a325c6810c95365e33d860e9b2b09ec14b418182fe06042c14d93876e01726c8c5b70b76236a520ca39090e29026c7c5d30b8d36361d8805c837b06f40d480209b17164c22d85a889170efc2454d898a6a171a6c3c3bf091d02a605481189b0b164c2d44d8387fe10040104d818b52156c1474d7f84b2152a6bec27506220bf26bdc49507f2122a6bcc2590441) (q (ReplayFast.packedGroup 6 0x2aec04880451b9205bc7338ab495ab2c8c5548a85054a03746ee45119d163a8c59844e38542159c2718b7d0a22144c5bc451189c61442545c045155e2cf45978149054a373457a460f8b7216ec08f80951b8e0a842b3804500ca144c5878a731532037415280c70c1e19ec2ff8087011e2b52530c2a11d51138e0ee84e294972a647378ad489c70a842b385b90b6e16ec2718b911586047c00d8215166e144c5c344e385420bdc74f85670b7215ec2b785b70b76138c6e3811f0592006c04a8215117e023c5258af10a262ba2525c56f0aee13b45458a6089c70a842b385b70b762b2c55b8ac71c6201941158215149605b404484e2917f0a842b38045117e018c04385fd0cfe183457a851316462aa455f8a8495eb01145578a89157e2cba45fc045009a22fc5878a9900ca0a940438e111c952b960a48aaf15522b262898a98957f0a947244a8b967a139c5874a61961e2a6415288b294ab10b47554a51804e274e06e804e919f196c2f24511854216e42db85bb157e144459a48bf854216e42db85bb158e2ce4288ce1d023d0bde0a4814d155a371c56442a185ee023c0488ad905420bdc0478ebc85430bdc04882a1117e14440ee88bf0542233c5be8b790a262c6c5be85b90aee15bc2db84ed16ee139c4e948cf85422c9c45fc2f70122387c17b808914aa077417b808914a2298415085b90aee15bc2768d911d2d199e0488e1e89cb0cbc45f449b9d0a3a52215c32f1d2910a616c82c085ef10a46e882a105ee126c17b8ae500c2011446784291516380c75180870bf61a0c33382a108563aec17bca8b1c060a842728a8b1c062cd459e8ae500c2011446784291d46021c2ff867b0ce617ec3418667054216e42db85bb05ee3a92545caf515163aec5bb4a8b95ea2ddc57a8b2115ca3a7c54588cf08520a842dc85bd068a3a7456a4a8b919e16dc2dd8a8a95eb2b9403080451d3e021c2fe867f0c622bd458682f916363a645be4b0d85423b0257ac56f0aee13b415085b91bfe2b9403080451d3e021c5868b0f15ea0d3c5914b0d8ade15dc2768ae500c2011474f80870bf61a0c33388cf0b6e16ec5868a8b842a2a2c1084b0d967a3a942738e9a95cb051409d8ade951705b410b8ae4919f10a46e88429169610a41508a8b1c06233a572c061008a021c2fe867f0c620a846e081c1053e3a12545c56f0aee13b42dc8b131b222d5a467c5b90b7639e44674511964e2d12244c4b50a2d10a62448a8b0912380c2dd84290a220cac14f82b700c2011459b8b910492021c2fe867f0c1a2b92288c4290912380c15084e5966e126e5938b76885310a42448e030542374c288849b09c9144621484890b760cac15b8e03054201840228a9904922aa40438ea71d4217ea24dc5b91d6110a62448e0300c201142148ead010e17ec34186670912380c75244298912380c1508061008a3ab404385fb0d06199c2148b3508572df47538b78885301840228087054216e42dd8eb50bfe19ec33984891c060a842dc85b70b762c3417bc49b119e2764215842916720bdc2884a8b828a2a2a752c2a100c22e7c59d8ea717292b965538ea515c93a9e1a78ea689cb139459d4ec18b7216ec4674ebb85422c9e2dc85bb1d6912262448b270b760c9c19c8ebb16bd3afe002804e9d7b16ec193833915b93aee5938dd30b760c9c19c8b17164e16ec195829f00c2011412684e71c1f383c0434489828e12226fbc2451b892c9e5938b1b054216e42bb856f1bee2dda593ce9f1d2e05140308045010e17fc33d8673054216e42bb856f09da3aec595849b13aa108c1c88b27076a24ba75dc2a10b7236440a28061008a021c15085b90b763ad45864ea18d06199a74bc2a10b7215dc2b785b70b762e4427688cf13b2275417c8539166e3a844ed4dff963636445be4a51961e08ac5284df796fa13b46c8c4e713a9295652a822b16692dee0438e1101912a2e08185bb02762a2c56f8b6b856e0caa530cb3d0456298257ac5fb0d06176c03080450b6e16ec10a816d02fa2bd40148013013229c2271c04509c52c362fe867f0c6217e434085e5167a380c597830f1d3e01142db85bb161a05bc74882150382036400d829f054a033c5574a5b854a3772328c24104962c4a272cb9f0ca20924030804502e6138e2738dc88543139415080911d2e2d4a150c4e5172a0a842718b7a8ca32cac6ff8df689c713946e885bb16d60c9a244c13b15d90a862728b9f0542380c46d8b3a854f080c006810a854313945958b9f00c20514022824f010e17fc33d86510912138c18f8d91054e0a84288c5110ac5138e0308145049e0bdc2718a5a9d7316642b14eaf83e22dba5becdd316f92e5e012806e94b7021c2fe867f0c6237240e28177054e158a272c487172e296c59c8249028e018402284e5010e38fe0478ae889cb121c5cb8a5b167209240a380450b7617f433f860d0c6213945bc832b053e3aec7578b2289cb17fc33d8651172e09240a382f9063613945a6832f15d113960ee8b970aee15bc2dd84e494b7121c75c809101122d341158a5a89cb13b471f88d689c7139427185629d5f0adc7578ea515d13aee0228dc49d73121c5cb814700c201142db85bb1c060854591801b02da05f41268b05010e00a42fc85fd0d0219fc2f28631009e070406c829f019e0cac75782a516f13ade722863c96d7) (ReplayFast.packedGroup 6 0xcbc18d460f86360cbc63f45f98bf22f0465e8c7b02923a3c65745f9849601240308653028a17e469245118c86183c2888d091a0a2f3c65b8c270482018c17c8091004a086c10086410cea17dc035812519a11446152851118f5183e321860f0c8601840a286511a123414613824105f2086c10086678c761a0c326831e8ca305140308049049619445ea8d2518560be40b980890cab394c10146518496012403086510ca70be40b982030c7a19fc3188dc48ca305142fccc8b0bf22f42321cd1b1a7e331c6978be9194230e4024823f00c205cc04881430436395231ac6831cf5183e65b8cbd182a32ec024824b00be086c71b460d8bc6080a2fcce8f19a5178e72f86188a230184024824b054a32345dd8c8b181a024417c8173004a086c101863d0c76190433f86830cea17a432285f7009e0974035815118fd126e33a86528457344c1528c9683b7195433641d58d02184a0adc49b16c6126c5ac815b03b6126c15080650456380c0ea85110bc614445a08add0292011c049832f15fa37022f1c0651b8e178c306422b82b6126c0ed82a103da08aa2bbc05f011a087c017806a8937056c0ed849b045a28e40ef8b2303d22c140b78b790ca2371c5548047054a070431686810c8615ec2b782c9169a040c2b385bd0b760d145748093065e21dc12e81fd042e373c59c449b83ea15da115c5bd068a371c2bd856f05920194081856709360f046e3822b0ca218342dc85bb023e02542fc8ad3159e29a4152816f006207040098e650c6917e66f48121029219446e3822b0c1e024c19780871b8217e410b86811b9e187c0b180db14da0864539460f84562c4c53b8af91d0205bc6f082288c1b371c5478a9d152604fc049832f1b82085c10c8dcf153115de1168a31145209042bb45e380962a9a2bbcdc7045a28a42f18a13143605241978a0f01b608b46e38a13008e01946f481211bc908a604b80db018d076e116822903b2076c51642a1845a28b2114c22d0542056c6e3857b0ade0b240f98228885738645b7422b808e012454b42298206159c6e3822d0b72288c51c8a1b142601241258065027e0a945228513144a373c114822b042e287c505808b005e0abc1df88a482b708b40ad842b142e077c55e44e584de158a215c42b1cc6056a215c15b085616f41a281e31c061392215c15b045a15dc0ad822d0856056c0ed8e03045a291446d8a248aef076c518442b83b628e20adc15b157a08b40fa8a1685ef00ec6c6415b82b608b46fd4167843e02346e0415b8b7a0bdc1a2865102b62c8c5a68ae900920cbc0498b95045a28e4574814500c216e42dd808711e2230c2fc81050d021e2430f8e0d02ce058c24f80d91b262e4a0adc2f70c1a16f417b83450b72199c2bb832f08562cac24386ab02b515de3078aec885716f41a2842b009216f41a2815b065e15dc2b784ed171a139c47d442b973e121c2154667845a16e450d8a411d3918362de8345045a28a45898ad90092056c5a941c38092070a0adc651028a01842dc857b0ade121c306849b11e20b24078874d02be056c24c80871cc219ca2ffc5ff010d139611685b90b7628945148a1b14820be4272460f890e07d4306c57b0ade16f41608341093517f61fc848a85ef07cc17b44e387ea158a17bc56f0aee13b411685b91446291451b8a411b210abe717806e854307cc518422d855e08b42dd832b053e0c9c19685b90b76047c04a8de90242371c15082f71cde052c57642f7951e050455642a1845a0a842b385b90b760bdc701832706560cb414f82b70bfa38fc2718de9023e048404a8a4b0a26374a2fec22d05ee16ec19582b71c0617f42dc85bb14c2047c04a8de9024208b4195829f064e0cb452582491ba517f617b82af0b7216ec08f80951bd20484116832b056e0a7c193832d1c0601145328a4b00c637ac0438a69004e379a157c22d05ee16ec19582af05422af2271c08f05422aca17bc2f71ba208b217bc22d054215ec2b785bb064e0cac19c8ab9058908b61168b79054208b42b382f71636380c59a851316f90bde150822d15420bdc09e8ade85ef138c1168b4505422a8453f80dd0cce39042f286810bf208fc0328045010d08b61508567045a380c5308dc715ca08b47018a6109c6199c6e38e87008a0bdc5548a851672009c06e80631c0d0bde1168e0314c2138c3338dc71d0e011403280870542159c7018aaf008a17e434085e505ee144c5288a7285ef17e434085e5008a2944544422d85420bdc27188bf1d3e29543338dc715aa3a7c27188bf14aa371c2bd856f0592183c6e780650b7216ec08f80950cce371c02280870bf217f4340867f0bca183457a8a8b045a3a2454b89d314e108b60328045010e17f433f86310bf21a0432185ef042e0a842b3825f1b8214e47428dc9038a0efc002816f054a01bc549822d148d2a2e0228a9d14ee2afc589460f8b7216ec08f80951b8e183c5454a5585422b0a45fc4e30542159c45f8e0314c2371c3338ae51d0e29842dc85bb023e02546e382a10ace011455a8065010e17f433f860d155e29542898eb31d562a2252ac04514e6295459d4aaf95922aba55ac04516722aa45428b9500c603742168b7a917f0a8417b84e31d3e2ad42dc85bb023e025400d8dc70cce16dc2dd8215117d2ad61508acb158e2adc55a813f15652ad627380650542))) (q (ReplayFast.packedGroup 6 0x12da326c01b01460a640df46318c72377c31844b783da33d2009c0310026066c05f84b706c2133a151ccd1054619345e7467f800a19f6722804e8ccf04ec09180270c6919363268c5e8c9f05c401481ff1d6e013a326c045012604ec11e806301ce009c7034619805e05c42fbc06b1cd207fa288c42307290d461a983510b050b1e136828e855308fc046802f043e19f2100ce4d0c71021e1008087053e0b1c1008087055232ec697814519a60a7c697823f1a4e14440e0816f03d633ba288c32f0c9d0aa610082a9010e14445f48cc70bee3392288c173047e0a7c31c862f0c6638d4741820305f232bc197813f0639121604c860885530804043829f05520b1e69f8cbd1a4a091c17c8173040618f472681c0857f0afc2ba82c685530aa424243199c4a0e5a154c201047e021c14f81730c7218bc71a820303fe086428882f905510806043829f196e346c6828d0905f2091c0a28319184e086c3338200863332dc68d81451a0a091c17c8d09010e0a7c668832f0632193471a8203001a39f4090861887f708f41fd467d80be385a0b3c05f02cd0abe02f82ae8cf701246e446758092383a2ecc04b0bb119ce09e8e088c13091c304467180ca3a9a114c13d045119b609e8e8e8ccb017c5cb4657848a38e2029c04500a5013e022804e80ab011402a4051808a0142085c0610215070602481c080df017c03741ff80c607fa086c0610219043e030810e8733012c1cc439780960e5a035c05f00d50f1603283c4872b012c1ca439d80960e721cdc04b0735071e02481c6838b01240e240c9808e0322065c0470195031e02380c6878701941e1406d80be01b2101c06304050f1e03283c68403018c10045dd8cfe1772314c67f0c51181e33f86068baf1a042eb46538d021992328c6750cf918ae33a862a8c8719ec33946418cf619c2312c67b0c49176e34185da8c4f1a0c32b45e18d06189a009c5e10025177e2ef80128bbb177400945db8bb6004a2ebc5d7002518d604780450c6918ee17c8145048e0c6231cc0491bed18c604f80471be917ee09d85fa8537162c14d43098b760c2220ec5890839147e2db851e892716e424944918b72124226fc58709bd10862c484208837162420d441f8b12107a28ec5b70a3914862db85208a3716dc28d42998b160a6214ec58b05390a5e2c582968b6b16142da430d8b760c32183c5bb060d18b62c58d948c3708b451e4613845a28e218dc22d145105e61168a24810f05e40438d1b1a7e33946638d2f06362fa42fbc2a718ed0fee6cc81fe854f024c09d817300c208fc024809901ce048c0138e410bca1a042eb86130c5a004c15385fa863703540788d4a854f04347118dc5096e0fec17d85970ac5021e2fb82a7010e186a115c0ed02c9021e1208087196e305465d8caf00be086c0b98630810f0514115808706362f4231ace77009d08ae03082411a0a2f3c6688c2705f202440928025043608aa153c2a70c3732f46848d2500c2051417c824b02e6080c32086750c36335463385fb80c20264091810a854f17dc1538cbb1a0a2f440a2831b99a60cbc18d8c628bd3131c010431b8122039c0918e771c810a9e2fb82a70bd2021e0b9806304820be404382030c761a0c32682f9028a090418d8c548bd32f046578c4b065e04fc048817300c609040738e410bca17a4340867f0c72188c0ff8163042e08640908e3b1965021e120806302e60be4101863b0d0617ec0a28049013218240918bc50122021a153c241179e32dc6688091028a0be41978c5f01ce048c15381628bf3024472045f78bee07d469c45f78bf217dc242460f8a6a08d22fbc24100c605cc30785f7182a32bc10d863183fe18ec34186450c1917de0b982410c6230cc66e808d043604942fb463182e618c410d821903d2308a318c24100c60be4101863b0d0619143068c1f011a18c42fbc06305f2080c32086750bee1824001806a8c1b09043064631983e049c62a460f8c1e07d4660460f82e6018c12082f90406183c304809903ea31ba307c1211c52085c0fa860e8c2b33740918c6e8c1f18ec341864504823374306c093065e0972304c063028a0be4306810a8bf3341465b8cd1065e024c17c82410bf2344a153c0630c4a188433d86830c7e185415345f980c607a4676817104323664101422b9cda08020bcc179045614460fa8d4a845708ac65e8d091a4a3234030814505f2092c0b982a50cce080a115c2a3045612160fa8d26845709041158c7b054a05cc03180491b8a18c433f863d03fe0864154ccb303d23302115c17300c6090417c82030c7a19fc3188049048237140fa822a854707d468941798a2205e468d8d3f198e34bc5f48ca10546038467242a3854631dc048817300c208fc0248e410bca1a0471e42a3828602440b98061047e012415181211caa085c10c8e3b19fd0a8e04f814300c2012408686350c2905e62fc8d091a0a2f3c65b8c870482018c17c80450122051404f860905520a8c307810f1a42018c2428e53040605e42b1461980c6080c1008171042e38ec676460f8122011417c80630482185c30c867f0cf617a431f8203000a393c66846098c1e0514048804505f2090473986090d02179402280631c3619d43208ebf0405183e0708cd08bf3092c2fc82a518f632346458061028a0be40b982030c761a0c326860e8637) (q (ReplayFast.packedGroup 6 0xc8a547c59d05a216d2545c30f03f20c1a118c23100f92a261908281060d2a161fa8437082529fe257856294ef12bc2684a7388e612aa538c261068d29b6173829885c30b8414c4a698b9a171a532c5230b8d298617785b494ab16e42e345c98b92171a528c44b082d0e3602f8063044b06541124385870a00641c64a4b8afe137a523c3fd083929161ab83d094830ff420f4a3d83720a6a51cc27b053528de03b81389463099c19f4a2d83660a72514c5cf0b8d28961bf84de944708241854a1f8976146a50dc1150925285e03080650c31284e2e88267068d156620985590b49283e1ab84ce941712fc25e802093a70ff4248422384b2088a461c0b9025d22fe21d85a48d57082428f46818b221692330c5890b8d195e1048306879f019402f83ce8c9f019403186208c7f09841a0463b80c2017c096c1590259188625885188c330fdc24740098092198432e8dcb1bfa00240e14615807e01ea304c397119e014a2f4c12900d5178e260851a890b00ac1d18397119e014217dc03700f5020e197813f0c69004e29281e88007020c00182fb00250ce626485e885f707c463780e719b9079626585828107004c04181f117b9020e0f980128007004c00181f11a4d000e00180830026023c0f88cdc8107004c46180030c42004c04181e4828708c4355408383e62ecc3278bdd010a020c5e2809902e6178c17a833902862eec6fc8a0e845f3a0c31d41e58c42004c0f286090c4205cc00981e503de2fa42428bb283cb18540f7864e8007000c30c8d26813f05bc7488dd90381000e3108013013e000c1178cc1048a0ce40f28cb31d22274c2f2422f845e051c09d8cea845f07c431f8c6e8007000c00981f11981000e32b80028187009470340038026188404f8003045e352c11780c305f622fa32ac5270a3d0bee12281731d2217946f98e510c7238cc101859705f60aaa31fc24500c6009c746422f848a05cc03180490ca9000e12281730c7e328417c80030406048431e8e451d22013c6418025045d18fe12286811bba0a946a5863f117f079467f463f848a018c0248dbf1d2108be1178c0c813f188400988bf118609140b981f3013e2eec5ee814394262ecc17a82030c7e38142fd8bc4813f2f7419c809f028609140b9864f0bc60bd4505832294270ce41588322917f004c45f88c391862f02507c049045218446e58638918707bc66046099a9605cc304809918dd22fe0098621048a05cc03180490cae07cc5f4865585f21952340c1450286328232bc14502763392327cbc502462eca2a7c5550a9e171a318c4af09a5042e0448025009d000e08585e5009e000c002860882170be412381d51ca2042c006820282170be40a2810a8c43344c30cc1f1002517de140830a810f0d2c1ca40138026021c69c42a782ca01b42f88620810f004c0438d2685470094092863483d312ec28f40f18c0e17ca043c01319820a8c0b9823f010e086c0ff8e7f011a018c024865702761802043c0131982004c61986570546004c0438bdd054e31ba043c0f10027004c0438d09197a34946158cd503d22f54633864f0bed07a66158d09048a32f466a8125011618640f48cf08c33087430c45f7824e0264012808902e6091402785e50bce39446eb81ff0406087445f40878026021c151823f0d0218c465d8c1502e6312c0498129005a17da318ca0f118630a431880e718c518c6012812501260c3c02785e50bce07546eb8c63013218c2461c23f02e6284c01288c294270a9c6024a0f941e07d45e84a0f941e07d45d4802d1765283e0b9823f118607d45d448c3812604942fbc21b0bed1a0632b8cd2854732dc1518d04802707d40098d09197a34945ea8cd50c9e023c09d80611186018434048c3848a05cc02480230056350c1eb807d042e3952340c2450092381a327c0e718cd17e62a8854d0b8d004e0fa8087002634145e88c6319760c3c04c802719a6048c07385f90bca179c0ea8dd70c6317ec05e84b784de0bf2009c4b703ea021c187865700262f043408c4a8027195c25b80870026193c06c863090ef007c1c4468182e608f407385f90bca37cc72881c1040609d417f464f83d6193c43b812318b518c607380e11c4e310225bc2a3196d0fee6f18dec81e3195c04982a302e6021c1fd84b701e10d661ac80be81e305cc11e81ff0c7a18fc7268e0518de070446185fa8027021c15186570d02036400980d9012605cc11e83fb01e2283c0ff820304320bd40f48c831bf218c2507c0930276012411e80631ca5282e14f82b10c622eea340c173047a1a0450581ff0432283c5d980db1c4e2eea507c1e918b6036c7138c82941705cc11e863d1c9a070414f81f51766036c06a8bba8d0307d4009cbb302460264009868093a705cc6f98e510382230c1014657810e195c4e98c5501b2037463f8e2719b9274e32b8cdd0c9e07ac66645e38216178c10148db830206fa327c091047a086432748c3853e0bd419242f38b161614179487782e608f443b821918b602642fc80270bca179c7288dd7040622fe72b80bc90ef02440b9823d0c9e07fc62d863d1c8a17e2355c3d900f91a0e29482348caf1a0c5e2401382e608f410c8657002607fa341c1f519b90fee031832d07f6085c0998e288d0307ac5e546298a4e171a009c1730c7a18a43038e7f0092018c00944b78432) (ReplayFast.packedGroup 6 0x37de2ce82d70581342619b8d09044d36d61878db49a1304a414a498b9a12262a6fac44b086e249a6f6c43b08a22482358cc550d6110a60e684289bd706541474de7832a18c26f2c03d010137864248ddd8fda26546edc195159d37660ca82c69b9b065452d85ab081e2aca6e4c3690c420f4410e8c169b8f0a0419083089b8b167c3584dc1807a01ea6dfc1cd09d9105620a82929b6f098c11a433584a208d2096c15906160c1c081830f025a0cd40338251046d366605c8c92882b158420a4d9589622c4a6c8c18f09a9324e6498414937326e44ef4559817215626c6c3f51ac30da42084d5d835e08d26a5c3f90ac533562e68cd492831d8c2238940939713b428649a9939611044d44d439b06107a69fc59311411b760ac86dc9a730d5c20f4d2f85a60afa695c4411b09349e1c0841e9a4b040c7354d219b6e21b268dc43b089a26ba615c585185534262208978937310dc4dc4d0586ae2d4a2ecc5bb0bb133fe0828e6a99eb02e44604cf1887611444914cef8586028408c4ced889a16aa0bbc1770b4d33ae2d98bc299cb0fdc61c4cd58b0a2dda669c0b9016a1b8a655c44f195533462208457122117662c385f88b9316142e440ff8bb203fa534c58514d1333629c899c998f16442d444e9872213a20bec17d09bd33062d2859110ad32f61b38da09977098411d4cb781722be2659c1bb09bd1ed63da80b9134532c605c82949277112c226893a995f0d9c559412b82b204aa3c6c3910f1932b6225844d086e2492655c44b086e1c7a650c0b9082d31de63b873d1937110439a4c978826324e2b08290991b361440d4c8b889a21d2644c44b089a20b262dc159094d18f602f863c854f022c153424580be0912625c365167908ae047822a982b14a4625406f805e01ba087c147021d2aee0148aba8bd300b42f4466781ce199a5a5c02d18292cae1778b2a8453011c114466581121992563c06100ca2b1a50fc525143d1b2601e81be800b139c00246a380c2018c735438d871a1a6a34ac1951695193e08a8c5a871b0f3c1c685310d650e36364838d0c9e14a429a86a28c9f1a54293864e8d630a041604697816a2ba2327c64f0d2d1a8e32786b08d370f3c34d46a188ca16d234dc69b0a62149c351864f0d41321e2c082c4990709ec1844c7f86960e622ecc10101a9001600285d8838f05cc0e34c1786d22aca564cc17159232c263dcb9f17bd31de5cf8bb9173e038c5e14c67927e14e44a14c63927e0d944b8496f93360da44b74aa7804a2a9a62fc0f3076e2dea62dc3fd092531560c1820e954f0224553804e98a3149c263851a979f173c5e74aa1804e2a82625c2090469311e01f8078988310f42218449131930e6136856296fb139c5be4c2b8b96171a153c02d054d30a631781c0984f04f40498a9c984716242c28476982f04a40918c169843359c6b085131a55031e0a580c6829308fc0488148983f10d42d54c1d83d60a6a60dc259066d19f633e8622982b04a4045806c8c2f181c30b4c138a5a28a2153c129054d03c6016808b01e130462be841e981b1794027406f843e01ba5f4c16f03812f560fe8d7c97a305cc33d4a5b832a0a520a4c14914b519162f08644979f14bc2e344a98952171a0bbc55b052105d60bb81750ac52f2e64980e119b103c609480f0978b2f14656812718392f16094812318252efe0b78b92975b0d3c1e14ba587ee10425d1cba3175e2e840928bac97472e8c5d28127177d2e8e0948123174518260ca84d481e301b407880be800b00440028608978314cc2e34bbb816a105a242c34b09092ece5ef80e317712ea606d8bb8973f2e7c07080e7187d2e7e62780dd18f92e5e6ae84e71acd2e5608a81329497292c14b4b93847e19ea2ecc5d903852e462be858103192e361408308970f0d2c1d0839496fb09340e14b7b806e017231ec02f049205c410e85dd0c7a07fa122c243011a37f2087c487021d071e12281c6907f029406b477d85a60d0a37cc6f90efa1b6405a87968efb02c405c87388df31be43be80b3107d2de6082848c96ef16ec2e34b6388420ffc1c44b598b3a0b6c2da4b5786ce2d4e25884ce859f0b3c13c4b4d86ca133a5a5c4d1168b155c2d34b418aba10342694b3d895e133a59dc27f05352ce629c84b50a292cde29a8077046d2cd66ab8be30746357a598cbcd1a1e0e8c6884b2f83560a72595c5cd08da16d258dc49516352c9e0ca82209647165c25a85629643165c53f42a382760a8a58dc0c5193522fe2c888be96270da42674b0f877e35ea586cc4f188a04945ff4b05816a0a4257ec5930b4d2bd61368af495f309b41484af581620a42578c1951cad0ef61de8dee95db0efc28a4ae987ea10f42094ae581720a4228cc3bf0a312b7e1fb844f016a104a56ec18f1cad2b660fe830085ff09d417f4acf89621342565cacf159631440938c1a959f2b3c6554ad58b16171a17fc10505fd2b4e1fb8412959f311c0948c109597048c0928c009593049c6104ac39bb6031a217c5570aba10ba55fc1fd05f906260c4818b0b052af60328de2957705bc0cc4ab982fa083201cc03900b92ade1b384d4956b0fdc2464ab38962134a557c25906612ab624383c2955307646444aa79cea01aa550c091009d18161d3840f00a2181405f4a9d808e2dea54cc59f0b05097e70a825e952f028406b4a93860a)))) (q (q (ReplayFast.packedGroup 6 0x215a399c8e50b0a20e4399895d12e61f7c0ca8e71058e2acc081888d06ae0a042ce8e6f18f529b613d8a6c8e67257439984951b5d17de0ae8b950a0e276a0aece83172a320c4728ea91d6209646bc815d10e2270c0ca8e7104420b1c08181f90bee22da0aec259077e35ec1e68dc906ae260c737815d0e9135e641c895d032a39c46bc82c7020607e42fb888c9d532e546418ea90ff5320e7418b9511ca0ba47418b951d6a320c758c7df1d4f202c58787f49907150c75381031d62320a75ac9ad0e9a23fe0af8443094d239647288ef11e22c3c47f4eb3816a325a758c30f155d3ab605a82949d5735e42898e669d533aac42e4e839d0603f45ca8133020626ec73889d09d073a0c0998103172a3aa41748ead10ba39c442b4ead9d5639c46ed89c29d57376c4ec4e838266040c2dd8561172a3aa47538e829d531fd473887fa9d4f3a9c60d815f0e9a39c43a44ea793b639c44e34e8391e239c44774e6d88da1072113c1951cda089a73ec4b10ac5158629685c8891b12342b0828e9cef06546f6c28f0abe134228bc4b10a2d220e1bc8e889057141c29b47d591061f546ec882a9b43112c695c3671749348605a8af899a309b41fc8eb898f716ec107830b0036007c203818898ef09ec1718c7a95332a6448884430e39248603e81348e4331dc490843d0e41307660e8298995b0b3414c4c8985ca0a6263dcd9d052d31de21c84530e812a6621f84590e69255e1fc8495086124b6194830884af095c12985fe90c314e44f340fd8a0203f240ac8151a5620ea413c5c3068d03f65ca850301f9208e21d89568e970bac08044db888225220aec15f066d03f607e84db02b9176605a872a82bb05744d38133020617644af892d06c636844d545d98c3225d41df8a048b1b0fdc6c344db82ba05d42d5433b8b0e12e454c41a9835220b4430844b108d06a60d48c8908ae208a0d4c82708a220f207ecb9501fa0f5c09c417582ea32b466889a682eb05d46f689ec82eb25dc4c68445122503f6281815d0bb203f426d8175195a3a144c0843f123905d62ec80fd02ea39cc2ea8531097a137c0f581d703da13d40ae84db08ee007427780d3026631ec081874b0b4a05f62c9858f116505d626d85d901fa39cc2ea853102ba0f740398b7b02fa2a2473e828700360c1c069833b02ea32b463b41758a620f7403985d91cfa05f4143830b020639cc2ea8307067605740d481750b1a03f4544801b01a62dec26d847718f616943a5c74b1ce21d1a26dc5d901fa39cc2ea853109b6007425e84df03d6075c2778e8313d913be19080d1057d136e29883dd00e639f4156c4bf0346137a0d4c57d0b02101c26f81111b3903f60ae84770a6203f425e84df03d607b408040fd9ce617540ae84770a620f740398e771cfa0a1c0be801b097e0c1c06b84df067607b407e415d89b60dfc1bd85bb055a136c1c1837702ba09ec14d81a91cf9057626d837b06fe0fc40ae84db06f6218c42d84ef1a41216e42d8457087e215242dc82d08822092425c85b0882212a752c3f908613a8e25a85390a2d136e28084da9d3f217424a88569d17116c22086f689b73a2c20f857d0b023a7c210843502ba136c14d85ab10e93a7e26f81391d2f00f403e4e8b89fa39cc2ea8e8b08420ed423f4d219a4221d2745c531083e04cc2be8a2503da39dc54b81eb01ed3a1622d844108ae1c7a741c52b092d39f614389cf8042226e088820e8a5714ac224845d124114ae39084450e810a1e14382890041125e2d285910b26226a0aec64f02b905d62c385bb050e12fc2c1415d9d0616ec74b815d06fe0dec0ba89dd055b14ac1f84175855a125c1bd837f06ae05d424a83f9087e122c487449786f6250c21f89c2855b0d5c4e78e9d02eb3a541bf895c82bb3a5c73e8e8b13ba26b4737874d088627644d686c5094e128424b815f02ba23c46fc88a504da166406282ab055a3a141258175164619ea745ce871d16273c74e895d077e27244e38b3909e226fa74ece711d37040c0994e8b8b7614ac4ba8a05077e35ec4e44e7d9d2e3a6429885d91ce616ec74584951cfa29a44e44e7d9cfa175274cc50113b93a5e730837b1d1e16aa74ac3bf07993a3e2208457124d273e4e784a09d173a1c2504e8988d61082743c43508413a161f9841e9d0739fc4f685bb0a5627ac4f484f113ce3a0629c85448a5714ac2e444298b3e10a273fce5f136939f62d784209cf30fcc20d4e7782fa2a22739c5870a622dda737c46d0841342612c8d089cdb019c09b4e69881e16aa5c6c30f1719399e12c85469ccb065453b46b195120c8435849cf892a270a451c44113851fe63fc89cf1bb2228a186c2b70619398e1ab8e61983e108272fc5910b4d39462978b769c9f376445a4e4b8c122022724c1951a71383670686209c830654408420f841e0c2a71fcd85116138f62d38591135938ee2c78591137d38e62bf83069a7334e42694e37816204ba4b8c58f12e138be1fe8e2e9c67119c20e4e31831e2b3a717c41d1c4f10d462d4e2388d6107270fc093177d387621a841c9c37010420f4e198b0a16ec140859d0b0505f60be820e9c2f0ca41834e1186d22e92707c4b118721f0a484c36906ce24220bec4bf02f9383608181f9061537160e68dc49c1310ec4da4dff81661bfa6fdc369192537e61408a890642167416b8c550581) (q (ReplayFast.packedGroup 6 0x158607e85cb0956125e17080fd08ca0dac50280fd08ca0f0a220c18f15650fde3528808878713bc408436b84f63072170c5ab05c10d86448829685c70da41e142e185c20b8c140827b10c10b8e1b58361050209ec28587db07ee20e417187f887ef0a0413d844085c70fdc171444190a20fd4171436181fa0a0413d826b092e20e41b0850b0ac211042d44361896221741f486210fde0d843e04621832a32bc0ca82c7110116a61fb84b1174a0d9c3e786210f7d15861fb84b11a56209475c881289d314e4274449784f6226c3f642e388220d9c3ea42e185c60dac4d3849705c238444ba4497822a083c00b8920886720444818aaf140d0dae07e85bb105630aa171c2e3140a03f44d38b5707d2251a171c0fd06d6125c6fc85a905c60fa44d089c3116e250c3b283f70b320314219839109f227f2171c0fd092e0fa42dd856105c516a62e58a7285c71ccc171859b0cd22d5c3ec815d127d0b8e07e85a916ae0b8c493872d0d2e20ba399c0fd1bba0b8c424449786d6125c07e89a107d234ac4a1466996ae251224bc5bb01fa15841b58669092e0fa469589448cd3125c07e8b570cd2166c39983e90fb11cce0ae83e9127d19a624b84830b0a03f463d810307d22d5c3ec8b5707d20fdc470848f1d56063c0ca829b105d125e2dd8561134a125c2cd87ed02ba267224bc4830b0a31ec08187ed11d6260c1fc848f1d56063c0ca884905ce0a5a1b5c5bb01fa15845ca83e913b2125c1b58b5712550dae1b587fa892f125c3f142e38b960b8c6de82968b53172c2398a6086d705741b54497930e057427c898487870d9c48642e1878626aa13bc4b11871057629c866881fb057407e89e10e66057407e8cc713750576170826b04f6057413b885f1bd61ff213bc2e10b0209dc70e873302ba0b84140849684ef16a4501873302ba0b8414088a304ee1f943e187f70b260fdc70742778bee09da2d4c73309620574170828104f609ac40b883d0b26228c72d885882bb0b842c0815d1c3a16a20aec15d05c20a0413d87330b5211343edc843112637643f345a985c20a04399815d1b0a22da271c195156511061358dea82bb2054451873309620b84140858102ba16a472484e3086a110422b845b0fb5057640a88a30e660b84140827b02ba212c42d8c8c902b205439982e10502376c44c84e2902b1ccc170828104f605744b289571029228e41c82e191460b8473f48a382ba0b844f6488386ae39e2327c373083d0b8617087331146280a170c7331406116c22b8441086a26a432782e115be1f6e3e786ed110604cc20e87db02060fcc6c34adf886a0654536c95d1565280e2d5873293531ccc60e89a90882214439989a90c9e30740ae8a0310b71104745885b1d0e220c1ab8e951065280e39989a9183a05744b249a98e66307466046b185a61ac24b9c2d3146125962208c8b10752266220844d0fc1193e170864f0e66331c4d645a9913225942d487ee92cb16ac6ed89a89097212c2d5495f832a0a3c2af8d3890c321d4430881092bb0d5c21048e5818a31f244cc5910b262262448c1a103620082316c8b71bb221c2271cd850f910b861708ced0e650b86316873301fa26846f082e109c62242316c7330c5a33b44724957991a36146e687c891cb1fb44728849032a3604485c441130523964c488e5020639c44c148e59b3a0a6a448c8971b161cfa316c73319da04546ce87ed1342224444b862d1137376c4244891822a0a7c496473382ba03f439989fa911b0bac50948619bb222ea399c15d0e66204241cc58114351cce0ae8a0502ba1ccc277cddb10e9138e13d82e109c613ba3a0c27b195918b6166862c8e6705745028e31147113be54482cb18aa13ba352ce4f10dd17be32985ee8cd32b3c2a382190a2d17de0ca8ab3081e0a52218c45508761d021e1cd8d12bd0bbe1b4836712150b46168829882bb0bbc0ae80fd13c10bbe0ae89e902ba0bbc6fc83c30e660bbe5ca815d05de17dc14089cd136a25941fc83bf086117de0ae8a6d07850bbe0ae8a6d172a0bba271c01b11350bbe1e182810b76158447a89cd100226d417783f90863383424743c39002229c6ec886285df218c4f581951d550ba6039813884ef3764448422790c227aa0aec15d1bf203f411382e9172a26ec4e889f710ce22c41fc849504da2c8c4f984310b361d743528b2b1329089e13b815d1bf22e5411385f705de27644e188b712ae1d921b5c4f913a90bbe25882ef06d60fe43108ddb0f910dae3fa8dd911410bbe3fd8dd91149089e6fc822713b2270c4d084950d49089e2e684b107860dac27182ef068e09443348ab502061a9411387f48d4b10dc25046699306334444b44e389c60fdc56f87490e0e18861368eb889c7260c44b8ea50e7d0f0e258836b092a376c3fa436b935a22944c4836184da1664271427782ba37e441c8857103609dc74e885c84ef215c2cc887109621a9c3528483022a286c1f9858107fa0c2c107884903f205b421b84110c42158c1b4836106d609dc2ee8669078520e60ae873384f60b8c14c42e982ba37e407e82e905c631dc399811513a226ec4588b1b0eb91cce54b80d300360a2410745f7965615cc736415d972a03f4741815d13a225b44fb8b0f137505767418b9502ba29b439985f68fbf0d9c4aa47338e663a9c3ef850714051f7e1df8d7b1bb6) (ReplayFast.packedGroup 6 0x7ac0f082d901f203641d7807b15c62b845688acd02de0c64577407b82420e7c09183df0b8a01fc03d8217046a008c54b860d00aa2852306c5e50bda196c324860d144a2b12306cb49158218345498b748c2b0f5c30a446181b20e7c02d843502020b643b8802700aa17ac32085e70be2179432d813901f207ac0f88461152e29223bdcae3144a2b9a230c5c504760e7c2c385890b162c0c20784610ef61e5c34a876e96072c0c5d9839f14b329645128a56976715dc5de4b03873e2c0c5128bb2977b0ebc5a347718272161c2c285c50b16286450484fb03d607c40948a1d0476289c3b8821f1b761dca5d9ca57160215dc5a44b618cb628945b049df8b0a16244c084fb1b7625ea42fc5090b0a16244e4885f130524ee49d8b7f16b60e940fa8a3292770e841d38b5d03ea28d23d4c7a9017226320d4c58b0b0a16240d485870faa06544c9893b13bd2ac637e81950eb526f63ce80b50f0121ae42a80b50e8d1d7e3af80b510d51c5e38b8754866b0c446be833103f20cd2486c67b0591239e128890c8fdf0b143f780d090ef005c43b464581223a42259c37f08350866138829082e3024411e81710052086412e864503310d7e01b807c833713044734011937a2ecc5de4007843e0044003862f0be21784037819b09660d7c26749bd82522ef221ec9bd0ebe10f44cd4a4d84960712524ca4d156204a45244a4d824e048c5264c1d983a300a603cc07189a049462b4c1d98a60494624431986960e8418c4bbd9832048c6074bb3824e32a233ecbb301da038464c416b8cfa05aa5dac4830231086e10d823d04b92ea62e98344974b19f40b44b9f8496378a43fc34f072d164e2c9859110fd2df600a801d07112cae00f801d05160d42591c52918551e262858b7a8cf70284068400b8016004433d46e38dc623d438c81530f111b8e37187ab02a21d52371c15f02b21b8a58dc5c304692b7e5bd81f6953314bc11a4041808206fa547c27d05311a962d2855709a119a633486a494e716dc2938a6894db0b5419f42cb859609e2486c4b1121a1342132c2650ba20d12530c0270132048c047810d10c20142512c34f0729280e04c813b0219062e108820d0316146a4e2c49f028208aa302c0270c0926ae68a82a51a990aae13a82aa9353024402949a386260cc24c3c4c10bed26160818e5c87670ecc23f497d811e058c723805092cb063c53b49579a2210b468b49418afe15c4162492b979a139c5ed49218766107a486c517031e07e411a48ed8a66304426f48e98bee082471c48a381b6228a473c5230a3d22de2988a2480df023403748938a4e0f722f4c08b0bd10b762ce85cb05ba224a1dec06507790c66273831916f9228e09e80c8913709442a5489388e616d2209c0b3082504c601f8130819b0334162488f9392251c21c89a6910312fc0d181c905060632437c1c903191cd639a845d122121866f885e690bf114442dc43b124d21661fe8401023d1fe63fc802090a30a1408f47fd8ffa240a425cb9f17862ea45d848438722272241ec37707fe107a41ccd291a76086c61a482b9a6a30b410f8cf2902f09ec14c48158142033a409c81318ae2ed40708c428193025c064481390162ef40738c809017036c06e8bc682f7107c21085730b0210046c1846702f61ffe06882c48fb71f6c40847fd91be0c4445d47f9822204ca336cc9917be34ec68a866d19bd14ae742852a8fdf0b143f3c0a50b051f6e50281fd11bd1f5e3e8844d0f9909f613e827f00411f2614187c88fab1f5c3ff844b0fd51f26142802087d312544c143c387860fa23e1cd4d1a760cbc66f474186221c2a38fccab15311c5e3a6870f892a1d22355c59d050a0b02316ce3b0b4d188625d85f78a521aaa277c5290b6e363a1f4c71711d10f0e3ed843b0fb61154387436b8ba612aa168c2e101fa0fa427787c905c210d41b584ef078603f41f4828105a21884437842106ae392a168c2d1059e25044e044ef85c20dac07e83e909de1d042fb862c89df0b8421a836b09de188440845f79bb61c7a277c5f706d613bc3f782e08bef1d041b543c385c203f42fb87d5140a0fa41e145f785c20dac3e187e70bee1fb421d87f48bef1fdc21d85f710ad1fde72f89828fcf0b841b587e710221fbe21a86208fcf0dac17087d509de1f0e16787c30fc71f8c21d84550e911f8e39f844913051f6e47384490e191f5617084350c420daa3b3c9a30ece10f44e2471791da10f438b47c3886a03f43e182cf134e1dac21e89c88f87172c547462d9b721f621b5c2e106d618b407e83e90f861f264a1844513851f0e21a87339a0a108238fc82f088a215a316c36b0e3e18b45ca880b09621fb43de87c90ff6164c672462d8e3e0dac170862d0e66226c2288ddb105d1efe3df845108aa1ba23dfc7cd08ba1baa38fc36b05c203f413d83e919121bb6376871f08a2117439a471f8dda247c22a871e8ddb10ec222891e8cd319a421d84550dd919a63f084490dd50fde72f8afd111d0f0e6788919088a25f21b5c36b0cd20f0c1fb466985c210d407e85bb0cd230aa3b2c7bf0eca1f06229843d124d1efe4c0873d088e24723b2c72b08721d1a399c3e901f91a963f587f3087a1bc22b0ca9702650b862d582e0892f160420e42e18ac22814170856106d6125c43a8e4114d919a62e184aa8c4303f42d4c5cb16b1))) (q (ReplayFast.packedGroup 6 0x112e33e844d08961bec21b87f28df7142c3ec467d88961f3428588990fd5112e225843f0fc119e63f9850b0f9d0bbe177891b06ca2542338c3b507e119ae09e81648ca3039c530445f8efe117c05980b90df5117e39d80b110810e562e98b768633127c21183950632117a321c31111c107f60fe8ea286c310742c083ff08020d82315c52914d1180e50581b903a503be05880ee8883173c22045ed8dc6337a2b0c5270a35126600f820c88b70b9414e444f8a52082411c44418b6e2992218c53504750bd662082f508aa116c4bb42f5988226cc620844f13010ac615887530e7a10dc3a342c385022142158c2b108621cda158c44d19350a962b985810585080e2e9834283df28c428641df898212ec286407b8b9a01ec6fb40e58cfa03920e9c53309bd071611d8357088106de2b080f682d306dc14d4145812605a2005c2a50452377c52640098a4e178a000cc03000207145fa400192f22fe40058ac5047e24445d08aed0012051406b80d1053e0364000414598162b144bc8bf917e208fc5768145085a30220b9c62b0bd905a61218dfc82af12ec26f41478a5208ea087c141157902861978168801330244ef8bf5021e2ff46018c0b09ce02845f88ae717fe002404781468013052c2168008828f07bc5d0414589ce0022087caed01422fc40a58c03085a2b9c004800b89ce302a004c00900160e72086c2a503810286087810d17f6074c5fc80a117e62b9c6018c0b1812139c0a38a48821f24445d08091158904360868c01021e2ffc1588948821f02845f9806115ce074c5fc80490bfe381404a801b180a051410a82f5021e30220a2cc0500c22b9c024860303b6143c0a28487181105161e3834f180504360508bf3028a0c3c0e98bf901462b9c04a801b181605cc6018c09180a139c243810d0cf219ac2a086710a1e077c5fd410d981230142438e050c86043424c815717e905ce60580a117e60184573814503a62fe402486010ca205cc2738c0282e72b9c2a0850f01422fcc0a2830f03a62fe402480a315ce006c0ef8bfb02e60be454982030a263012549c06115ce394a0efc3090429074e5498c0301422fcc57381df17422b240e981471811074e0ef8ba10096018458181d31c0d2c0e06c80d495cf302c5738bf9049a302a076c08f01da0142576c09112222e82564c09115912b9e1218ac883a700a40e94ae3869a0f12564c1dd17f9077e0ef8bfe958b2ff40f88bfe8fcf028c3f341d397fe074c5fb4ac180c6091c6fe4a9385662ffa52cc0f305ed29260318bd0838b05046044001838a19d46f98001181928566cd81c493bf2fe44bcc1e117fd25265fa813b152e2fca488c1f517fd235e29782630c9100460088b0c8edf23ec46b831111651db645888f9062223523a0c7070e821c62072ccdf1786039463e40eb81ca03ac0768c3c8dcb233c39f46d18da21b943b780b50ed91b9605880b30f711b4637586d101721b9241acbcb17b11e6605a88348eff1b6c3cc80b50efd233e6698dff0f0523360c78c149197029c08b485f912e232c18888ea90772334450831111dd1e5e25a8aec8f2b2b24603477b88c610723b8ccd701c2324239acbc51839172629785c88def0dfc60888b68d6b32042d98c7c8cdf100c24846658a660e0c6594663897e069c45b4649835608d2139c273015a0a42320c5870ad215942c2850d03ba13b231bce750cc911862c38585039a14321ccc55f051d0c6632d866e838704546e3405580aa070c2078319016a0e642c3874307372d1426743998b0a1d1a1adc8cf14490c662c2858b10aa162c22a86f6838701544ef85850b121cd44c0407b83ba0d0202ac05505d610d408082eb0b82015e0f9834680ab015403d8057063216242c3838b03ea0d2442f85850a1a07b40f181f309c22bec58a8b3f16ba05bc11f81c31c4a0e7218cc05503ea161403d885f00aa0c642c3850d03da078c0f98afb09c22d6c01885870b1217142c5840f12f21adc41d86b506ca0d6c0c98195162a2cfc4a487e1047e08ec03b81c30f2a18bc05685da8633015418c81f516b50c6603d8589081e244207cc24d047e2d5202ac07b06320e64230885f01f203642c38585127601542f2865b1be614340f081eb03e213841cd8b1f16022d24306c16f0c0b08fc0e1446181f216242c3838507ae0f241ab80d90c0a0e942308ae314ae179c2f88b4a8c0b16242c3838507ae0f2406c80550bca179c32d85f114b22d2c3bd4399863201ec07c80d9073111862c3858900aa013c1d2808916fe027c52b439996ba0e9402a8b610bc90c6603d8399063228ac50e885f0b0e161428684e103c207c45108a27047e05bc0e186370cc628cc51a893b18fd0c661cc8a1d10be01ec2c385850a1a13842c48385079228ac0f081f11442289c11f816f038618bc31b85f10cc601bc504803f063228d21ccc1eb14550c662c3858906320e8404f8a328633161c2c48c7f073228cc1a4838a81f3161c2c48027005a00cc5198a09013f0f5c1c2407b80b610d406c810103c207ac0f8807b073e0ebc07c8033013d03e65198ae1163a2d1c5bf808f047e00145c2409f881e03e451a8ae316922c0458f8055011e08fc0b7809f0bca179c3028df30c4e003c04e809b03862c841b740f981f201545108a1d02de0c6452140f98bca196c5c3407b80b610d4080846103e2) (q (ReplayFast.packedGroup 6 0x1b4e08c892c823b1d04192811d0de62b2c3698d7f0dbd302e2bf8654981319bc0104c0780b60402602c20d0a3d300e27d88a895cf2b9c5764bc7898e14825e0c53913e52bb63df8d62916b275424a89be8f7f27b44ee84951391016602c8e208f671ecc45a44538f7e1fac22986f0957700741c54a6581a6039245ec8bd07091d6e2c083548e8f13543ad47278cf60afa374c6e90e4d1cae3a3872a8b3717342cd47478a561d1a4ebca6508350b7e2948cba85970b2c57682df067e205c195417382e62aea46cc089011e30623d9c7b311b20bfc4eb4a4b8a620dd45254b6389520f8429b49bd925e26f44994b3b923e24f44878e11125d1ca6013802500011ba637487288ea717341a3403980720a723a3c75308b210fc3a347538ea6111c4d94a3d86fe0fc2302c16f000e1812501c5310cc1270663389448e4b15fc14c46e98e4a1ba40ae8722929f1d1c4d981530f45252e5ab89fa923315dc6b248ab997a2702331c3670abb10442ae84ce80f333ac5e3403d8dee0dfc29883dd007a350c3318078915305f42d3489d86ae0f4a0ddc6f706fe198c0dd8d429107265421d89ba89b7136c4a5483d8cc62f0425941b98962133c441856282d306e40b48a3d107a0e0c13e47e5827201c451b8e3308ce2d8a3eac0d31095180e4cb894f18962462240c48116c905a659d860303a615fc0b444b5915a22a445584b51139193e2c88a0285af0ffc327407b85ae01ea0b5c08f02d5115642c841c887b115421e4005849a00120f4c52903d11f463e887d4896b165425a47d78b9e39423e8c7d70fa2115c3f247718a5e1dc2397c36706ca1cba039c0730085216e42d844508a2260a5c8cb91004130060d8829c97ff0f6c09c489191220a72172c2e5151d240648085a6836f0bac0db4bfd81a6100420e4bfb85ca205a485c26117411136485844d1c11218624388609317346c4c5437186fa0dc413e4adf853a06c454741bd907a125c20e84010379116e2c58c8908b615ec56f496d86c625b25fac40117e92fe6190833e97ef09845624bf5836a068c0104823889a208a5f9c37b1d11242e485898e8e772f7c63880e719bd0b862dd82e088ab11544bd84490e75115622a843b0e8925ce190897297e3005403e418b831614725e8cd830b0506960b481a4979f16242dc83fd0b052f2e0828d86978b10745e0cd830702108222ec45d124d2ef6140832119de371a5d9c3210685033614280cc8e97016c235874a97570c841698dc497430bac5624adf82722f3c6098e96919f14bc6db413580ee04d245ec8cf083921ee1308adf1975164e2c9894690b7216c48f4643974221ec5d0864311792e864638311110906260c482128603040c18045938b26169a118c03f04612e1e014897c96ef0e245bac03f0271129624a84a4834b06946c14b6196560e225aac67b02652d165bd813881df054407742e1979e1104170471b86d21c6a591c3390bed2c8605c8db2963f14d45344b1d9d36397211cc53500ee08e2473c8e70a8d2c367348176960b05d42d248b7880a1242395c72b116d2c0e29485c68fcf0dcc20d44e98fce034225ac4b509d12bb616f81e705392b9e71d85a4959317443304ac58ba60d1a24bc4970535109e2138ca4886301dc2184abd831e28e24d5c9ab19312a4e20f8a658b020a622cdc59b0b6929862138ca281530ff40544a4983ae272a31ec34d0c7928c674f8862945317041a349018b2234fa231c46308410bd61b483d285630bd41584427884e10b42128d6c884f35bc2138d70880b10142018020917322e4480831111b9233612888cc92cf0e4439a48618f0e2184479494d812201141218e06920f241c4a6836712cd26f624a89268fa3114422687d09263215c21d8848924b174c1a048f3804e023c073804e8e5714ac49884430e55112e22587e4919f16041ff840111220a6a45bc52b0e8e249422c89b290df108c2128c9e908f081c264886e8f4f12cc2be88b68ea310fc1fc84951b6101be0378e151c5508f611e80930fc112e625c81d281c7038c5d546e5919e1b943cf80b110911bf60cf81ad00411b8637089bd016602c442346e18e7a1b8405c86fc8e9f09bc58241179196369408b40f1812e03c2086c16f000e043236ec6dd11e61e9c0a8874e8e2b1d4438a81590dbd283e053811c8d0310d43408d3f0b49280e2cc88ba863b053418e49778cfa25da328c13b0ca10436125810c8437023410d42d1899a0b42170c4cd05c118ae2db862a901716dc59147878246280a2f1c5230bc51d96233836a8c9b005432640df81be202a376c6ed0ec90cf60f98d3a863b093c18e425f867a171a035c08d04be01aa389c573190d1b7636e815302be1e1a36ec6dd0e25277e2d28557169925e612a853d0a8d0aae18882aa92ef226407e41cf839e06324a8c4650839252606882dd01ad244e25c88b69223073469748998a6a2dda428c5871781104e1fa84128557166406282aa8fe714d433047718b1228a2317c53304c235722bbca01140e14e450241998ee22f5a061c05f008a0224061400782de012410f802f00be18bc00385f10bc2176c2bb82730331085626084c504291c8623d83ef08f91c7e38f872112261cdc22389768fc3018c72a40ef818a03ba3e7c1d103ed1f3614b85750b691dfe507841a8df712bc589467d8a4e2dda0abc52502ad) (ReplayFast.packedGroup 6 0x1ff414d83610356340410b839f051a05c40f881e103ea350468e8bed04b600a40b9805282e30b9c165828d11fa23dc28b81f103ea35040b88bec86c324041b04375835628e2188c2ff059600741738375035614a4188833591be240c19a88ba86eb007417382ff05960c441b0c7fd08650d56172801d05ce0c4450089fb095e2af4268431185ca22a217fc01d03d628e2172c4fb05370074173829b0a190b8e2948648853700740f581e1053615d42bf84ec853b35fc48142978e3a1c6c391405d807601720d8c9011022240450288df12062f5445d41999b661d0a069c369120900e606b80f6803b06c401c81b10a12034c00e858b0362110414e81b30356116c32682cb0a0e0c9448087fd053204cc5a2826b02060664384876315b21bc213dc07d027106c640b81b0819f2f0c0678cd883632b7c06981b10a0209ec00e8b2f053204e42bd8c2b0a6e0f6c3ad41b1836209ec1658901064a1b7a13dc299003a2b7c00c829d035604e413d807c836306c414c427f920222ea0d8c4fb09f213d42bf857514920a72069c81715be034c28384f709fa24040d8835713f62cf450041b181a60b2c2848901036213f42838593064a162c54989fb134e0d9c5b985f883630b2c283827c81a709fc62880d3052e0dd40d8829706ae0f0a0d8c1b113f10a5e3ad829881a70b2c13f890109f21ff42ea832501a6056c1ea8ad481a713ec27c84c30032007c5498355080a034a13fc2cb04fe240419283f10a1613ec36f427f803e131c28d8bc70a5208320fec417168210420d0c8d111ea0c444534189934a33344d0417d916a279a08ec471180d00e62dd892c803b00745fd8b2f0071034e23b81750f7e35c2040c6690d02264a01cc0d30a0e13f4069803907da0b2c00e8c01007205f406981fd0a12164c1c28081064a09fc48081a10ffa19a461b82e30cd22dcc2c5829719fa1604135857503120474696821d16ae202213fc03901a6162c22041fd89ee034a0d0c9010ffa09fa069c01d1802034c0d081b314960b920d0c01d0072034c17f817d059606841b084730932142c0c783f7081624d449b88c50fa607f449c440b896a23e44fb88d517aa20121fbcacf09aa13444a18367095e265a1b0c2cb120215dc4088a071cce240a17fcc0118a20b920d0c4f9059600740698009120200e43fe84fb04fe05f44808593053a063c56788ab133d034e516801d00723004069836108e612640d088b705961db445887af11aa0bfc4e8436181a627ec57e88b085c7063c56784d51212180a069c0d3003a00e40be82e30a160a740c784d509a229dc2ab855f12de16941fb840b06d20d8453f896f15fa221a1b0c97112de165c44542e381a60d8401c82e30932063c2b043c39b220a721b0c01d007211c423982e381a614320bec46706c1034e27d817d06c213e42c9829d031e034c1e1845105c613521e1c89715fa269a0bec01d007211cc238859308ce10d414e818f01a7034c33484d4807305f4283817d0a020f0c01c89f909f206c62a28bc113ed00e61e1803902fa0b2c28584f9064a0a740c781b10cde104c32189bd138235ca209ca77133a2d5c4fe43c38d4a104c1e146a58a1605f22b0c4d514ee318a1e1c70102fb0b2c192829d034206c40be890104261ff433783c282fb05f4209c7250ac10f0e3df87db1a6109fe46988af13ea09d41e1417d853a00e40be81b3031e09fc27d89fb09aa29dc4b7427f980605f614e81b10366063c16580390b2605f43fe827f082619be3378a8e88271ecc4fd8caf134d09fe209827e82fb09fc27b817d00722c12209c5b7125909fe165829d0366164c01c81b10342240435282990ffa09ac13f841302391a9614e83f1036215842638a8e8d030d8c1b3896a8cd30d941b38952882730244a587b28787234c55f8802823b1b4c3f540d393be198c4aa403985960c9400e829d0532160413f80391cda1ff444882d70922379450787bf199231e461d81270f6d00e63408360803b205c00e850b165e00742848039053a063c0d980d30ed61f8c3528e3e81a70b2c01c829d031e06cc0698901023a19a41e18aaf0ecd04764e489a708261eda069c76d0ffa1f8c35240398072007414c837113ad00e61da801d8072205c069801d053215d408e87478b9616d208ec2cb023a034c19286ed12021ff46a646d3933e2afc46440d3965e034a13ec9010ff9034e1658435023a0c9400e829d0532063c0d081b3036215ec13f80210da6034c425874104fa1d1c3ad88cb06ae30ac26a83db15961b623adc57f0eb51d1e2c08de50922283c3ae8acb0cc61b5a314c5b70c511b7e3fe85771aa11b4e08e847c8933172c3e6411d86c20074165843508ca0a7414c8a93031e06cc13f835701a60c942d587fd03321d1a067c3a319b500765978817003a047414e829903da09fc165832503ce075c53280cf0e3e1b4a08ec479003b205c00e82cb023a141c14c826b04fe126406986de925b162c2fc449992021d043788709157e1d8a13ec32504f90476597829d0362047413d829884fb190c0cc872c84f709ec13e849918151c0628383f0823b0a740d883f1151e131c08e46df8072212a326c64d01a50476291851a803b0a740d081b1151e360c165811d04f622dc00e46d38f8626ac380401d803a1b4a08ec1b1059607b4248801d01a60b5c42580810239))))) (q (q (q (ReplayFast.packedGroup 6 0x7b40f18743022e1b946328c5d188a31640008c4f024a0aa204ac07b0a0e0b4c161815d000616742c284f908761e441568dad086a19243328743022e212c374809500820e140fb825f07b60bfc00886790dad0256169850709f20ab46d68435166a062437280950331000e28382d305860574156859d0c9213e403d862b041a000c3c481f303c6209c28f89410cf6004404a86f90f421eb43c68c6c812b0b4c15685070b4614da001c2c305a61bd43a1849105a618ac283815d0f721674324807b041a1bd438e807f03ce0ab41c2850f02360044069800312821482001cb310092252404a8b3500061b946358c61000218f462c40d385a6141c6d6862b055a10d42d183750daa1e2c3bb80b501a51c76169859d0c9207dc41381bf0a3e005406889408deb10ec03d8b6b05a6141c0ae82ad1b5a10d442586f50df2066439c46f585a60ab43ab46d585a60ab428385a30daa1bd4391871d0172034a29bc6e501a50dd648a86f915a624a2161c2d30b3a13e42e68dad0b0a11e4332874306ea19843d382c30f2229c429b462f938226f46b3453785a6167416282850a0e36b423c86490f6614da161cdad08f20b4c2ce85290f9a0b0c0fb437585a619942ce858509f21de43c8807b1b5a11e41ba811b065a18bc0f9875a8f4f0bdc20f47798a0e1dce53983f08eb7212c38b8be119c233143338c728ccb0774317c2d30ea510ee1698772839f08140e744058a6612fc0d384de872b15f43328d82859b14cc0d785870c5e21ec7018d8e855b167435042138ba62ecc10185010876084a0aec36b0ef2057423e42138eb615dc6e98a0282f7140427a853106fe0b34156817b0aee084c4a389c914021f6c1c88d3282f70dfc0ab81b502f505760ae8404859b16241ca85270599122650287db09122802259c37f0dee0ab40da8d4288bb11743d38bf509651d8e2ce85b50b861d8c20e47cd8b3a192436481388ee717341a147678f5e1d9c43342ff85fe1c8a3b3c0b913291cf61f98e328dfb1fac05c87728d43172c35046798cc61b52263c6630e19113e1ee83f083fb0d9c0fe43398502288c2fb84c702220ce437e8071089d10166d68585080913163b980b10de110163e9840482bb174c53885b714e61d9a069cdad08ca10d428584f9003a034c0ae86631b6619e44918ddb104905760ae8a5b0fd9034e6d684350a1613143dc86631b66034c20b46798cc636cc33c44c59b5a119421a850b09f2161400e873d098a1fb40ca86de8f73161439ec5d30c5117662ec882c82bb21c4422884102ba1ee2262c4d509a212bc26241718a4e19540b88ab903ed054e39e898d02a61e723c8c4e91b46034203dc281064201ea1bac7cd06e90b0e324813303ba19ec16282c3116e2dd4520419f8506067a202c5d30f222b1413083e108091f4e2dc8ac504c22d8a3e6c57d128219ec24947b385ae349c0104791864218fc16647798ba62b145d9826107c21d6a3b3c5d3158a2ecc0ee84050e86124221dc43b0ba62ecc24c875a8ec716dc2be81710e851d6e4e984048eaf1d243968cbd0e7d1d0e2ce85850e6315f42c087ee8e5f0a5c59e472792ea0da44d34725832a096440e471b886e1f7a262c4cd120e0da4262419f833e211a384c2fd14011c062c48d2708b501ce1c0807289b7208c26d46df90921b4e331882e8d4b01d46a146818b6e2c0a337c071027119a60f981ed0861195e50a825c8c9b2b3c43842a5864e0a92324c01b050607243ff4643846a38040fb463782220c2a301c85f1a9116961958342888b11145c44593840607c45d444058266101408f4561881626ea2abc40b0aae397c4dd437d86fa10822abc557003a15841cd85930b4a05dc05c89548b4b20c445f88328b271de458687908af7195c6da8c148ac30e6c1ab8e6107360da43fb45579cc60e6a262c365122d130e398873906c61c8a14bc72f052d12d627d862c839f13140e744998b1218a222ec3ff0fcd045e6f4811688b7007446d444996a62cf44fe444587462e0221dc58909dd10de1b48365123d10ce140890d0611104e2098449088a1cb2209c45d0e910b5616a8346881713d431643f79d1e0fdc499437587fa0dd45e7440597e204e2166c28106422a2462a82cc839f0a0c0e743f7888a26d21e1c5250b6e161c6c743b384c2374208ec2eb02390dd6465849286c318dc0854355933225fc1c8891a86a30ed41b541e592a601a43f5418186a206040f243118622258a19ac9b913250c4621b895a807f00fc09c42ff8db21d5c4b3874285fb210c4a342799302266c1c8891c82e30724602401d82e209e400e42e790122d4c40142e594820ecc52342cd8e4e0c2213dc3ed08ed09d622289ac8367270c21d89a0836314ac2d54171859a05c201fc03f04f505c600e82e705fe06c4480817104ea06cc0fc88d70fb506ce46f8d7d117506c62db892d02e106ae28486ec82e725b449e4171803a0b9c4808a07059600741738173120206ac0b881b3036214cc19a41ab84ea05cc480801d05ce06ac2bb8e6706ea2042171c1f91d450a6e0fc848884eb0b2c480801d05ce240a0d5c4f502e105ce00e82e705360b2c0b9801d03e20b9c0d587fd11be240c45d8275155e204417181f905f90a6e50381ab82e213d4454417382e206cc51c4171803a0b9c4808a0705ca0b2c1888901003a0b9c2bb8355064a) (q (ReplayFast.packedGroup 6 0x333a074c01d00b2035206dc0e9190a036c62e40e9850a2f3406c8c5d01d23454152c0d1002a364a145c0f319090a160738c5c84f30c14681425f8e6e056436b425d826e095e0fc8d2484370ecc6ea42039cae063c19884b704a207e454c41fb85a629c20b1c1f9002501ee03d86b08277023c1fd408982762982036c5f500ca022c2f485ff02c606440fd8257044100960128089155a17bc0364185830a385a0e1c01d0b6e01642e982d505ba099c1f28a1f0a1a167c2608dbe80f70c841698203175618b450f832d00f60c844b98bab05a6086c0e1833f024200742db80590f7e03646a78ce10a1a079c0f9813f073e33e45c38be0845f1bf43dd421b85a60c841a185c30a3615f42b88491177908561698bf88427169c2c88926841f0b6c156420d885210ca100caaf151608820f7c5a70b1e24fa063c097018d06fe1888952836b012c0328dfc836308fc5f4403f807e10820d7c0fd0421068e48087be82e314e44734167832a007440c40eb90b6223a071c3030515037e40980eb01c6037c0748bb681c703ac0718bae827721bc2134125927a10dc4874117802a2aea069c119041d033e2ce8746814b01140258bda80ff06c40214007847e001a039c72d0ec20e443a440438086016403f807309f21cac5768c71148e1b845a284f90e562bb45b2820d148e31c43708a1b0b3e192427b8c7117be009c27c8a470dc204845b28d15053e0fc42ea83c91b1202943648041186a224c044806d042217cc1008d28814b33dc39d816680e701fc0218059014a1cac0398aec814b1d0c20e871f18e204940528b5514360c9c15f40a58e3e045a03fc47f09f201fc021847f08f21d0c02e841e80ff01fc02c804308fe1d0c2ce86490a0e161423c83f105ae349c01087c90d56068c162867b14460c9a03fc05908fe167402187430a0e11e41f8870104d207da021c0430b4611fc29581cd0a1a2d942fc40438086141c395847f15da0734039cd5b148e09e463885d90ebe0e44435404380e60fc402c81dd03ae10c402184790e3e17b2021c1d703c6072403f86a5008501fe0e682d70a1a16742c281c90702360c010841d01a6068a039c05903c607740eb807308f21c7c67b8d3b00fe2d54052407f8e7631c466f87150df21b443928259098d01ce0eb81e3039201fc6c180cf00e60fc2067c05907e207246c181cd0a1a078c2c4813b07020ff42be84210b5e033c24c8c54819f06d432a884b0c5e1c5c0678c210db904ee0e6857d03ba078c0b8813b054901fe03f81af07e106d6140867b061906be0e6850d1c32072416b84cb0a1a149c20e85af0cc101fe03f83f083470a146d240d38b5e126203fc1c9039a14342ce858905ae01fc26585831a4e1f2203fc1cd0a1a12642d7876280b3000c281800308160b4c001858700b20834069850100fe05ee23e836a80ff0b4c001858700b208343d3807e81a71404169847f0e561244576407f85a6000c02c80d30a020b3427a84fd042605ec3db807f034606d426e8d4280ff0b4c27a84fd042601fc0fb8587041a107c26c825f057e19ec008405983c60162069c50108fe117427e83f080b3000c28180030a020b4c02c847d0dda31c42d585010dda11f40e681c905a61b841b584fd024a24640e184bb0a4a30141f88261035e10c202cc1cd0c5a0b4c0018059059a07340698a130425034e169800300b20b340e481dd01a60ad415c858703ae1bdc03f804309ae0e0c5e840438086350a069c2d30006249402cc1cd0a020b4c23f872b148e2b9a003c00717d1000e00183e50006016406941259ac61c5c51880b513120fa44c740d38006142c1cf82d301a60ac423d8bdf065a31c40138cdf0e7604944be81210b561b82069c00301a60b4c10a40d383ba034a0b3cab10de1034e001850b073e059c0df821b056211ec1698bdf1a760c8419681ef18e20aec013864913523a4c069421b80060b4c0df82158b120254106c5730e6106fe0b383210006142c1698b6b037e0ac423d81ef9a76029664c80a50296358a0e3c62d0aed06fe0b3800306422dac28581bf0266216404a41bf85a60cb4172811b0eb5059e169833e814b32645ef829f01ca31c4550809715850256490841c8007000c0f982d3158a0252001c2d302ce167c0e68003128213b2001c2d3012a000c0e380d1014a06fc20e86ed0b561cec3b541bf837e034416980950ba629c4052867b000611f42c4841f04be04cc1ab8b7d07b600443ba87af0c121e0a0b3c0950006059a0e3c2d31589059e1698167158906fe04a85d30ef9066600d8015037d059e133850c82770af43c84125827a04ec64c867b1985034e68a8d3b047e2f7c0fb809104ba085c55c86c910710256001872b08fe0b4c196829f01a62dec61a80950642337c045812509c2167c0e686491a2a059c10b82611a7608fc32b416785a60cb414f820d1a52071c726864704360cf20aec23f02cd0256169872b08fe02540f740d380061cac23f82d301a60496509850c822f1b9463840d385a62d9414f859f039a2eac32480d31a52083410a826109d219b2069c2d3039a34545ef829f0c7237cc2f28cdf11e631c204ac2d3039a34542cf864917561384196829f1a9a244419f8a4d0cf609841068633198608bc694400385a6173453880030b3a161427c82d30a0e0b0c0ae82ad00f60cb404a878903e6) (ReplayFast.packedGroup 6 0x14a426482070a3d0b1669b8d49065e336a14cca7914f6171a0fec4c50f7505fe32789c8823304640bf405785da015a04cc049173d015e00e850b0a02026402b85cd10ae20bc1c885b50ae607f4431843f092228c46bb41fd80ae219c42b8299197a212202bc05703f90b0e1ea83f083fb14046d681fd06ae026459e88b083fb17342da85731b5a015c45082c3116207f4285888483fb32f40fe42c380ae17346d688a1013216d42b984ff110a0e446ad843903fb106c44b405780ae2be204cc5010b9a16d42b982c5058602642cd850b03fa29c440341fd937e27cc4f3893f032a10fc0fe841b13390b0e16183570132166c28089f30c12201a161c5cd14e10a662e685b50ae6254204cc01d0b3621b202bc5cd0b6a15d414c80990b36015c161850b10510b0e04c85cd0b6a15d414c859b0586015c42082cd08721404331886480af015c16180990b361d8405a899c859b02642e685b50ae6166c166841d12f50b362e685b50aea0a642cd8099109e02d402b87448133173416680990b6a15cc20e8982859b173428580990b6a15cc162841d131e247c3a8849113110b162e684aa8133102416280b50a16140402b8098858b17342da85750532215c2858501105e32f443342c38b9a16d415ec5730839015e2e68057020106ce72f840b036610d44e18733137506ce72f801d057a06cc498888313062d4c2078176857b216c2d384f31c750aee00e88728573230446842b5894210d409c842100ce227212fc25f0e190aa605a8c928247397409188c0844f089c4f1428582820512021c59d0b46142c16d8501008616f42da40e38a520a12053c0a701c508ae2c7822a854f00a474642a5873e114a145c93d03df14040f742138426251a0f7c94709ea07ba142cb4d095a146a13cc1951a110856130821482cf059c3e3425d983e11a4235876a84930f242ab422f8f761fac1178c92846f2ba45dd8363124d08ae2ca89c883b712f426f41b58aa206d20b3c167115d06d629685b90b8e15ac2484143920627b40ac87b681db08ec58d8075040a008206dc5d50cc102663ab875c810b040c5c6406d80ee097411c405180e208da01dc92b17c500de06c871e806737b43264027999e345c0a08d1318ba036c0138d0f006600ec0768037073e0edc5e68d11011e014472281b4806f009c6878d1318ba00dc61283cb169617c40368d10806f00dc076803b004e345c0a08d1318ba344412481b5010a384c13c8b30810b00ec62e80271a1e00cc68b81411a26036c12481b50cba39140288a25010a2f32036c03b1a26345c0a080650096092473d4037806e344c0138d0f069a345c62e8cb5090e1e1c30e81db155a0f241e58363184a19445e6813305f500de62e80271a1e00cc68b8d1301b600dc65a80990246121c03680be806f03b40138d0f1a2e05046898c5d01b62c5458b8285093a0a94612822b011e024c5e68d07006e050a115c0db18ba344c68b8141004e343c142849d054a3094076822b190a317c14542a587960a9a145c03b18ba009c68780331a26345c0a0806501b62f340228dfd1c8a2cc4028422b807631746898d170282019406d809704562a72142c0ed0076344c0138d0f069a31740198d170282019415483f10792344402582491bfa39ec70986590be20db45a58b31184a09e662f82c305990926047809305c903b60138d0f1a2e345412480ed124e0e8468842499a26009c6878d1718ba103c1a680db073e0c64688406d8c2e1e1a01dc06d00762f3468880859a2e108c216828b054a345201dc06d1a2e00ec6888423050900ee02680271662009c6878d1101b602142428d190a7a00ec4a2406d810a31740138d0f0066344c06d806d179a344459882d480db0af416b403b8aa60ad2013cd1718ba009c642822b1146365c2f5803b11e62f3201dc027190a317468b822b1146384c31182b901b60924042866b093a01b41cf8d13007630941eb8e2d07e2098c15a42499a2e009c642822b18ba025c689814100ca036c54e8c27011e0b92115c42d1a21009e6898d170282019462e80db04562f34013808f057632d416284831b863a3468c824f049209e468642c59a2201b41158bcd011e3174013839f0572344c68b814100ca036c4798e8d0bca17ac3298625175a0b141e48d1907e2090c2a98d0685772f3462e8d1310c2345a115cd111a2e0bdc0798d15093e0ae4689814100ca036c02581f31a0e024c15e83fa81db108c688406d857203b468a806d045629645e6422b9a26345c0a08c5d01b60114013808f00a217942f5865b0ca6043c31281651a3234441a78a2510fe125429f83c680db03b468a83ad00da249a076c2b91a2e050462e80db093e03b45e6822b05fe0592115cc5d1a2e050415c849f01da2f3430f81f31a0e024c15d8d1081db009c0768e4704550ae662e812102520ae217fc09305ad0a961528c8485cb2f3416bc1f31a0d0b561ad805080db255c642403b827a317404b8047025200b403280db1146182c7098d970be2375c3118b4b017e02f41e483cb0812343c01d83b1070e0d2403685de859b228c64242c581b612740b281411a2d0b0e216828b0cf6321215dc2bb0096341c6f182bd8486346215dc0651a250a2e211842d0516345215cc6151849050e0a184a8856b34641218d0685532c5458b85f8850b0ed468a40db81b6))) (q (ReplayFast.packedGroup 6 0x154c32041ef83de0a9c0f883b502010a9e02d81ee8517262c19a41ef8b0a07c427d81f30c5a07bc3b542138ab21ce20f7cadb0b82171451580e70531068e2c281a2837327dc29c89f8824b27bc5e089f08183288451a84e71485016600e805881330a9c49f828b0132250c15481b90426141c0b8894481330aa415988e105ae0264140857b03de259449e40998566007441781ef127a0aa4463826f14ee2cf40c78357018201b404c81248183007441782130f1e0304572872d1cde247a16bc885003a20bc136859703de24f459e8a7f15f20d5c20683f3083e247a159c21300ae10d42e681ef0b6e06e42c282b314aa198459d42b394e6084a154c1ef127a0acc00e882e841f16ec61541b9803a20bc14581b91cee1f620dcc535042616fc2e483f1042614d40dc82dd0e5a243c10782a8837314d4487821303721194239872d110a348448f41b985ae12c444281b9086e133a0dcc26d124e16640dc42a9923e10dc15442d78a52250a159ce650fb10a9e27c8212850b0b6c03f424f88a2093a13ac80d117220aa0dfc4db037d09c6273802684a703643ea41db833e24020e7c37703b5069e1ca81a7039d067e2d5819f096a216a0cfc01d096a169c2c8885704a61fd420585ab036610d420983f70fca155c0cf8bc484a7169c2c886950ac1093e22b898e84970754614413b8ad2161c4e5405f80be04ea123c05f054d08a602f894c844b017c70f414580be0512111c05f1d19088602f8dee843b017c5df41d980be2e4a0eac05f0bb5067602f85d682f3017c73d417780be37f20b2c05f0c01058e02f85dc825f017c33a410f80be19ca071c84b01ee1daa060c8e10f1e02c414888c104d615ec46340bd820a058c73540af88ca015a04dc4e70a890266103841e810738f44ee80830a1624ba041c09b13ba02f404d89dd015e020c04c898906ae39ba057c0af13ba026e04d85aa815f02bc4c48083017b14044e840af815e02f41cf82ed09f2284c4ea89db1d021dcc4ec40bd88ca02f2057c8f1018211944e688f1015e1d32060c74d017a2734057c15f015d02f627c85a9135a27541c8874d0136229406282d6815f2734253809b8136274413a8e988137026c3a684471359026e04d827513ba0b744e6843f1359026e04d843509f2020c4ea8989013b257459e409b9202277204cc0990736277204cc4f9167a2752041c08313ba22fc4d640838a0e007404c89dd0812217404186950ff60e6c1b48a3712c102662858099003a217204cc9db125e0d9c26a818f032a1fec04d809912c22d5c07189d8813736643d24099913610c2041c9890f4a217405c817713b900b62c4858508f9003e073805f001e0e7c0bc81410252022c47985eb0c4a059424e85e70be22d2c1e489c5154e00b431a85e50186094c19881d5044a02640418d3d0aa60fc2041c1f1015d003e02f81410252022c47985eb0c4a179c2f88b4b138a17846eb8aa7005a18d4722800f017a0304006809d1ac20674041833104a63a32041c141008a020c5608220801f0504094808b11e617ac312812f02f2179c2f88b4b138a375c31385e50c962a9c0168635008a026c19881d5044a043c007821d048e395c163831e801f2c9c1108191001d043e1e6810f049602bc554822303b2348a111c22303b232e2111c0f504461cb41d68d1e815f32fc6a28c8f0446342a007c229001e02bc1b7422980be08a405f409b80be022c094802d043e094c04d828f021e02bc13883cd04530d742eb409b817e030404d828e844b050409488f30bca382c016863504520c5c06141d580be0504094808b11e617940ea802d0c6a17ec1898e8c84470acc07a881482f3017c0a0812911e600b431a8e45008a0a1411180c2825f05040948aa7005a18d4097825302f2088e127833082f3094c69e832d042e154c134412f80be0504045802d1d19000e00e800280cb057c4c740638732134a030c8370f0201a43dd405f80be169c2c886c080bf018c03280610d5a18ec363828d0d9e017c190831880cb017c3494063803a1a9a02fc6cf00c20194356869900be018c28382230d95019651b83cf0d65018618686cf00ae11bc23982cb00c22d1403286130631018618686cf059605e419080610d3629a2030c321025e015c23782cb08e610d42e98061163e0c44112406180c2017c461868a864337a456343118b0a0e3452a8237142e1a2211bc0b5046d0896030805f11861a3a0bcc30d0d9e015c23984650596018402f869d044a1a1a097c05705961194239806100be04bc34e868702f2089671b869082f3015c23782cb08e6085c190412f842e015c23782cb08e6161409782250d361a346c78b4502f1089602b847308de0b2c0978217044a0c84342422580be018c112831086432d140bc8319871a30aa188c057086a02d450b846f0b0a174c11b8ae9062105e60318dcf02f10c4635d86bf0d5e14c452a412f80c2017c4618dff025d0c36188830d0d9e007418c80651af61b0218cc6bb0d3e0c8434f83190d121a5c35c85cd0b760e34330431986321b12190c6a30d510c6602b846d00c2019430c8d7b0d6d0c4618686c30d7a0fe40308065091d0c36367801d071a16e453442ff841214a428e420788020ffc103866f00410b962c4817509010b5e2328bfd194d0ae615c886285ab1e4c471815912c50b3603b844e840f) (q (ReplayFast.packedGroup 6 0x273a002c0050056016c01485850b1207d427d81e316da2d74138843c805700ac04c8029000a07bc2c3858916da2cfc1218b5d07422d6c01781ed070a150c57d83c900de0aa2014c0050052014c0fa804501e600b2029c029000a161c2c280530a1a07d40f181ed09c201540798b6480a700141dd8044805f00142b2858500a500a600285870b0a0ee40fa805f0a1a00b400281ed03ea2bec00283b9005e00a406c81e303ea026407d806b024201842e085c516da2a7c5b48b5b0532009c56d8243008e052c01a809702de024c0a2817903aa181c1ac406b800a0ee42c3858500be14342c4827b05f500be2c38005077216140f6805f0a1a150c0f181f5027217140f7823b00c200bc529406183de2cfa017c1ef005e090c07c8b2c805f087c01780990b0e16142c4858b00de01ac1e4824903ca01840408d9880bf138400281ed03de07d40f18afb153e2da459f80270296089456d4055800a07bc5bd8afb167e009c3028a5280a7078c09d4045800a07d45b2402b83ea0012014c5870b12027a002c0050b0e16142c4856b0052015404c8087005601141c283ed0922068c0cf87be808b24ec222402b80aa16242c3802b0b0a001413d83848057014c02a8087005200140f7808d014200ac56b82af01222a34577814b048607ac566824701ba299a015c02b07da0304047804501ce0abc53140458282161c2c280990b12020424e83a3086a01142c58b8f154a090c07a805f0dfe0a5c109408f805602641d183ed01820504047849d008a03845c78243048e017c5418b01024204a46e08a568183050404781ef055e2a6c070822303de03e40f08b1081430154611408d95c205040f78b47008a2dfc5c281451c260234551842d01c20324540408d8b0a162407a8720810f01540298029010e2aac04682af1731023602a809900520e945c5408795d6038409e81ef16a22e741218091010e2e0c0158222810f07bc5a882430b0e16241c283d70186297a02ac5090009014e0028b6915b6014c1f783eb076a2d9424f858b10c616244c78b6516d2161c2c28b5d08460a2c0df80551bf5014e002805307ce308a029c5c10b0a12ac08082e4805b16142c4872116c900a62e085850b1228fc0148a1100a628ec212802d095605d2016c005005a16141f78a2b1432127c4d982d91201014e51f80291422052c00285850b121c8406c8053073e0eb451a8a33085a021c32f8d9701922832029ca110b0a162423b8a35085a02345154029800a16142c4802900a61c8451d408d946a012c0f78a27000a161c2c483ef07da0e1450c8a3302820d2c52181450cba0e740f080c080a70014016c5850b1206aa014ca2b147e03d451d8a0d00aa108c51a400f8a120262005c769016a2692002c00b076a002c2b485850b8a15ac1f284910a3600140d987bf173a13ec2bb40058ad615a4248800b07ca171428d8585000a2c1c0298b9b173205f46dd85768017001404c800b001e28ec0148a33074228d2014ca1d147607bc2c385890b8a0e141eb823b07c206a2007c5870b0a0014005850d09c202640f785870b12093c15282408017161c2c2850d0052002c007800503de13840168a2903ee1184194402d83de0784157802d15ee2b5c5888a9b01f2043a016c045012200b45668b0b15e62a440a0814503b2038433f402d812200b45688a8d02960872016c091028208745968a950486043a014c00f000a07bc2c3858516d22c245a88aeb0a1a07842708b290c1a37cc2f288f3150d003e50c8a3f001e05042c385850a1a13840028a1d03de00a4513400b8016001450e8a2f03de289c15384e1143204fc0078029844a2882007c1e11455002e04683b5001e023415384e10052308c24e800b01ee00b2005c1ef0b820d142b2856d03c20b2417980d90292002c04886450bca17ac6f986250c1a2ca45688b19029a0282005c1ef16862b5c588800b153500a62c2808d0b1211f404c800f00520234153800503de15b406c842901ea07dc0e580d316ba0e8c5b88b47170a2b8409f822881a717040f783410b0a00142c385690ada16242e2856b06ae0e1408b83d70272146c11d84911202034c13a829d05cd003e04680050b0e16241da809916020e8c57f838507ae293c5358b09001e2b32157c5850b1203d423e408d854e13ec0464053873e13840f78a3b169e2e241d7802901222e04029834b0bca196c1cb408d854e138400281ef0b0e162404c824f011a28ec120cb4f17120e8c5c0838507ae29745b2860503c22c92046c099000a07bc2c38589054a289c5178a350482012c1d08a33070a0f5c1e48a09005e023410f82af027e2862152c09903de161c2c285890b8a0e9c1d28b7f16920e141eb83c90476295c10f836101b20a92127ca1d16020e9458341a98132162412781a8854f0a9c2e085870b0a14341da84aa854f161c2c2858905ae0fc41d78671054e28cc51d828b089a1c9a153c3f10ad619c42c28005075e0a9c1cf849105660c4404880530bca196c0e3830c862307bc2c28b4f16a206cc3df430d971e2e6c5c28b9d0696144216bc5870b0a0f7c28642a7854e28cc01a8a1c856715a42e2851a829303640f780f5141a29d45378a7d0292298a002c1eb1456075c01381ef167e02445b685870ad215942c28a4916ba0e7c00242a996b60f5c52942a7805600a457f41ef83de) (ReplayFast.packedGroup 6 0xd7c03e8023002a0b4c0e18059158a036416e804519c605ac5f14015827201ac06483d900fa006400a801706be00741b5813300262a5c0db8593014e05ec071884b0a160cac08a85010b5a0a2404f84ad0eba09ec26740138ba602bc00984fd01820b243b2833d027212ac099843501f238b442c841e83c30b240efce770355004e3b2833f015e0acc0098341015e04e43b28b7b026619ec0714013815e0bac159833f003a077c19d841f0ba615cc2bc81a90afa02bc09c866102660f6442c81f103c22ea427683050552143400981bf03fb071c3cb822883bf0b4c17581e1015e0d5c0ef85a109ea0b240e285d3015e12ac20c801d025238b409c81fd12be06aa0efc5d3067e0cd405784ab03be0d1426c80c8868b15fc4e541df815e10641ab833f013e077c26b81bf06872d4c1644341803a0cea19fc3af08c50cf600e80af05660cee0d580b103dd0cd62dd832b02b50c860818082863f0dec51e431b83521072170c21f092a088a12ac01d05c2095473b82628633095427e805505910c5e0ed83d2862306a40d2430d967a0aa204cc3a901310bf61d5809885f70e3c04c42f387460262173c3a501310b961d3809885ab0e8404c42af888e026214bc39101310a3e21f80988513120c203411b8906046a08fc483023d020e2498082822b045404141bd8806020a0c2c5b90105034604780d0807f06f401f4183830606120bec5bb02f9062e293818a830b07240c2427b899a0a5a06dc53309fa036a095ccb704fd021609580851b4d02ce05982cf056509961ab8a510131093e71982b2849300740d5420d989602620edc365013106d666d85b319cd003e1b3800e833709bc136820c803f066c00f80fb018201d411d401f803e14bc28e419b803e14bc6db81b5003e076c27e819b05520b24257818f053a134a0edc0fb0182063c00e81b5003e0c3c0df84fd03b609240818115010608742c6822884930c2c135811884370a2431b41db8592086c60b81da836b007c2dd81b5166e155406941b58a1206d427e82c8836b02640da8083003e03ec0608249037e066c154830f095e1334267836704ca263a124c0fb061e03045ab81db849e263a00fc209037e03ec18780c10a12026400f84fd059212c41248b4d0435007e07d850901320824182830f026a00740da8083018213f400f82c904ca218c4c781db06ce324a132c2c91b42093e4758da703a9092610482d684370abc1998248838b2d4c0df4119851e06aa076cacf0591030613285d10a5e086c0504075843e13f40df82c9003e03b425880750132030421f84a081db274c13d4075803e03b4523807481db10d4251825c81832d34127407584f6088c04182d5037d007e27e81bf05920b5c0da802b0b7614bc13d81c500ea341406082e50036007c08c80ec85cb360c20d84350942087a0e2c5bb0a5e0f7406081c485af28dc16b41138226020a170cb4d01310b5e27e81bf059208a402a8b5285ab0fe4245822885a313d416442cd9cee0b220edc1db0f510b260ed89fa8123076c04841fd83b607f2071c1db01c50ace0ed876a82ff076c0bf42af83b60b520b3c1db02cd08be0ed822e8287076c0a142a983b62802153c1db0e110a960ed8488853b076c393415383b6054a14cc1db0f690a2e0ed82fc84f7076c3df427783b6253a13ac1db0d9909c60ed885484c7076c3ee425583b620da127c1db12b509260ed88e2848f076c40f424183b61faa11dc1db120508e60ed8a068453076c4ba422583b6237a111c1db1391087e0ed89ec843b076c4d3421383b61f2a108c1db11b908360ed8878840b076c46441fb83b61e120f7c1db0f6d07960ed878083b3076c3d141d583b61e720e5c1db05a239cc4fd41bf83b628120dcc099087e129a080c159094a38bc041404583b600740d582610366269c08089fb032a0114756876a808b01141b581db003a06ac13081b3020227ec0ca8045134e11c455b80988367076c408404583b6099c2bb84f5008904060ed826709ea15da022c1db003a098413381ab134e15dc4fd81b3016a1dac17581010cc60112080c1db016a1dac21a840f0202016c30487d08367076c4fd8261192e13ec04c87d106ce065420a41ab83b621d2092c1b9024901de29a80770862098c22741a987fa020a0d3c5bb0502027a0a4ca410105034621885350b7608e41028bc50292034406082cc82930dcc0a441a58922020a0d1c2551345067e1b18098830f061c2de81f514e1061e13085bd063639641a2406b830e274c04185d303f62fdc176890100d628dc4ba8e9b140a361c1fc89c8830f2fdc485817b86a20bb40bd4181887202620bec5b704222cca0bacb95010500fe2108497083a00fc45e8371034905261c087f8828b0814440413f850216ec0d3833a827b1b6459e86da800b00145b0413b800a0602094c0050d01043e002862881f700143eb40f9800a0b8207bc0050cf903d6002897681c3001422040dd800a2caa069c0051b11034600284a8819300146c740c3800a061a060c0050a9d028600285c6813f00142c1409190ea09bc46f408f86f20ed4210408d81a2100420f40878e360262040c0051c36116a035c00509dd018622c809880bf07342cf8281041901561b2800e80a71cf413b404589f60262017c367013100b629284b28057001444c40298976304425e84bf0706)))) (q (q (ReplayFast.packedGroup 6 0xa41248035048200c41024035849200d411c800f016a094a01ac01d035600d400782d3015203ac014817c81d7003c054803501d60bac23d82b118ae054c6d9827681d7007401a800f05d61b92054c0350306003a01ac2391426003e00780eb05760404054800f01d60a6446080350421044e6f682c881f703ec16441119bea0426017855c81d708ec054821d01d609240f78cf50449040e12d8155066d03ae05481ef003a003c01a80eb059203f60d58279036503ae00e821d0a0602fe11181ab01d62c82054c109047602fc10e822901fa008c112801d0356024472b818f0206094405481bf0d0607e4180813281533654164853309ea02a411a41038046089400e81ab1cae063c09c813300ce01c40818e6b022206fc2c681131b2a0b242998a0b09be0d5c2a3851307a104460fc81e905ea0b22084ca37020302fc11d80fd9afe06ca010ca370592008407dc1950365008672b8021044902fe00782388043072c010400f801e02fc10e821f0a1213f46fa855d059102fe10e800f003a02fc13883f5082214240c040bf89fa0b2400780bf1b32395c0f7818f032a06cc0998257119d02fe27e82c9001e03ec0f080fd017e084a07ec4fd0592173c09481c4817f13f405f40fb801e00746cc806303f60654011822e817f1824164403189fa0442007c21d09fa003c164400d9bae38d44608e5700620974159826f0812048420e8bf3017e0fcc164800d0212361c6f581ff1cd502ce14b8098810b0c5417c808481530b8c1544085877a123a02fc4a7094a017a03ac4d1119a152a014c029003e03f202fc1a91c39014e1338238804700d407d8053047601d400e821f0256087411d801f03de0214059802280a7086c01ac2ff00a605fc01a40538502017a01ac127037e09fc00e8223003e08ec0f78035059206ac57a82b300a6040410f405f806a007c164823b03de049c11c81bf053e02a40fc85171d46071c29d81cd00be0c3c198833304b605440a7812f025a0aca054c01f047607bc185830701520c3c199819b028504b616c8026824f08e401a81bf0592049c1548b3d02e214d414e4127803a00d4164801f035608740118c9309f600ba01ac249006a102427e8126806b007c0f784fd0c4206fc096821d04720a7c05c8ae51962366413982190abe156c0c7803506ae12e411d82750552071c59c84eb12f20d34125412d851a04ae095821c824f087400e81ab0c4208e40df801f03de08ec299828d024e0a040a2813f072a0aa475181f9060e04b4187821f0666066e71981510565049e095801f035607bc10e827f04da088c31081bf03360b1c19d818f03760acc11481cf03fa0fe41df84ad1b0e074c0938a44839f16ec0d488511c661752095c01f035604ac0f7418d8526063c281826502ad060e175815c8047008c10e417584da09fa09acab3037d04566a382f31a91030e06181f682232bc416440c98eca0572014c1e10a4a00862dd8029019205d4010821d0266040c08a4029805204d411d80519afe08e2014c4fd03c1008609985bb003e0784028818f039e00a426f83830222082c07e80c9037e008414384fd09ea0aa40e3818305360632014c57f0051014600e85bb04020324099810302ea0b84246886300a209c2100c1e109fa04d40d5823b04720b1c13f8281040109ae0ca8248823306ac0ca811884a7223415941e1803a0782100c259040107860f0813484170084104c20b0a39072e2e1801f0a4e072a09ac01f036504561708ab480a3040c7388114803f007c0358051026a06fc19c8328826b04cc08a822307f2040c6c38a37045101460998115026a070c1648051060e09ac140817f1cfa0bfc0df4051803e04cc08a81c3059207e410481bf09620f8402841b78ac604d61fc82228107076c11440518a3208a200fc1b7026a0144114801f03860b244c381bf010606a46ca821c836f014410f8253036e06fa0fec22302fe352a0dbc229077e35ec1114135803e261c08a8051045206fc17085fd0445014609a8103036e087c7388222803f07f408a801f04720144133c1c70a89007e00f83090b02020a0fec1fd037e094e028821b803e23a2028c2390412086c294854b04a2014459141fd8552070c16481fd045214d41f18171047107f628781c3077e0b5c28782c9055212bc0e38514838705d427e8621037e28dc27a81fd055106de08a813482d706046d9416789ee0c320aec01502ba0b4c13f801d002a05ac0d5415d958a007400a81ab002a09840ae801315f2004c460829509ea0b240b38a5b1756084a0cdcaf904fd05f60cd829082d7004c57c415d82ba0054133816b0786071a0b5c16b03e2140c0f984d902f72f8c6ab82f31abd05ae75780c882bb0054130801d055206ac1648e65036503e613d84c2802b140428580af05da004c00a8b4507c20e14071cc6b00332ec41798c6c802b142c17680130ba60cb400a8c6b18e629c46278c6d0282012c1798bb11c5207cc0f681e30002319462c815d004d005628580af022e0bb40098a7b065a127417b861518e6313c5d8800101160504394805904a62e92009c0150026006400b801d0dc9006600c8015003a008a053c02f1b3d01f60178608804706ac05c81ee8033004c10e401788e6015a00ac06b02660054081856702b6390c215817c802b04e4035812100260cb424e80c907b2) (q (ReplayFast.packedGroup 6 0x6ac01682b308ce20f40148228805b00340d5800300460894010833b118100a6004800f00aa0fcc0d48bcb017a06fa010c00d0012070c51b8229044a003c004800d02d206ac56e88ed06ae00a200fc00d0012000c007849d003e28dc11480db0446061424a82b4803f00340048003001e007c1bd8405047607bc1ca8e270835007e001849d0446050c0dc400d80ce06cc00484fd00a10026001800f04460034004821f0286017a004c0090a1200340f780030592007c114827500ce003c11c80210366008c00e8225035602441488e5700aa014c05b80ad03260fcc0d483130206021467f4021801a085c018400d83c2003c004800d043e00740d582250592395c02d806b0ef50036033822311fe0034007822300120974252831a801b0784001802104fa08940338313062a007c114800f04ea00240af816105660974167831b035600340bc402183c2019c1648225003e08a424e800f044609d4004802105660974711803f063600b40d5809105c217f46d4816d06620ccc25b8119020e08f2010cdab00cd00260198021008a0b8400482c9099e088c10f828f085d00ce00f808305910086019800f004200d4187815b0ee100d601080e1036606fc124801f059208a40ed84e28067008427b8021003a00cc00f8319061a0b22019c0330042019c00f82c90452076c031820300b500ce112801d03560b340018023003e0084164826303b6059a010c0030042008c0f081b3006300f40334021803a003c0d5802100d20acc00f80090592088c11482af03b60262010c01f00ce0b2400781ef04e609d411482250472076c72b805300aa068c0818193032e0c540d483bd0799007e0078223011e008410f828f003e000c0f78c5b04750086124802107da007c01882390006008c0338217006607bc081822307f200d45bc8224806b05341648ded03260fe413a8225020a33fc1898035091e0f043f040338006008c03381ef00a60892010c031001e00740d58003003e008c0d4822500aa07ba00fc0210491002600f8031146e00cc284800880670a9c27b8009800600cc01882c90baa04a40df82230452087c58780088067003c00f81e100d201d43bd82a70592107c1ab822305f60a2c001823b05660924019804b09ee08e472b8193032e230405581630cee2c745a985450626150203ac01f006201d451b800f0062007c1648229040e076c0e240758592003c00f803100d7118c1038357038901a62338455026500ce00f81e10449007e00f850909ee0a9a00fc003003e008c033801d035607bc11282c90096088c11c81a300a60c5401984fb05f600d2033c00304750156007826f052202c4127401f8592000c00f81b3007a007473b8246807b0074164803d1cee079201ec2c901fa08e2019c04b05520e4c019401f803e0b24114805b00aa00f202dc1b304d60b2201ec2c9026a178c31882a8803f00c400f803d049207bc001823b00a7048c199403d8006003c047804b003a06ac00f823b04460a9c0f782fb09ee00d61898315059208e4019cded0326065c08182730441007e00180230449002600781a91a0a107a001c00f0192088c004800305c200d410f40098446003c00182e1043e1284221874b0565000e007800303520252001c01f001e000c00481bf00660d5c1bf83428067052400740038066000c00f84f500a500ce00781a9083e0d5c00f803306fe0b245a9805a8067003c0d4841f06ae08a4014c3d300ce04e2001c01f05a2000c11481db07a613540338b53031e0b7c0df4003830a007c00787f3001200740d58003001e06a40df84b11a72063c1308b1b03f208941908e6a8007000c00f801d001e00cc0d58069130e0c440df800f02fe00a448982c9096205d40db4029837e00a40c780ed007a003a034c0690066261c00f4069837e088c114804505c217f2022c311001d00ce00e801f00660b2402281ab0366376c02dc009037d011601982c900520112029c2c9008b007c11481b303de01a427d83168007007c2cf8003042a01ea01ac28f094100b6235837d1b05000e016800307e213ec00f403389ea007a001c01f09ea003c04782d30066000c23f872b16cd00ce00f80310012007413081ab059200cc0c7860f03f229b418784b7044900c616481b3003a077a016c4f7003f007c06081b3005a13f400f402d803a0b241548e650355007e029801f0a12007400f8503005a098411c822303560aa416484af045629dc0c780750d0608940fc84e51cd60fcc1fc8320805b00d40d5401f805a149400f402d801e00b42db8ac8805b00c4007802d0a1900c60078031008a1d9401883f0808b05741f8403189fa0b2415484af0182095200fc5230a19003e124801f03de088c10e800f01722a1410f400f80620a34007821d04461a5c159811d017d00c600f800f002607540ec835102d5007e022801f044a011451b8add00620114007801f04c202a403582eb00b6209c32140a9808a003c130868303f23a6c735406b85661d3c10e4031808a00c42a1800f00d60fc2022c00f006a02a41e1815d174209440228549006102a601a8029015213d40188543038e0a92054c0eb04de02a401a8121001e0cb410f821d031a37d43a780bb01f61284253818f028218d40ab835705f903ee72b80eb80520892054c503006b03ec0894031801e08e406080a901d6) (ReplayFast.packedGroup 6 0x21414b806d0136021400f802c80db026c01a809500da15cc0678069095e133c1ab802f0836020a067c09b0042019a04dc0c1013502ee6af80571aa5026e05d802101b60b143e180cf001201640f189bf0136009a05dc0bb01b61f0c0708bfd00121c7a070c021058a039403940db84a2152c067c0cf001e00844ff802d138e0a3c068c2971ab5033e04a806d0ae610740078021019e0074434803513e226fc4cc8181005e3554650838507ae04e43d840cf812a01b42b78021006a003c00e80cf01a2036c14b8355136e214c6ec86fb0fe2034c4ac40db801e033c6ad89c703022692068c89f112a0a5c0c08d5a819f025415e806c819b0604147898e8177017407f40b981722cf405d40b1892a00b2011c0b1005e02ea002c0050045000e107800281930ab400140c3819e000a060c005065102fe00281a0817b001441d40bb800a1db205cc0050edd02de00287408163001442f40af9016000a056c0050dc502ae5ac8002815311d4001409d88de000a04cc4730005025e2d88002812b172c00140918b5a000a047c59d000502362348002810b00144774083800a23aa040c005064d01ee002832280f300143884075800a1c62038c5b3000501b62da800280d7001443e4069800a23e2033c00511f501962d7800280c711b4001406188ca000a02fc00504d10146028879a80bb0bc4001405b80a21b5a02cc28f0059015e092802f0311014e0f180268087000c21a85b3036a01e41798cd8805b000c283801d10c600d44f08ded005a015c1ab803513c227ac43186091002063c02180710a9609440a3805a8087015c1ab803513c2218c016805300b21824400838906a6010c46885f700b72d4c4f440438006014c0168057006a218c4f0805910ee360c7368357000a000c3aa8043136a23d415582fd114e08b4142405986ae13540c781951002034403688d080af00144f588f500ae35fc4004057800600d44f0802d09f2279c4b2807707e1014e01a898f13c200bc00184f9167a279a016c8630f5600b402880b9192e06044da402d8f5600b400184f913ce1404001846d013a2782016c00500a61b8c016805700b2279c00180b115ea0ae445385bb09e20a1202cc043094d015e00184f90ec1010e0218749051e1d52021c2af008500b600286e309c2015c0168073052e010e03089b4805b001402986e300ae000c21a831119d200b402182af15ea228202bc057052e129c4da4057836a000a029c00300a61bfc02a815110ae00844368045055e0a5c0da4055800a2082029c00309f2000c029850110cd014e001800510da208402a815910c6014c00184af08da15cc3bf4055895e0154431800308da133c1ab841b0ae6014e178805280ab000c42b850b0371014e350800280a300144c1803f00a2263a01fc003007e260c2858003003a212444b80530a020bc44ca84f9133a0a5c6ec87ed00aa08344aa4055800600142e5802b064a180a029c00511d61cfc15780ee807f0014001801d00a60b7416d88eb109200fc39f4053931e260c00280518006142c1478c5b11d500fe0a880b1189d005e16d8002800b000c17680030a16001200ac9b5022226ea009c9e7022227ca002c015007e00bc0098005002e007401a8767150a26ea01fc0030b9a29c400287ed00a20084002899d1cca00fa00ac005002a260c0018015000a008402b843501662672028c501132900560098003007e015c21a8ca10006140400b81110f5d004e001850100060054002898f0026015c21a816b082e00bc4d740138026005c01f8005131e02e43d5404f805e2cf2025c02f082d00f601786ea802f013c0228017002a0fc200bc0030a16000c01e80030b9a005c07a85a5000617341a3804b14e6005c0d780f505d216740f381dd019a014408f813280a306940de8b90809f2234001803d0a0a000a025c0030b9a061c069403f807e007401a8866802b0054001403d800a00f402b4015802e005201fc03f008b142c001403f8006007401f86ff002e218c088801d000a212201fc003000a015c06c803d82ba11e2019c5bf05422dec17b844e800b000c1768033000a185400185cd14e2000c019805708da0bdc05282a10832001423482cb015e102421a832d001e0b0c18f83f119aa0f24074884b0dfe16b4040803d00f2313c35a8cdb1996306466e8729012e042c1b0834f0bca06440ce403d909600f45d88ba701e22ee201ec72911b2013c2f285e70ca617c401e8c6d000231bc1518bad0236311201ec6671696303c6188c3302362eb201ac501000500ce0018057006607cc2d987528067000c02b85b308da0524046884b000602bc02b846d086a00b42508754800b000c2e680570b66141c23480af000a0fc407a85a4800b000c02b800508da0162002c0050af2107a002c00300ae11a4236800514d216cc02e82a0800b000c27c80570b5a16cc2df841908d211b402c805d000a00cc09c8bff04610016001805708da16fc02c84d909f216b42d9841908d20b2c2e68081035a08cc31587f30c7e001409b8303027500ce06187ce80631534161402d8e1e1d52014c029005a2f9c1728d6c805b0b541798bea805335ac5f282e71ad1008e475806504bd008627c8002803f0a3c6ad400f8a0e000a006c00308ca002600185cb0955000e00f821f003a0024010800d0006003c01181ef044a))) (q (ReplayFast.packedGroup 6 0x1e02e80008007005c000c00f000e000c00a80350002004c04e80c90036026400e8011003202d40098435003a157420883f51099006600d80030026005404e80350192000400e8099002210d42ae875c802303e4017819f0f31001e0098015013a000c01a80c900020e1401c801a800300740098015013a026400180c9004200d400d8011003e00cc1e48007004a075c0ee8c7518ca3164013824300020064016806e80671be4027845e804f004c04e83d701c5009600f80070022009402f81f6804b007c003801d0026005404c8003019200440478649006a027402086e501c5001e00e8013002a026400180c9013a2dec0f981ed03c6009c3728006803f005400f80150036004c04a809d004a00bc0878357002a00d40108013013a04940bd4025802200d4010801d004a27fc4fc880f1bce21ca016c021006600d40168807167a2012016c015006a0084009809d14b626ec4f9802d00d100ce00a8013013a007402a886d0f7a215c016c259052e34da012c0110036005401080130132027400e802d004a2f8c6af8c7500e602d4073805518361ef2016c015012a03dc008818a804b00d4010803a8023005404a8011004a19a40194025802a0084057801b006a004c04e8025005a00ee22481248023006c0018015006a03240098099013a00743728011070a00e66358025805e05ca008c003002a03240098099003a1b9400d8021013a0f2400c8c6d18d601cc17b8bb10c2a31cc425800118de19ec1a78011004a311200cc01d0026026400180c9006a027401786f900322dec0f981ed03c6001c01340338542034a016c0030192004c04e809516de355c06983848037000c00a80c9003a212400d8003002a00840648013013a260c4ce8297015e06246af4023807e1e7a00dc003002a032401a8021132a1fb4732899c802b008400a400780060a7c6328001000e316200ac013002a02a400d8065045a003c01182c30141008e0078013002a02a41f883c90036013401a806500c6010c07188f30bca179c32985f11696008c05d8d530a1e2b8c6ac4023845a0bcc0118c2e8037006c0f6801b03ae079c5e98003004e08fc5f0829f1786024c0a0803b025d006e001800f00260054054829f003607cc1508bc917c22f8c03281dd004e01240b7824d038239345e1814102ee022c5d383f100470f64050401b8006004c00a80d9053e006c5f18d3d1ace33ec0798c9d18ea031c3088dcb0362014a00dc03500060a7c00d8be103ee2f4c1218023056e2f0c5eb809302820294197816509360c72011c00f0026005403180a901b22ee40118bd900ae143c0018bd902960a7c5ed83f1069610b41e480cb0c163a841e28bdc8047052c0238003053e0e145ed842d0196384c12283d7174d006e00a801301e6000c04781e312821c4c15f81a701010056022800f000600cc00a84cd003a01fa00ac035008a27cc001801d13760a5c5af807e8007003c0098091000600f40548021005a0cd40318a97006a006c01c883f0146045c04f8da3144601ec00a80230171006e02f8003003600b402c80d68037008400180d70036074202cc01d006a06640fb403d81aa000a016c003002603cc06a4003806a000c0228059007a00b40af8013086a129a01ec045002600f44dd84350e92018c0848982807b01ac001804500c2004c21a829700da018c3ae87071bb21bcc007803d14ee02cc0c7835700ee02b466d406d808a004c21a806d1162029c44b406d80060114030805900d600b403689951bb21fb40dc81590f3e003c009843514ee02cc0c783f106ae01da036c003008a018414b8021002610d40078d9f06ae0fc40608d490176019407b802280d7011402c8003002610d400e8867103601ac37f80630dbd01ae016801d02be239442b4061808a01840108013086a27cc3b08063133a029c4df406180b2008400188b300c226fa033c02f17750186016815f11c901660428013086a016403480750152018c053808280b301ac010801d018a004c03380550d2e020c0468297192900f6009808d07e1000e009809900c2007400186e5007a0304634403d803a004c04c806100061b9404e8c3f007a31b4639884b085a1bfc57c8704807b2dec00081ed03e6078c62c8c65021a009a001c013013a007c19a8061007a00d41c2801d013202444258bff0dfe000c05b870b01ba0e2c4c28130807b00d40108013013a007c19a806101320254425803d01a603e402c403d8026026400f884b006a003c01e875900f235fc377403d8026026400e801f10961bfc030809d007a1b9c03e8702807b007c42580210026026400e86ff00c2027402c8dd9007901660098099013a20d40398d52803f004c04c809d1689005608a8bd68027011400f80c3002a0164009800f138d005600a806d0026003c04d8d5a802b004c0078021081200546fa8d5b13fe026e14b89c6802b004c010801f0186003c4f289b1052e03346ad4013803e030c01a80210136004c04d8035003e030c0168df501a2005204dc01f0186003c05583f10b86023c036809b178a0724141802705820c445cb80810162082474089c28137007c061898f01360a3c4c1409b80da356c14b898280db00844ce8021137e007c061800f01560fc42e1808f178a072414182c10622020405882091ac6359c1478226803f026c01080670136) (q (ReplayFast.packedGroup 4 0x2672001c0b50f82012a000c009006a000c00c8013002e01140078001001a186c002800b115a2254257802f1626379c44480d30f89002e00d8005001a0054008800f008a00d400c800b13f23764033800900a210c43f4400b8012006400d8005001a003c02280350016264411b89688017002400c800f008a0014177800d000e2694005841680370014007801e800b003400a8011001e011400c80050012006401a89951d66008a002c0090006001c02780830036263c6bf84a702be0014375843107e1006e004801b1bb2225a006c045003200343e0804f004700d4003875c803f001c3b4400d801200d44ca8e65001200d44ca801500220114003801b006e112c00684310e5d006e00480230fda10c40438b3c803300240228007006a1bfc43388490f821b4a006c05b00130114009841d07fe108401a800d002e006400480f516ed006600c80098026002200cc013083a100418d8bb5000e004c0018bfd0002037c21083570042003c01a800d002e0fc40158c47027a2e8c39a82e70f290036001804500260064006849d0062005c19a80a08033003403d841b0352000401480bd051e12545f78d7505e635da006c019001a02fa00cc00d136a004c03d800717fa0222000c1f50001005e04b8000802b07ac000401380e20002008c1f10001) (ReplayFast.packedGroup 0 0x11400e80350042000c00080048007001c00c800113e6000c3b040058012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23175 : (runProg 6 (evenMask 217) (s23175,get4 s23175 0) p23175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h80 h84 h94 h103 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s23175 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5297 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1047,(R (R Z5868 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u121 Z2119 121),(R Z6892 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3388⟩,⟨⟨(R Z298 u69 69),Z5446,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1274 121),(R Z6138 u74 74),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2294,(R Z7198 u80 80),Z2294,Z2294⟩,Z3866⟩,⟨⟨(R (R Z598 u74 74) u80 80),Z5650,(R (R Z598 u74 74) u80 80),(R (R Z598 u74 74) u80 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6374 u99 99),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7538 u119 119),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4800⟩,⟨⟨(R u65 Z847 65),(R Z5759 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,Z6614,Z1756,Z1756⟩,(R u121 Z2963 121),Z4950⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5351 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5978,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6942 u80 80),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3470⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,Z6200,Z1352,Z1352⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z7259 u101 101),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4291⟩,⟨⟨Z652,(R Z5673 u107 107),Z652,Z652⟩,⟨Z1580,(R Z6424 u99 99),Z1580,Z1580⟩,⟨(R (R Z2771 u101 101) u119 119),(R (R Z7620 u101 101) u111 111),(R (R Z2771 u101 101) u119 119),(R (R Z2771 u101 101) u119 119)⟩,Z4842⟩,⟨⟨(R u84 Z892 84),(R (R Z5785 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1820,(R Z6713 u74 74),Z1820,Z1820⟩,(R (R Z3069 u107 107) u127 127),(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5377,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R Z6020 u111 111),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,(R (R Z7047 u74 74) u101 101),Z2248,Z2248⟩,Z3524⟩,⟨⟨Z466,Z5517,Z466,Z466⟩,⟨Z1389,(R Z6266 u99 99),Z1389,Z1389⟩,⟨(R u121 Z2544 121),(R (R Z7356 u28 28) u101 101),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R u7 Z714 7),Z5703,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1654 u94 94),(R Z6496 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2851 u39 39) u63 63),(R Z7704 u119 119),(R (R Z2851 u39 39) u63 63),(R (R Z2851 u39 39) u63 63)⟩,(R Z4869 u107 107)⟩,⟨⟨(R Z938 u20 20),(R Z5812 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,(R Z6773 u101 101),Z1888,Z1888⟩,(R u126 Z3200 126),Z5214⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5401,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1219 84),(R Z6100 u119 119),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2266,(R (R Z7108 u28 28) u74 74),Z2266,Z2266⟩,Z3649⟩,⟨⟨Z551,(R (R Z5597 u63 63) u127 127),Z551,Z551⟩,⟨Z1432,(R Z6318 u80 80),Z1432,Z1432⟩,⟨Z2613,(R (R (R Z7450 u28 28) u80 80) u111 111),Z2613,Z2613⟩,Z4749⟩,⟨⟨Z778,(R (R Z5731 u63 63) u127 127),Z778,Z778⟩,⟨Z1720,(R (R Z6546 u28 28) u101 101),Z1720,Z1720⟩,⟨(R u57 Z2947 57),(R (R (R Z7756 u28 28) u101 101) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4897 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5842 u63 63) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z6845 u28 28) u111 111),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3325,(R Z5268 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5308,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1058,Z5954,Z1058,Z1058⟩,⟨Z2136,(R (R Z6898 u74 74) u111 111),Z2136,Z2136⟩,Z3422⟩,⟨⟨(R u7 Z335 7),Z5461,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R (R Z6168 u74 74) u119 119),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2313,(R Z7226 u119 119),Z2313,Z2313⟩,Z4019⟩,⟨⟨Z618,Z5659,Z618,Z618⟩,⟨(R Z1496 u94 94),(R Z6390 u111 111),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7582 u101 101),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z4824⟩,⟨⟨(R u65 Z854 65),(R (R Z5767 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R Z6638 u99 99),Z1761,Z1761⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5358,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,Z5988,Z1103,Z1103⟩,⟨Z2200,(R Z6976 u101 101),Z2200,Z2200⟩,Z3491⟩,⟨⟨(R u65 Z431 65),Z5494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1360,(R Z6212 u101 101),Z1360,Z1360⟩,⟨(R u104 Z2497 104),(R (R Z7297 u28 28) u80 80),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z4391⟩,⟨⟨Z663,Z5681,Z663,Z663⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z6438 u111 111),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u126 Z2807 126),(R Z7648 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4846⟩,⟨⟨Z899,(R Z5792 u107 107),Z899,Z899⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),(R Z6725 u101 101),(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5040⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5381 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z6038,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2252,(R (R Z7061 u74 74) u99 99),Z2252,Z2252⟩,Z3550⟩,⟨⟨Z515,Z5549,Z515,Z515⟩,⟨Z1393,(R Z6284 u111 111),Z1393,Z1393⟩,⟨(R u121 Z2551 121),(R Z7367 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z5708 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z6506 u99 99),Z1659,Z1659⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z7734 u28 28) u99 99),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,(R (R (R Z4875 u63 63) u107 107) u127 127)⟩,⟨⟨(R u84 Z945 84),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1924,(R Z6796 u28 28),Z1924,Z1924⟩,(R u126 Z3301 126),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,Z5409,Z267,Z267⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R Z6112 u74 74) u80 80),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2282,(R (R Z7128 u28 28) u74 74),Z2282,Z2282⟩,Z3665⟩,⟨⟨Z559,Z5615,Z559,Z559⟩,⟨Z1436,(R (R Z6328 u80 80) u101 101),Z1436,Z1436⟩,⟨(R (R Z2634 u52 52) u179 179),(R (R (R Z7471 u80 80) u99 99) u111 111),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4772⟩,⟨⟨Z783,Z5740,Z783,Z783⟩,⟨Z1729,(R (R Z6558 u28 28) u111 111),Z1729,Z1729⟩,⟨(R u121 Z2951 121),(R Z7769 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4902 u63 63) u127 127)⟩,⟨⟨(R u84 Z1010 84),(R (R Z5849 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2067 104),(R Z6850 u101 101),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3353,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5312 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5962,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6923,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3428⟩,⟨⟨(R u7 Z340 7),Z5466,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6178,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),(R Z7248 u28 28),(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,Z4083⟩,⟨⟨Z631,(R Z5663 u107 107),Z631,Z631⟩,⟨Z1554,Z6406,Z1554,Z1554⟩,⟨Z2731,(R (R Z7590 u28 28) u99 99),Z2731,Z2731⟩,Z4832⟩,⟨⟨Z869,Z5776,Z869,Z869⟩,⟨Z1773,(R (R Z6652 u99 99) u119 119),Z1773,Z1773⟩,(R u57 Z3021 57),Z5002⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5363,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1118,Z5996,Z1118,Z1118⟩,⟨(R Z2212 u171 171),(R (R Z6994 u28 28) u99 99),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3501⟩,⟨⟨Z452,(R (R Z5498 u63 63) u127 127),Z452,Z452⟩,⟨Z1373,(R Z6234 u80 80),Z1373,Z1373⟩,⟨(R u57 Z2512 57),(R Z7303 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4539⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z5691,(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6452,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2815 126),(R Z7657 u111 111),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4853⟩,⟨⟨(R u84 Z904 84),(R Z5799 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1857 104),(R (R Z6738 u28 28) u74 74),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u116 Z3115 116),Z5048⟩⟩,⟨⟨⟨Z163,(R Z5386 u107 107),Z163,Z163⟩,⟨Z1182,Z6052,Z1182,Z1182⟩,⟨Z2256,(R (R Z7073 u74 74) u80 80),Z2256,Z2256⟩,Z3610⟩,⟨⟨(R (R (R Z541 u67 67) u79 79) u107 107),(R (R Z5571 u63 63) u127 127),(R (R (R Z541 u67 67) u79 79) u107 107),(R (R (R Z541 u67 67) u79 79) u107 107)⟩,⟨Z1424,(R Z6298 u80 80),Z1424,Z1424⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z7417 u80 80) u101 101),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4734⟩,⟨⟨Z770,Z5714,Z770,Z770⟩,⟨(R u65 Z1694 65),(R Z6522 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u104 Z2921 104) 116),(R (R Z7740 u28 28) u119 119),(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩,Z4886⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5827 u63 63) u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6823 u101 101),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 Z3305 126),Z5251⟩⟩,⟨⟨⟨Z290,(R (R Z5414 u63 63) u127 127),Z290,Z290⟩,⟨(R u57 Z1244 57),(R Z6120 u74 74),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2286,(R (R Z7133 u28 28) u74 74),Z2286,Z2286⟩,Z3729⟩,⟨⟨Z580,(R (R Z5631 u63 63) u127 127),Z580,Z580⟩,⟨(R u84 Z1440 84),(R (R Z6348 u80 80) u119 119),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u116 Z2694 116),(R Z7516 u101 101),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4782⟩,⟨⟨(R u1 Z817 1),(R (R Z5746 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1740,Z6570,Z1740,Z1740⟩,⟨(R u121 Z2955 121),(R Z7791 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4932⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z5854,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u104 (R Z2082 u72 72) 104),(R Z6884 u74 74),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,Z3373,(R Z5282 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5325,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z5970 u80 80),Z1077,Z1077⟩,⟨Z2164,(R (R Z6936 u28 28) u80 80),Z2164,Z2164⟩,Z3446⟩,⟨⟨(R u1 Z392 1),(R Z5473 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1337 u74 74) u94 94),Z6188,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R Z2425 u39 39) u63 63),(R Z7253 u28 28),(R (R Z2425 u39 39) u63 63),(R (R Z2425 u39 39) u63 63)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5668,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1574,Z6414,Z1574,Z1574⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7596 u28 28) u119 119),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R Z885 u20 20),Z5780,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1789,(R Z6690 u111 111),Z1789,Z1789⟩,(R u57 Z3034 57),Z5016⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5372 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1127 u94 94),(R Z6008 u101 101),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2244,(R Z7003 u101 101),Z2244,Z2244⟩,Z3517⟩,⟨⟨Z459,Z5506,Z459,Z459⟩,⟨Z1385,Z6248,Z1385,Z1385⟩,⟨(R u121 Z2535 121),(R Z7331 u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4559⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),Z5695,(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨Z1637,(R Z6472 u101 101),Z1637,Z1637⟩,⟨Z2826,(R (R Z7691 u28 28) u101 101),Z2826,Z2826⟩,Z4862⟩,⟨⟨Z908,(R Z5805 u107 107),Z908,Z908⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z6754 u28 28),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,(R u126 (R u121 Z3156 121) 126),Z5198⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5390,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1197,(R Z6078 u101 101),Z1197,Z1197⟩,⟨Z2260,(R (R Z7085 u28 28) u74 74),Z2260,Z2260⟩,Z3635⟩,⟨⟨Z546,Z5582,Z546,Z546⟩,⟨(R u84 Z1428 84),(R Z6308 u80 80),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u116 Z2598 116),(R (R Z7445 u28 28) u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4745⟩,⟨⟨Z774,(R Z5722 u107 107),Z774,Z774⟩,⟨Z1714,(R Z6536 u28 28),Z1714,Z1714⟩,⟨(R u57 Z2940 57),(R (R (R Z7748 u28 28) u99 99) u101 101),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4891⟩,⟨⟨(R u84 Z1001 84),(R (R Z5834 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1966 104),(R Z6840 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3318,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5429,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1265 121),(R (R Z6130 u28 28) u74 74),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2290 u107 107),(R (R Z7142 u74 74) u111 111),(R Z2290 u107 107),(R Z2290 u107 107)⟩,Z3822⟩,⟨⟨(R (R Z594 u74 74) u80 80),(R (R Z5642 u63 63) u127 127),(R (R Z594 u74 74) u80 80),(R (R Z594 u74 74) u80 80)⟩,⟨Z1461,Z6360,Z1461,Z1461⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z7528 u28 28) u111 111),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4793⟩,⟨⟨(R u1 Z830 1),(R Z5755 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1749,(R Z6580 u101 101),Z1749,Z1749⟩,(R u121 Z2959 121),Z4941⟩,⟨⟨Z1023,(R (R Z5861 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R Z6888 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3382,Z5288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5301,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1049,(R (R Z5870 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u121 Z2126 121),(R (R Z6894 u74 74) u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390⟩,⟨⟨(R u7 Z304 7),Z5450,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R (R Z6142 u74 74) u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z7209 u101 101),Z2295,Z2295⟩,Z3868⟩,⟨⟨Z599,(R (R Z5652 u63 63) u127 127),Z599,Z599⟩,⟨Z1485,(R Z6378 u101 101),Z1485,Z1485⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7568 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z4803⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,(R Z6618 u111 111),Z1758,Z1758⟩,(R u121 Z2964 121),(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,Z5353,Z35,Z35⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5980,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2194,(R Z6953 u101 101),Z2194,Z2194⟩,Z3471⟩,⟨⟨(R u65 Z427 65),Z5484,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1353,Z6202,Z1353,Z1353⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7261,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4299⟩,⟨⟨Z653,(R Z5676 u107 107),Z653,Z653⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z6428 u101 101),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u126 Z2800 126),(R Z7629 u119 119),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4843⟩,⟨⟨(R u84 Z894 84),Z5786,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,Z6715,Z1822,Z1822⟩,Z3071,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z5378,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u7 Z1139 7),(R Z6026 u119 119),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2249,(R Z7049 u74 74),Z2249,Z2249⟩,Z3545⟩,⟨⟨Z493,(R (R Z5520 u63 63) u127 127),Z493,Z493⟩,⟨Z1390,(R Z6268 u99 99),Z1390,Z1390⟩,⟨(R u121 Z2547 121),(R Z7358 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4623⟩,⟨⟨(R u7 Z716 7),(R (R Z5704 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6498,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2878,(R Z7706 u101 101),Z2878,Z2878⟩,(R Z4870 u107 107)⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5813 u63 63) u107 107) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1893 u39 39),(R (R Z6783 u28 28) u80 80),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u126 Z3201 126),Z5215⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5402 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1221 84),(R Z6102 u74 74),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2279,(R (R Z7112 u74 74) u101 101),Z2279,Z2279⟩,Z3651⟩,⟨⟨Z553,Z5606,Z553,Z553⟩,⟨Z1433,(R (R Z6322 u80 80) u99 99),Z1433,Z1433⟩,⟨Z2626,(R (R (R Z7452 u28 28) u80 80) u119 119),Z2626,Z2626⟩,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z779,Z5736,Z779,Z779⟩,⟨Z1723,(R (R Z6548 u28 28) u101 101),Z1723,Z1723⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7763 u28 28) u111 111),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4899⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5843,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z6847 u28 28) u119 119),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z3326,Z5269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5309 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1067,Z5956,Z1067,Z1067⟩,⟨Z2138,(R (R Z6900 u74 74) u119 119),Z2138,Z2138⟩,Z3424⟩,⟨⟨(R u7 Z336 7),Z5462,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1282,Z6172,Z1282,Z1282⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7232 u101 101),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4055⟩,⟨⟨Z620,Z5660,Z620,Z620⟩,⟨(R Z1498 u94 94),(R Z6398 u119 119),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7587 u119 119),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),Z5768,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,(R (R Z6642 u99 99) u111 111),Z1762,Z1762⟩,(R u126 (R u121 Z2998 121) 126),Z4992⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5359,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R Z5990 u28 28),Z1105,Z1105⟩,⟨Z2206,(R Z6986 u101 101),Z2206,Z2206⟩,Z3495⟩,⟨⟨Z443,Z5495,Z443,Z443⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6222 u111 111),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u111 111),(R Z7298 u80 80),(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R (R Z2503 u80 80) u110 110) u111 111)⟩,Z4437⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5684,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z6440 u111 111),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u126 Z2809 126),(R (R Z7649 u28 28) u111 111),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4847⟩,⟨⟨(R u84 Z901 84),(R Z5794 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1844 u40 40) u52 52) u164 164),(R Z6731 u74 74),(R (R (R Z1844 u40 40) u52 52) u164 164),(R (R (R Z1844 u40 40) u52 52) u164 164)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5382 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z6040,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,(R (R Z7062 u74 74) u101 101),Z2253,Z2253⟩,Z3606⟩,⟨⟨Z518,(R (R Z5550 u63 63) u127 127),Z518,Z518⟩,⟨Z1421,(R Z6292 u119 119),Z1421,Z1421⟩,⟨Z2556,(R (R Z7401 u28 28) u80 80),Z2556,Z2556⟩,(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),Z5710,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z6508 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R Z7735 u28 28) u101 101),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩,Z4881⟩,⟨⟨(R u84 Z947 84),Z5819,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1931,(R Z6800 u101 101),Z1931,Z1931⟩,(R u126 Z3302 126),Z5233⟩⟩,⟨⟨⟨Z268,Z5410,Z268,Z268⟩,⟨Z1235,(R Z6114 u74 74),Z1235,Z1235⟩,⟨Z2283,(R (R Z7129 u28 28) u74 74),Z2283,Z2283⟩,Z3666⟩,⟨⟨Z561,(R (R Z5616 u63 63) u127 127),Z561,Z561⟩,⟨(R u84 Z1437 84),(R (R Z6338 u80 80) u111 111),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R (R Z7476 u80 80) u101 101) u111 111),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4774⟩,⟨⟨Z784,Z5741,Z784,Z784⟩,⟨Z1732,(R (R Z6560 u28 28) u111 111),Z1732,Z1732⟩,⟨(R u121 Z2952 121),Z7772,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4903 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5851 u63 63) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u104 Z2068 104),Z6852,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3355,Z5275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5315,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1074 u69 69),Z5964,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6925 u99 99),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3441⟩,⟨⟨(R u7 Z342 7),Z5469,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6180,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2346 u101 101) u110 110),(R Z7249 u28 28),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z632,Z5665,Z632,Z632⟩,⟨Z1555,Z6408,Z1555,Z1555⟩,⟨Z2735,(R (R Z7591 u28 28) u101 101),Z2735,Z2735⟩,Z4834⟩,⟨⟨Z873,Z5777,Z873,Z873⟩,⟨Z1779,(R Z6660 u101 101),Z1779,Z1779⟩,(R u57 Z3022 57),Z5010⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5364 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1121,Z5998,Z1121,Z1121⟩,⟨(R Z2213 u171 171),(R (R Z6995 u28 28) u101 101),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3503⟩,⟨⟨Z453,(R (R Z5502 u63 63) u127 127),Z453,Z453⟩,⟨Z1375,(R Z6236 u80 80),Z1375,Z1375⟩,⟨(R u57 Z2515 57),(R Z7314 u101 101),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R Z5692 u63 63) u127 127),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6456 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2816 126),(R (R Z7672 u99 99) u119 119),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4858 u63 63) u127 127)⟩,⟨⟨(R u84 Z905 84),(R Z5800 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 Z1858 116),(R (R Z6742 u74 74) u101 101),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 Z3117 116),Z5052⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5387 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1184,(R Z6062 u28 28),Z1184,Z1184⟩,⟨Z2257,(R (R (R Z7075 u74 74) u80 80) u99 99),Z2257,Z2257⟩,Z3611⟩,⟨⟨(R (R Z543 u67 67) u107 107),Z5575,(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,⟨(R u84 Z1425 84),(R Z6300 u80 80),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7428 u80 80) u101 101),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4738⟩,⟨⟨Z771,Z5715,Z771,Z771⟩,⟨(R u65 Z1695 65),(R Z6524 u111 111),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u104 Z2923 104) 116),(R (R Z7741 u28 28) u99 99),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,Z4887⟩,⟨⟨(R u84 Z998 84),Z5828,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6829 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3306 126),Z5252⟩⟩,⟨⟨⟨Z291,(R (R Z5416 u63 63) u127 127),Z291,Z291⟩,⟨(R u57 Z1245 57),(R Z6124 u74 74),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2287,(R (R (R Z7134 u28 28) u74 74) u111 111),Z2287,Z2287⟩,Z3754⟩,⟨⟨Z581,Z5634,Z581,Z581⟩,⟨Z1443,Z6350,Z1443,Z1443⟩,⟨(R u116 Z2695 116),(R Z7522 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R Z5749 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,Z6572,Z1743,Z1743⟩,⟨(R u121 Z2956 121),(R (R Z7795 u111 111) u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4935⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5856 u63 63) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2083,(R Z6885 u74 74),Z2083,Z2083⟩,Z3375,(R Z5283 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5326 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R Z5972 u80 80),Z1079,Z1079⟩,⟨(R Z2183 u110 110),(R Z6937 u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3447⟩,⟨⟨(R u1 Z395 1),(R Z5474 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1339 u74 74) u94 94),Z6190,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R (R Z2427 u39 39) u63 63),(R (R Z7254 u28 28) u111 111),(R (R Z2427 u39 39) u63 63),(R (R Z2427 u39 39) u63 63)⟩,Z4271⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5669,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1577 u63 63),Z6416,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2766 u101 101) u119 119),(R Z7599 u101 101),(R (R Z2766 u101 101) u119 119),(R (R Z2766 u101 101) u119 119)⟩,Z4838⟩,⟨⟨(R Z887 u20 20),Z5781,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1790 u39 39),(R Z6698 u119 119),(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u121 Z3046 121),Z5018⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5373 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1128 u94 94),Z6014,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2245,(R Z7006 u111 111),Z2245,Z2245⟩,Z3519⟩,⟨⟨Z460,(R (R Z5508 u63 63) u127 127),Z460,Z460⟩,⟨Z1386,Z6252,Z1386,Z1386⟩,⟨(R u121 Z2538 121),(R Z7337 u101 101),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4591 u107 107)⟩,⟨⟨(R u7 Z707 7),Z5696,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1639,(R Z6484 u111 111),Z1639,Z1639⟩,⟨Z2829,(R Z7693 u28 28),Z2829,Z2829⟩,Z4863⟩,⟨⟨Z909,(R (R (R Z5806 u63 63) u107 107) u127 127),Z909,Z909⟩,⟨(R u116 Z1864 116),(R Z6758 u101 101),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u126 (R u121 Z3157 121) 126),Z5206⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5395,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1202,(R Z6080 u101 101),Z1202,Z1202⟩,⟨Z2261,(R (R Z7089 u74 74) u101 101),Z2261,Z2261⟩,Z3642⟩,⟨⟨Z547,(R (R Z5583 u63 63) u127 127),Z547,Z547⟩,⟨(R u84 Z1429 84),(R (R Z6310 u28 28) u80 80),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u116 Z2599 116),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4746⟩,⟨⟨Z775,(R Z5723 u107 107),Z775,Z775⟩,⟨Z1715,(R Z6538 u28 28),Z1715,Z1715⟩,⟨(R u57 Z2941 57),(R (R Z7750 u28 28) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4892⟩,⟨⟨(R u84 Z1002 84),(R (R Z5836 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1969,(R (R Z6841 u28 28) u99 99),Z1969,Z1969⟩,Z3319,(R Z5259 u107 107)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5431,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1268 121),(R (R Z6132 u28 28) u74 74),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2291 u107 107),(R Z7182 u101 101),(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3823⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R (R Z5646 u63 63) u127 127),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨Z1464,(R Z6362 u28 28),Z1464,Z1464⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z7530 u28 28) u119 119),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z4794⟩,⟨⟨(R u65 Z840 65),(R Z5756 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,(R Z6592 u111 111),Z1752,Z1752⟩,(R u121 Z2960 121),Z4942⟩,⟨⟨Z1024,(R (R Z5862 u63 63) u127 127),Z1024,Z1024⟩,⟨(R u57 Z2100 57),(R Z6889 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3384,(R (R Z5291 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5302 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1054,(R (R Z5871 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u121 Z2128 121),(R (R Z6895 u74 74) u101 101),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨(R u7 Z305 7),(R (R Z5453 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),(R (R Z6148 u74 74) u101 101),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2308,(R Z7217 u28 28),Z2308,Z2308⟩,Z3975⟩,⟨⟨Z609,(R Z5654 u107 107),Z609,Z609⟩,⟨Z1487,(R Z6380 u101 101),Z1487,Z1487⟩,⟨(R u116 Z2709 116),(R Z7572 u101 101),(R u116 Z2709 116),(R u116 Z2709 116)⟩,(R Z4804 u107 107)⟩,⟨⟨(R u65 Z851 65),Z5763,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1759,(R Z6626 u119 119),Z1759,Z1759⟩,(R u126 (R u121 Z2992 121) 126),Z4977⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5354 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5984,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2196,(R Z6961 u28 28),Z2196,Z2196⟩,Z3472⟩,⟨⟨(R u65 Z428 65),(R (R Z5487 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z6206 u99 99),Z1358,Z1358⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7262 u111 111),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4309 u63 63) u127 127)⟩,⟨⟨Z654,(R Z5678 u107 107),Z654,Z654⟩,⟨(R (R Z1602 u79 79) u127 127),Z6434,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u126 Z2803 126),(R Z7637 u101 101),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4844⟩,⟨⟨Z895,(R (R Z5787 u63 63) u127 127),Z895,Z895⟩,⟨Z1827,(R Z6716 u80 80),Z1827,Z1827⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5379,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R Z6028 u119 119),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2250,(R (R Z7058 u28 28) u74 74),Z2250,Z2250⟩,Z3546⟩,⟨⟨Z503,Z5526,Z503,Z503⟩,⟨Z1391,(R Z6270 u101 101),Z1391,Z1391⟩,⟨(R u121 Z2548 121),(R (R Z7359 u28 28) u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R (R Z5706 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6500,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z7729 u119 119),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩,(R Z4871 u107 107)⟩,⟨⟨(R Z942 u20 20),(R Z5814 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1894 u39 39),(R (R Z6787 u80 80) u101 101),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u126 Z3204 126),Z5219⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5403,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,(R Z6104 u74 74),Z1223,Z1223⟩,⟨Z2280,(R (R Z7118 u28 28) u74 74),Z2280,Z2280⟩,Z3661⟩,⟨⟨Z555,(R (R Z5607 u63 63) u127 127),Z555,Z555⟩,⟨(R u84 Z1434 84),(R (R Z6324 u80 80) u99 99),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2631,(R (R Z7455 u80 80) u101 101),Z2631,Z2631⟩,Z4768⟩,⟨⟨Z780,(R (R Z5737 u63 63) u127 127),Z780,Z780⟩,⟨Z1724,(R Z6554 u28 28),Z1724,Z1724⟩,⟨(R u121 Z2949 121),(R (R Z7765 u28 28) u119 119),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4900 u63 63) u127 127)⟩,⟨⟨(R u84 Z1007 84),Z5844,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6848,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,Z3351,Z5270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5310,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5958 u74 74),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2145,(R Z6911 u101 101),Z2145,Z2145⟩,Z3425⟩,⟨⟨(R u7 Z337 7),(R (R Z5463 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1288,(R Z6174 u80 80),Z1288,Z1288⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7242 u101 101),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4059⟩,⟨⟨Z621,Z5661,Z621,Z621⟩,⟨Z1499,(R Z6400 u119 119),Z1499,Z1499⟩,⟨(R u116 Z2713 116),(R Z7588 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z4828⟩,⟨⟨Z859,Z5772,Z859,Z859⟩,⟨Z1764,(R (R Z6644 u99 99) u111 111),Z1764,Z1764⟩,Z3018,Z4996⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5361,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R Z5992 u28 28),Z1108,Z1108⟩,⟨Z2207,(R Z6992 u28 28),Z2207,Z2207⟩,Z3498⟩,⟨⟨Z446,Z5496,Z446,Z446⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6224 u111 111),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2507,(R (R Z7300 u80 80) u99 99),Z2507,Z2507⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5685,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1606,(R Z6446 u119 119),Z1606,Z1606⟩,⟨(R u126 Z2812 126),Z7652,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4848 u63 63) u127 127)⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 Z1855 104),(R Z6732 u74 74),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u116 Z3105 116),Z5042⟩⟩,⟨⟨⟨Z141,(R Z5384 u107 107),Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z6042 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,(R Z7064 u74 74),Z2254,Z2254⟩,Z3608⟩,⟨⟨Z522,(R (R (R Z5558 u63 63) u107 107) u127 127),Z522,Z522⟩,⟨(R u84 Z1422 84),(R Z6294 u80 80),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2560,(R (R Z7405 u80 80) u101 101),Z2560,Z2560⟩,(R (R Z4729 u63 63) u127 127)⟩,⟨⟨(R u7 Z725 7),Z5712,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z6512 u101 101),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z7737 u28 28),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,(R (R Z4882 u63 63) u127 127)⟩,⟨⟨(R u84 Z952 84),(R (R Z5822 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6808 u28 28),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3303 126),Z5248⟩⟩,⟨⟨⟨Z269,(R (R Z5411 u63 63) u127 127),Z269,Z269⟩,⟨(R u57 Z1239 57),(R Z6116 u74 74),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2284,(R (R (R Z7130 u28 28) u74 74) u99 99),Z2284,Z2284⟩,Z3670⟩,⟨⟨Z564,(R Z5623 u107 107),Z564,Z564⟩,⟨(R u84 Z1438 84),(R (R Z6340 u80 80) u111 111),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2665 u99 99) u119 119),(R Z7495 u101 101),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,(R Z4775 u107 107)⟩,⟨⟨Z811,(R (R Z5742 u63 63) u127 127),Z811,Z811⟩,⟨Z1734,(R (R Z6566 u28 28) u119 119),Z1734,Z1734⟩,⟨(R u121 Z2953 121),(R Z7778 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4921⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5852 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u104 Z2070 104),(R Z6855 u119 119),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3357,(R (R Z5276 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5317,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5966,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6926 u101 101),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3443⟩,⟨⟨Z387,Z5470,Z387,Z387⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6182,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2402,(R (R Z7250 u28 28) u99 99),Z2402,Z2402⟩,Z4211⟩,⟨⟨Z635,Z5666,Z635,Z635⟩,⟨Z1556,(R Z6410 u28 28),Z1556,Z1556⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7593 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4835⟩,⟨⟨Z882,(R (R Z5778 u63 63) u127 127),Z882,Z882⟩,⟨(R Z1787 u39 39),(R (R Z6664 u101 101) u111 111),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u57 Z3032 57),(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5367,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1124 u94 94),(R Z6002 u99 99),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2242,(R Z6997 u28 28),Z2242,Z2242⟩,Z3505⟩,⟨⟨Z456,Z5504,Z456,Z456⟩,⟨Z1378,Z6240,Z1378,Z1378⟩,⟨(R u57 Z2518 57),(R Z7322 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4553 u107 107)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5693,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6460,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2818 126),(R Z7688 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4859 u107 107)⟩,⟨⟨(R u84 Z906 84),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z6744 u74 74),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,Z3120,Z5054⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5388 u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1191,Z6068,Z1191,Z1191⟩,⟨Z2258,(R (R (R Z7076 u74 74) u80 80) u101 101),Z2258,Z2258⟩,Z3613⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u107 107),(R (R Z5576 u63 63) u127 127),(R (R (R Z544 u67 67) u79 79) u107 107),(R (R (R Z544 u67 67) u79 79) u107 107)⟩,⟨Z1426,(R Z6304 u80 80),Z1426,Z1426⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z7438 u80 80) u101 101),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4739⟩,⟨⟨Z772,(R (R Z5716 u63 63) u127 127),Z772,Z772⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z6530 u119 119),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨(R u104 Z2924 104),(R Z7744 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩,(R (R Z4888 u63 63) u127 127)⟩,⟨⟨(R u84 Z999 84),(R (R Z5831 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1962 104),(R Z6833 u101 101),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R Z3315 u127 127),Z5254⟩⟩,⟨⟨⟨Z292,(R (R Z5417 u63 63) u127 127),Z292,Z292⟩,⟨(R u57 Z1248 57),(R Z6126 u74 74),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2288,(R (R (R Z7136 u28 28) u74 74) u119 119),Z2288,Z2288⟩,Z3756⟩,⟨⟨Z582,(R (R Z5637 u63 63) u127 127),Z582,Z582⟩,⟨Z1447,Z6352,Z1447,Z1447⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z7525 u28 28) u101 101),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4787⟩,⟨⟨(R u1 Z825 1),(R (R Z5752 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1744,(R Z6574 u99 99),Z1744,Z1744⟩,⟨(R u121 Z2957 121),(R Z7812 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z5858,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u57 Z2086 57),(R (R Z6886 u74 74) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3376,(R (R (R Z5284 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5340,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,Z5974,Z1082,Z1082⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z6939 u80 80) u99 99),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3449⟩,⟨⟨(R u1 Z396 1),(R Z5475 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1340 u74 74) u94 94),Z6192,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2454,(R (R Z7256 u28 28) u119 119),Z2454,Z2454⟩,Z4275⟩,⟨⟨(R Z650 u69 69),Z5670,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1578 u63 63),Z6418,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2769 u101 101) u119 119),(R Z7604 u119 119),(R (R Z2769 u101 101) u119 119),(R (R Z2769 u101 101) u119 119)⟩,Z4839⟩,⟨⟨(R Z888 u20 20),(R (R Z5782 u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1791 u39 39),(R (R Z6706 u111 111) u119 119),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u121 Z3048 121),Z5019⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5375,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z6016,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2246,(R (R Z7038 u74 74) u80 80),Z2246,Z2246⟩,Z3521⟩,⟨⟨Z461,Z5509,Z461,Z461⟩,⟨Z1387,(R Z6256 u28 28),Z1387,Z1387⟩,⟨(R u121 Z2541 121),(R Z7347 u101 101),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4595 u107 107)⟩,⟨⟨(R u7 Z710 7),(R (R Z5697 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1641,(R Z6492 u119 119),Z1641,Z1641⟩,⟨Z2832,(R (R Z7696 u28 28) u119 119),Z2832,Z2832⟩,Z4866⟩,⟨⟨Z910,(R Z5809 u107 107),Z910,Z910⟩,⟨Z1876,Z6760,Z1876,Z1876⟩,(R u126 Z3195 126),(R (R Z5207 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z5396 u63 63) u127 127),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R Z1203 u20 20),Z6086,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2262,(R (R Z7097 u28 28) u74 74),Z2262,Z2262⟩,Z3645⟩,⟨⟨Z548,Z5584,Z548,Z548⟩,⟨Z1430,(R (R Z6312 u28 28) u80 80),Z1430,Z1430⟩,⟨(R u116 Z2602 116),(R (R (R Z7447 u28 28) u80 80) u101 101),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4747⟩,⟨⟨Z776,(R (R (R Z5724 u63 63) u107 107) u127 127),Z776,Z776⟩,⟨Z1717,(R (R Z6542 u28 28) u99 99),Z1717,Z1717⟩,⟨(R u57 Z2945 57),(R (R (R Z7751 u28 28) u99 99) u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4893 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5837 u63 63) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1975 u101 101) u110 110),(R (R Z6842 u28 28) u101 101),(R (R Z1975 u101 101) u110 110),(R (R Z1975 u101 101) u110 110)⟩,Z3321,Z5266⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5442 u63 63) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1270 121),(R Z6134 u74 74),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2292 u107 107),(R (R Z7192 u28 28) u80 80),(R Z2292 u107 107),(R Z2292 u107 107)⟩,Z3824⟩,⟨⟨(R Z596 u74 74),Z5648,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6364 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7531,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4797⟩,⟨⟨(R u65 Z843 65),(R Z5757 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1753,(R Z6600 u119 119),Z1753,Z1753⟩,(R u121 Z2961 121),Z4946⟩,⟨⟨Z1032,(R (R Z5865 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u121 Z2115 121),(R Z6890 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3385,Z5294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5306 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1056,(R (R Z5872 u63 63) u127 127),Z1056,Z1056⟩,⟨(R Z2131 u107 107),(R Z6897 u74 74),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3415⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z5459,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u121 Z1279 121),(R (R Z6158 u74 74) u111 111),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,(R Z7221 u101 101),Z2310,Z2310⟩,Z4011⟩,⟨⟨Z615,Z5658,Z615,Z615⟩,⟨(R Z1495 u94 94),Z6386,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7578 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),Z5765,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1760,(R (R Z6632 u99 99) u101 101),Z1760,Z1760⟩,(R u126 (R u121 Z2996 121) 126),Z4987⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5356,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5986,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2198,(R Z6965 u101 101),Z2198,Z2198⟩,Z3489⟩,⟨⟨(R u65 Z430 65),(R (R Z5493 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1359,(R Z6208 u99 99),Z1359,Z1359⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z7274 u99 99),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z657,(R (R (R Z5679 u63 63) u107 107) u127 127),Z657,Z657⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z6436,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u126 Z2806 126),(R (R Z7646 u28 28) u101 101),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4845⟩,⟨⟨Z897,(R (R Z5788 u63 63) u127 127),Z897,Z897⟩,⟨Z1833,(R Z6721 u28 28),Z1833,Z1833⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z5038⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5380,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z6036,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2251,(R Z7059 u74 74),Z2251,Z2251⟩,Z3547⟩,⟨⟨Z514,(R (R Z5531 u63 63) u127 127),Z514,Z514⟩,⟨Z1392,(R Z6272 u101 101),Z1392,Z1392⟩,⟨(R u121 Z2550 121),(R Z7364 u101 101),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R (R Z5707 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6502,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7733 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4874 u107 107)⟩,⟨⟨Z943,(R (R (R Z5815 u63 63) u107 107) u127 127),Z943,Z943⟩,⟨(R Z1897 u39 39),(R Z6789 u80 80),(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z5220⟩⟩,⟨⟨⟨Z247,(R (R Z5407 u63 63) u127 127),Z247,Z247⟩,⟨(R u84 Z1226 84),(R (R Z6110 u74 74) u80 80),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2281,(R (R Z7122 u74 74) u101 101),Z2281,Z2281⟩,Z3663⟩,⟨⟨Z557,(R Z5608 u107 107),Z557,Z557⟩,⟨(R u84 Z1435 84),(R (R Z6326 u80 80) u101 101),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2632,(R (R Z7470 u80 80) u99 99),Z2632,Z2632⟩,Z4769⟩,⟨⟨Z782,Z5738,Z782,Z782⟩,⟨Z1726,(R Z6556 u28 28),Z1726,Z1726⟩,⟨(R u121 Z2950 121),(R (R (R Z7767 u28 28) u111 111) u119 119),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4901⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5846 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z6849 u99 99),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z3352,Z5273⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5311 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5960 u74 74),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2151,(R Z6922 u28 28),Z2151,Z2151⟩,Z3427⟩,⟨⟨(R u7 Z339 7),(R Z5464 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6176 u80 80),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7247 u119 119),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4079⟩,⟨⟨Z625,(R (R Z5662 u63 63) u127 127),Z625,Z625⟩,⟨Z1553,Z6404,Z1553,Z1553⟩,⟨Z2719,(R Z7589 u28 28),Z2719,Z2719⟩,(R Z4829 u107 107)⟩,⟨⟨Z864,(R (R Z5773 u63 63) u127 127),Z864,Z864⟩,⟨Z1767,(R (R Z6650 u99 99) u119 119),Z1767,Z1767⟩,(R u57 Z3020 57),(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5362 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z5994,Z1114,Z1114⟩,⟨(R Z2210 u171 171),(R Z6993 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3500⟩,⟨⟨Z450,Z5497,Z450,Z450⟩,⟨Z1372,(R Z6232 u119 119),Z1372,Z1372⟩,⟨(R u57 Z2509 57),(R (R Z7301 u80 80) u101 101),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4519 u107 107)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5686 u63 63) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1614,(R Z6448 u119 119),Z1614,Z1614⟩,⟨(R u126 Z2813 126),(R Z7654 u101 101),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4849⟩,⟨⟨(R u84 Z903 84),(R Z5796 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R (R Z6733 u74 74) u80 80),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,(R u116 Z3114 116),(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5385 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1149 7),Z6046,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2255,(R (R (R Z7072 u28 28) u74 74) u80 80),Z2255,Z2255⟩,Z3609⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z5565 u63 63) u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1423,(R Z6296 u80 80),Z1423,Z1423⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z7413 u28 28) u80 80),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z761,Z5713,Z761,Z761⟩,⟨(R u1 Z1672 1),Z6518,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2920 104),(R (R Z7738 u28 28) u111 111),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4885⟩,⟨⟨Z958,Z5824,Z958,Z958⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6812 u101 101),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3304 126),(R Z5249 u107 107)⟩⟩,⟨⟨⟨Z270,Z5413,Z270,Z270⟩,⟨(R u57 Z1242 57),(R Z6118 u74 74),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,(R (R (R Z7131 u28 28) u74 74) u101 101),Z2285,Z2285⟩,Z3725⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1439,(R (R Z6346 u80 80) u119 119),Z1439,Z1439⟩,⟨(R u116 Z2693 116),(R Z7506 u101 101),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4778⟩,⟨⟨(R u1 Z814 1),Z5745,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,(R (R Z6568 u28 28) u119 119),Z1736,Z1736⟩,⟨(R u121 Z2954 121),(R (R Z7779 u99 99) u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4927⟩,⟨⟨(R u84 Z1013 84),Z5853,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z2073 104),(R Z6878 u111 111),(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3372,(R Z5277 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z5968,Z1076,Z1076⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6928,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3445⟩,⟨⟨(R u1 Z389 1),(R (R Z5472 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),Z6184,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2408,(R (R Z7251 u28 28) u101 101),Z2408,Z2408⟩,Z4239⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5667,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1558,(R Z6412 u28 28),Z1558,Z1558⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7594 u28 28) u111 111),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4836⟩,⟨⟨Z884,Z5779,Z884,Z884⟩,⟨(R Z1788 u39 39),(R (R Z6672 u101 101) u119 119),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u57 Z3033 57),Z5015⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5371,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),(R Z6004 u99 99),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2243,Z7001,Z2243,Z2243⟩,Z3506⟩,⟨⟨Z457,(R (R Z5505 u63 63) u127 127),Z457,Z457⟩,⟨Z1384,Z6244,Z1384,Z1384⟩,⟨(R u57 Z2521 57),(R Z7326 u101 101),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R Z4555 u107 107)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5694,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6468 u99 99),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2821,(R (R Z7690 u28 28) u99 99),Z2821,Z2821⟩,Z4861⟩,⟨⟨Z907,(R Z5804 u107 107),Z907,Z907⟩,⟨(R u104 Z1862 104),(R Z6749 u80 80),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1196,(R Z6074 u99 99),Z1196,Z1196⟩,⟨Z2259,(R (R Z7078 u74 74) u80 80),Z2259,Z2259⟩,Z3633⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z5580 u63 63) u127 127),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1427,(R Z6306 u80 80),Z1427,Z1427⟩,⟨(R u116 Z2589 116),(R (R Z7444 u28 28) u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4741⟩,⟨⟨Z773,(R Z5718 u107 107),Z773,Z773⟩,⟨Z1712,(R Z6532 u119 119),Z1712,Z1712⟩,⟨(R u57 Z2939 57),(R (R Z7747 u28 28) u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4889⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5833,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u104 Z1963 104),(R Z6839 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3317,Z5256⟩⟩,⟨⟨⟨Z293,Z5418,Z293,Z293⟩,⟨(R u57 Z1251 57),(R Z6128 u74 74),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2289 u107 107),(R (R Z7139 u74 74) u101 101),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3821⟩,⟨⟨(R (R Z593 u74 74) u80 80),Z5641,(R (R Z593 u74 74) u80 80),(R (R Z593 u74 74) u80 80)⟩,⟨Z1459,Z6358,Z1459,Z1459⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7527 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R Z4790 u107 107)⟩,⟨⟨(R u1 Z827 1),(R Z5754 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1746,(R Z6576 u99 99),Z1746,Z1746⟩,⟨(R u121 Z2958 121),(R (R Z7827 u99 99) u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4940⟩,⟨⟨(R u84 Z1017 84),(R (R Z5859 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2089 57),(R Z6887 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3378,Z5285⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5350,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5976,Z1088,Z1088⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z6940 u80 80) u101 101),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3469⟩,⟨⟨(R u1 Z398 1),(R Z5478 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z6194 u28 28),Z1341,Z1341⟩,⟨Z2461,(R Z7258 u99 99),Z2461,Z2461⟩,Z4283⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5671 u63 63) u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1579 u63 63),(R Z6422 u99 99),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2770 u101 101),(R Z7611 u119 119),(R Z2770 u101 101),(R Z2770 u101 101)⟩,(R Z4840 u107 107)⟩,⟨⟨(R u84 Z891 84),Z5784,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1818,(R (R Z6708 u111 111) u119 119),Z1818,Z1818⟩,(R u121 Z3059 121),(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5376,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R Z6018 u111 111),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,(R (R Z7043 u28 28) u74 74),Z2247,Z2247⟩,Z3522⟩,⟨⟨Z462,Z5513,Z462,Z462⟩,⟨Z1388,Z6260,Z1388,Z1388⟩,⟨(R u121 Z2542 121),(R Z7352 u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4599 u107 107)⟩,⟨⟨(R u7 Z713 7),(R (R Z5701 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6494 u28 28),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2838,(R Z7699 u101 101),Z2838,Z2838⟩,(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z915,(R (R (R Z5810 u63 63) u107 107) u127 127),Z915,Z915⟩,⟨Z1879,(R Z6764 u80 80),Z1879,Z1879⟩,(R u126 Z3197 126),Z5210⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5399,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u20 20),(R Z6090 u111 111),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2264,(R (R Z7101 u74 74) u101 101),Z2264,Z2264⟩,Z3647⟩,⟨⟨Z550,(R (R Z5586 u63 63) u127 127),Z550,Z550⟩,⟨(R u84 Z1431 84),(R Z6316 u80 80),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2611,(R (R Z7449 u28 28) u80 80),Z2611,Z2611⟩,Z4748⟩,⟨⟨Z777,Z5730,Z777,Z777⟩,⟨Z1718,(R (R Z6544 u28 28) u99 99),Z1718,Z1718⟩,⟨(R u57 Z2946 57),(R (R (R Z7753 u28 28) u99 99) u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4896⟩,⟨⟨(R u84 Z1004 84),Z5841,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z6844 u28 28),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,Z3323,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5445 u107 107),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1271 121),(R Z6136 u74 74),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2293 u107 107),(R (R Z7196 u80 80) u101 101),(R Z2293 u107 107),(R Z2293 u107 107)⟩,Z3854⟩,⟨⟨(R Z597 u80 80),(R (R Z5649 u63 63) u127 127),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6370,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2706 116),(R Z7533 u101 101),(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5758 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,(R Z6602 u99 99),Z1755,Z1755⟩,(R u121 Z2962 121),Z4947⟩,⟨⟨Z1046,(R (R Z5867 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u121 Z2117 121),(R (R Z6891 u28 28) u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3386,Z5296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23175 ok23175)
