import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s22689 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126453166243942) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 9150566950839874437184) (lf 1368103) (lf 1368103)) (node (lf 5167996997) (lf 12348801056) (lf 5167996997) (lf 5167996997)) (lf 25233924214)) (node (node (lf 352267) (lf 868410) (lf 352267) (lf 352267)) (node (lf 846773498580123788) (lf 1103463281961631756) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569923) (lf 1044949475108126800) (lf 14698569923) (lf 14698569923)) (lf 3375389)) (node (node (lf 1812127763) (lf 8264961085922410414108) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 5534689831825006821388) (lf 105015777091763) (lf 105015777091763)) (lf 193520556818464) (lf 3342673)) (node (node (lf 121506572230797) (lf 1116987273641803820) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 6272631656766815633428) (lf 15235326147) (lf 15235326147)) (lf 13355938164155175485482) (lf 15301640203))) (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (node (lf 12416589991) (lf 1035953265466703944) (lf 12416589991) (lf 12416589991)) (node (lf 990906280989769868) (lf 101166076182564) (lf 990906280989769868) (lf 990906280989769868)) (lf 16510730430)) (node (node (lf 112711552835717) (lf 868424) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 7674512142180183867400) (lf 16040468655) (lf 16040468655)) (lf 65427317907527) (lf 3260711)) (node (node (lf 10182981059645553156114) (lf 8265123215508996046876) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12416639157) (lf 6051207673089068548108) (lf 12416639157) (lf 12416639157)) (lf 57731139018789) (lf 3277151)) (node (node (lf 6375596059) (lf 98963563282484) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 936830091722801172) (lf 125908377182403) (lf 125908377182403)) (lf 16040911055) (lf 810742494416699403))) (node (node (node (lf 2483134469) (lf 11543593004) (lf 2483134469) (lf 2483134469)) (node (lf 828759099600830600) (lf 1117004865827848268) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040714443) (lf 882796791127900198) (lf 16040714443) (lf 16040714443)) (lf 3547567)) (node (node (lf 1187975) (lf 123159664394326) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 1044909887320227848) (lf 12953460911) (lf 12953460911)) (lf 1794139) (lf 3522871)) (node (node (lf 84023517546408279781031942) (lf 819749697698054188) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559197) (lf 909804095509102604) (lf 12953559197) (lf 12953559197)) (lf 108203214782563847118798918) (lf 3473779)) (node (node (lf 2886000675) (lf 1035927976699035702) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821732469624815622) (lf 101165136855062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2007251) (lf 100064618741814))) (node (node (node (lf 73735) (lf 105565330604086) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1008926170815397978) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 1044931877553094704) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244303)) (node (node (lf 2214731785) (lf 15435907174) (lf 2214731785) (lf 2214731785)) (node (lf 819754100241744018) (lf 882806691161735176) (lf 819754100241744018) (lf 819754100241744018)) (lf 15101305045) (lf 3162439)) (node (node (lf 8043492070650799079562) (lf 8412670155297269645356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356162593) (lf 936849886958714892) (lf 35738356162593) (lf 35738356162593)) (lf 66528037642343) (lf 10469212171)) (node (node (lf 12148056227) (lf 119854284357690) (lf 12148056227) (lf 12148056227)) (node (lf 58829979623499) (lf 6272640667264605274138) (lf 58829979623499) (lf 58829979623499)) (lf 8121147447) (lf 1117004865827602443)))) (node (node (node (node (lf 548869) (lf 9329049706) (lf 548869) (lf 548869)) (node (lf 10847144912193109417990) (lf 1035933474928508992) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388872717) (lf 1044942872669356064) (lf 44535388872717) (lf 44535388872717)) (lf 16712016057)) (node (node (lf 1400971) (lf 116561118134336) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 5682227753418909384712) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647172) (lf 107758448328772) (lf 186922681647172) (lf 186922681647172)) (lf 3522845)) (node (node (lf 14161191059) (lf 8043645193033766928412) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 6124985642184786214924) (lf 101717107859607) (lf 101717107859607)) (lf 140752589652176) (lf 3490133)) (node (node (lf 990878240020267148) (lf 7527091336166825705524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 828753600833699860) (lf 1613893) (lf 1613893)) (lf 876589) (lf 810733698323546123))) (node (node (node (lf 1335435) (lf 125354795368476) (lf 1335435) (lf 1335435)) (node (lf 15637880999) (lf 126451354222664) (lf 15637880999) (lf 15637880999)) (node (lf 5436465227) (lf 936838887815823396) (lf 5436465227) (lf 5436465227)) (lf 17249018081)) (node (node (lf 7527046280383705464964) (lf 123158993305676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 7674521149379438624776) (lf 12819226791) (lf 12819226791)) (lf 16577650839) (lf 3244331)) (node (node (lf 99516339626117) (lf 9150611967044938924060) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184565) (lf 8559964867118130970636) (lf 136902151184565) (lf 136902151184565)) (lf 125909316706469) (lf 3440993)) (node (node (lf 10671579287) (lf 8412670159695316156468) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 1044916484390502420) (lf 125908377182341) (lf 125908377182341)) (lf 62129856913457) (lf 1116987273641295883))) (node (node (node (lf 4630814725) (lf 105565196386356) (lf 4630814725) (lf 4630814725)) (node (lf 1044936280432230536) (lf 1008922871877861460) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 53331750395977) (lf 792726997603581994) (lf 53331750395977) (lf 53331750395977)) (lf 3227913)) (node (node (lf 1302667) (lf 126458467762266) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 738665110377365512) (lf 12953460881) (lf 12953460881)) (lf 1558295504352788506) (lf 3473723)) (node (node (lf 963857191810515078) (lf 8412580083304722071596) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 864795044384964764) (lf 738667309400621068) (lf 864795044384964764) (lf 864795044384964764)) (lf 135805726957799) (lf 3408249)) (node (node (lf 15235063971) (lf 8486466144289054965814) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 8560172038198548529174) (lf 57729259987013) (lf 57729259987013)) (lf 2023603) (lf 9060614202))) (node (node (node (lf 1122439) (lf 123157516910646) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 1026943867859796064) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159329734800) (lf 909834889216999492) (lf 123159329734800) (lf 123159329734800)) (lf 3195157)) (node (node (lf 5436088337) (lf 16643981418) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 101164197330952) (lf 101716973740181) (lf 101716973740181)) (lf 14832803997) (lf 3293511)) (node (node (lf 1286173) (lf 963864885371519020) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 828747003763834900) (lf 106115691389105) (lf 106115691389105)) (lf 62129454227529) (lf 12080734260)) (node (node (lf 125906229436579) (lf 125351842578490) (lf 125906229436579) (lf 125906229436579)) (node (lf 113813212455107) (lf 7453250302382673575962) (lf 113813212455107) (lf 113813212455107)) (lf 16712130791) (lf 116557561593940)))) (node (node (node (node (lf 548875) (lf 136348770959472) (lf 548875) (lf 548875)) (node (lf 12282355879) (lf 112157702848584) (lf 12282355879) (lf 12282355879)) (node (lf 121510062301387) (lf 828753601907441700) (lf 121510062301387) (lf 121510062301387)) (lf 2007229)) (node (node (lf 81000833945388945089052676) (lf 12885770304) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 6493884492663606050824) (lf 3154468903) (lf 3154468903)) (node (lf 14295916741) (lf 1044942872669569092) (lf 14295916741) (lf 14295916741)) (lf 3277089)) (node (node (lf 12013756563) (lf 85769021095964) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 7010429357724455305228) (lf 135802505322647) (lf 135802505322647)) (lf 15504023779) (lf 3359067)) (node (node (lf 990895282651824268) (lf 8486322028001467220020) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 55531042054213) (lf 7674638249566820237332) (lf 55531042054213) (lf 55531042054213)) (lf 827469) (lf 963856087935844363))) (node (node (node (lf 1597603) (lf 136349911810076) (lf 1597603) (lf 1597603)) (node (lf 15637815461) (lf 8412670172889455689804) (lf 15637815461) (lf 15637815461)) (node (lf 5302214727) (lf 855785095410728998) (lf 5302214727) (lf 5302214727)) (lf 3187075)) (node (node (lf 253963) (lf 13691125836) (lf 253963) (lf 253963)) (node (lf 35737416622125) (lf 6272586614173472079880) (lf 35737416622125) (lf 35737416622125)) (lf 16711950551) (lf 3244337)) (node (node (lf 810733704834072708) (lf 1116978477548830748) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638576115755) (lf 7231817308207136849932) (lf 34638576115755) (lf 34638576115755)) (lf 9003056068993060733092) (lf 3228009)) (node (node (lf 53330676293661) (lf 9150593965840568942644) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276495052932) (lf 6272631657866327261206) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7583965233) (lf 918833289358835764))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 1035944470044786772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750363153) (lf 1071950177185087530) (lf 53331750363153) (lf 53331750363153)) (lf 3178765)) (node (node (lf 1695903) (lf 125359358771296) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 747672309632122888) (lf 3959857203) (lf 3959857203)) (lf 120960977617050) (lf 3375425)) (node (node (lf 1269787) (lf 94565114118188) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 765688907164893196) (lf 35738356244511) (lf 35738356244511)) (lf 1108016365787996386) (lf 3506553)) (node (node (lf 12013887651) (lf 100063075188790) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 8560226081394077073430) (lf 57729259986953) (lf 57729259986953)) (lf 1108019663920054450) (lf 136348770959418))) (node (node (node (lf 1188959098322862084) (lf 136351656640566) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390292621) (lf 1035953266137808996) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1071964475802632260) (lf 6107619411) (lf 6107619411)) (lf 3227927)) (node (node (lf 14026940557) (lf 8412490002516081475612) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759956) (lf 882780300064096264) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332690034767) (lf 3162443)) (node (node (lf 18143888187405) (lf 8412724198492798189612) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231119024) (lf 7674539170375017906196) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 136904835916005) (lf 1138760)) (node (node (lf 12148056197) (lf 981890277923422272) (lf 12148056197) (lf 12148056197)) (node (lf 8043708269824413548682) (lf 101165405093914) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023639) (lf 117657073221718)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469457948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 116555749425224) (lf 11879637157) (lf 11879637157)) (node (lf 114912724033677) (lf 828759099465662500) (lf 114912724033677) (lf 114912724033677)) (lf 17181884654)) (node (node (lf 95117487743109) (lf 14227767368) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468967) (lf 5682263782215928414216) (lf 7449468967) (lf 7449468967)) (lf 14295802005) (lf 3227941)) (node (node (lf 46732801122323) (lf 9150503880653881835548) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076626847213796245654) (lf 7674512144379207122956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15504007331) (lf 3539291)) (node (node (lf 4228128799) (lf 98963563167796) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115941660810297348) (lf 936849887495585812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129856929895) (lf 85769423388683))) (node (node (node (lf 1409359877) (lf 112161729380396) (lf 1409359877) (lf 1409359877)) (node (lf 12416589961) (lf 9150593979034708475980) (lf 12416589961) (lf 12416589961)) (node (lf 7449731143) (lf 936849888703545382) (lf 7449731143) (lf 7449731143)) (lf 3318163)) (node (node (lf 647199) (lf 126458065109076) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 101164196823048) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 136354475983060) (lf 3424565)) (node (node (lf 7822230220957683957892) (lf 819749694074175532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814563866) (lf 8559982881516640485388) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 61029942616135) (lf 3244399)) (node (node (lf 10625756967207516225552) (lf 98963563561012) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630151028807) (lf 792716002487304214) (lf 56630151028807) (lf 56630151028807)) (lf 974899) (lf 98965375500340))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 1026938370301657174) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553901350691461298454544) (lf 101166881685552) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293453)) (node (node (lf 1140957193) (lf 126459138850916) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 828759097586614280) (lf 12148170915) (lf 12148170915)) (lf 15101305051) (lf 3522881)) (node (node (lf 85232590957989897410068490) (lf 918828889097732140) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819292335) (lf 792710504929165324) (lf 12819292335) (lf 12819292335)) (lf 1908841) (lf 3416479)) (node (node (lf 55528894275619) (lf 7516782650) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874249) (lf 84667093221402) (lf 57729796874249) (lf 57729796874249)) (lf 2007221) (lf 954875276826345483))) (node (node (node (lf 79174032212100) (lf 14227767354) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915728511117) (lf 1117018059967430756) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 127555697705030) (lf 14295916691) (lf 14295916691)) (lf 3195163)) (node (node (lf 936845489248239752) (lf 7084360458003596869660) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1499191) (lf 1044909887320539144) (lf 1499191) (lf 1499191)) (lf 12913153249393488019486) (lf 3178833)) (node (node (lf 1279039888305586188) (lf 9150611975841031946284) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033730115) (lf 81368558338068) (lf 5033730115) (lf 5033730115)) (lf 136355080093924) (lf 14362001419)) (node (node (lf 125906229502117) (lf 954868681233039424) (lf 125906229502117) (lf 125906229502117)) (node (lf 981897982089117834) (lf 107764488110112) (lf 981897982089117834) (lf 981897982089117834)) (lf 16577650871) (lf 125353654616164))))) (node (node (node (node (node (lf 90117) (lf 1117019160754192486) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 1026926275271098432) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 127555697704992) (lf 42336231399437) (lf 42336231399437)) (lf 25233924200)) (node (node (lf 614411) (lf 917562) (lf 614411) (lf 614411)) (node (lf 846771849111306380) (lf 134702523793446) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569875) (lf 1071971072872398928) (lf 14698569875) (lf 14698569875)) (lf 3391773)) (node (node (lf 10134659219) (lf 9150404801462079504412) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 5682263784414951669772) (lf 101717107957911) (lf 101717107957911)) (lf 193520556703776) (lf 3375445)) (node (node (lf 103914386137229) (lf 1116987273641852972) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 6493992585651732906004) (lf 14161633475) (lf 14161633475)) (lf 925803) (lf 1106026))) (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (node (lf 11879637129) (lf 125351439925320) (lf 11879637129) (lf 11879637129)) (node (lf 990904631520952460) (lf 936849888569327652) (lf 990904631520952460) (lf 990904631520952460)) (lf 2105593)) (node (node (lf 112711552966797) (lf 917576) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 8559955857719852957704) (lf 11745452199) (lf 11745452199)) (lf 52232641372183) (lf 3309863)) (node (node (lf 99516339626131) (lf 9150566931048665137180) (lf 99516339626131) (lf 99516339626131)) (node (lf 136902151184567) (lf 6272568601973985820684) (lf 136902151184567) (lf 136902151184567)) (lf 6778560549) (lf 3318163)) (node (node (lf 4228112407) (lf 7822338320538517733428) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 1044916484390305812) (lf 125908377247941) (lf 125908377247941)) (lf 16040911023) (lf 954857684640038923))) (node (node (node (lf 4630618117) (lf 11543642156) (lf 4630618117) (lf 4630618117)) (node (lf 1044936280432230564) (lf 1117004865827897420) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1712209) (lf 7674728331454972461094) (lf 1712209) (lf 1712209)) (lf 3383707)) (node (node (lf 1302673) (lf 14362214486) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 6272631650169745866760) (lf 12953460909) (lf 12953460909)) (lf 52232909840411) (lf 3359035)) (node (node (lf 118209782145171) (lf 1026915279751823404) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 936825693675978764) (lf 12685058221) (lf 12685058221)) (lf 108203214782563847118798886) (lf 3506547)) (node (node (lf 11208532131) (lf 100063074910262) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 882787995034877974) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2007219) (lf 119852807700491))) (node (node (node (lf 188423) (lf 12214403126) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 9150612001129799385178) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912791199888) (lf 882809992917844030) (lf 114912791199888) (lf 114912791199888)) (lf 3260687)) (node (node (lf 3288473609) (lf 15435956326) (lf 3288473609) (lf 3288473609)) (node (lf 169328347856932) (lf 101164197134344) (lf 169328347856932) (lf 169328347856932)) (lf 15101305037) (lf 3211591)) (node (node (lf 981871590655615114) (lf 8486457131592242069548) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 175926223028272) (lf 1071957875780075532) (lf 175926223028272) (lf 175926223028272)) (lf 62129454243913) (lf 10470121500)) (node (node (lf 15369281699) (lf 123152416636986) (lf 15369281699) (lf 15369281699)) (node (lf 58829979639883) (lf 828753601236353050) (lf 58829979639883) (lf 58829979639883)) (lf 7986798679) (lf 963886874261880843)))) (node (node (node (node (lf 286727) (lf 136347495776267) (lf 286727) (lf 286727)) (node (lf 88859811120685952352403462) (lf 105560633327680) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436448781) (lf 114354578571296) (lf 5436448781) (lf 5436448781)) (lf 9445854497302812360888)) (node (node (lf 1663115) (lf 117660629778496) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 630578716770140168) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647124) (lf 1044942872669372484) (lf 186922681647124) (lf 186922681647124)) (lf 3178785)) (node (node (lf 10403111059) (lf 9150449837458353291292) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 6272559594774731063308) (lf 105015642841255) (lf 105015642841255)) (lf 1859683) (lf 3539285)) (node (node (lf 990895282651873428) (lf 8043600170231632674868) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 46734143692867) (lf 7674593213570546450452) (lf 46734143692867) (lf 46734143692867)) (lf 925797) (lf 810733704162213916))) (node (node (node (lf 1597579) (lf 126454307012636) (lf 1597579) (lf 1597579)) (node (lf 15637733513) (lf 1117019159478976584) (lf 15637733513) (lf 15637733513)) (node (lf 5436465223) (lf 828755801064947750) (lf 5436465223) (lf 5436465223)) (lf 17249018049)) (node (node (lf 7527046286980775231620) (lf 125358016593996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 675614717204676616) (lf 16040452263) (lf 16040452263)) (lf 135254360342678) (lf 3309867)) (node (node (lf 117108525670533) (lf 1035913683719208988) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622837) (lf 6125012663782550487052) (lf 16711622837) (lf 16711622837)) (lf 128108474179749) (lf 3490145)) (node (node (lf 12819095707) (lf 8486457135990288580660) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964839618) (lf 6272586621870053474326) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129856716849) (lf 1116987274916986924))) (node (node (node (lf 9463472261) (lf 12080185396) (lf 9463472261) (lf 9463472261)) (node (lf 1044936280432214152) (lf 1008922872280514644) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 62127843418185) (lf 8560081977201117233194) (lf 62127843418185) (lf 62127843418185)) (lf 3260681)) (node (node (lf 1433739) (lf 14630600794) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 7674584199774221926408) (lf 864788446912544912) (lf 864788446912544912)) (lf 121510733373595) (lf 3506491)) (node (node (lf 963870385950048390) (lf 864785693569187884) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 8560027917512914272268) (lf 1564735) (lf 1564735)) (lf 131407277777063) (lf 3424633)) (node (node (lf 11476983971) (lf 963870383332311094) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 936831191234428950) (lf 40136939708425) (lf 40136939708425)) (lf 1859795) (lf 7516667915))) (node (node (node (lf 1237127) (lf 126456051843126) (lf 1237127) (lf 1237127)) (node (lf 3288703013) (lf 123152819372128) (lf 3288703013) (lf 3288703013)) (node (lf 1728595) (lf 936856486981271620) (lf 1728595) (lf 1728595)) (lf 3227925)) (node (node (lf 5436219409) (lf 16643981424) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995733) (lf 1044936277747367944) (lf 103915996995733) (lf 103915996995733)) (lf 14832738461) (lf 3342663)) (node (node (lf 18143888236565) (lf 963864885774172204) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194305118384) (lf 7231817312605183361044) (lf 869299194305118384) (lf 869299194305118384)) (lf 66527500738633) (lf 475147)) (node (node (lf 12148121765) (lf 1117018059967332410) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 7674611231267590848538) (lf 120410416455883) (lf 120410416455883)) (lf 16712130775) (lf 1117009263874179083)))) (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 1117004865827602504) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082829) (lf 828755800930730020) (lf 114912724082829) (lf 114912724082829)) (lf 1810621)) (node (node (lf 81000834017446539126980612) (lf 12885819456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 828739306377019400) (lf 4228243499) (lf 4228243499)) (node (lf 14295916693) (lf 114355518177350) (lf 14295916693) (lf 14295916693)) (lf 3293473)) (node (node (lf 14161240211) (lf 85769423749148) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 7231790286609372577804) (lf 135801968320663) (lf 135801968320663)) (lf 15369789635) (lf 3391835)) (node (node (lf 1302559) (lf 819754095744565300) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 8560081965106489327636) (lf 55531042086981) (lf 55531042086981)) (lf 827437) (lf 981870486713761803))) (node (node (node (lf 7158066364012550996100) (lf 98967589650476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416491657) (lf 954875278302806092) (lf 12416491657) (lf 12416491657)) (node (lf 6375989323) (lf 882806693175001126) (lf 6375989323) (lf 6375989323)) (lf 3227907)) (node (node (lf 647179) (lf 119860995244116) (lf 647179) (lf 647179)) (node (lf 62126769446959) (lf 828747002958528520) (lf 62126769446959) (lf 62126769446959)) (lf 16711950549) (lf 3309873)) (node (node (lf 954848892909928580) (lf 7527082324569524437036) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 693631313126834188) (lf 34638576050203) (lf 34638576050203)) (lf 1099004218327990436) (lf 3309929)) (node (node (lf 10625612834976808796176) (lf 1026919678201331764) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276964839556) (lf 6493992586751244533782) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 62129454063665) (lf 954862082686615563))) (node (node (node (lf 10000375941) (lf 119858847760436) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 116555749605460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 882806693846089776) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195149)) (node (node (lf 1695919) (lf 126458870415456) (lf 1695919) (lf 1695919)) (node (lf 3557187619) (lf 7674593206973476683784) (lf 3557187619) (lf 3557187619)) (lf 120960977551514) (lf 3408193)) (node (node (lf 50031738724379) (lf 94565516771372) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575607) (lf 7453250294686092181516) (lf 12953575607) (lf 12953575607)) (lf 1071984270166999206) (lf 3539321)) (node (node (lf 15235113123) (lf 981890277923356730) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 765696601867157530) (lf 57729796874309) (lf 57729796874309)) (lf 2040053) (lf 126453166161992))) (node (node (node (lf 9740205138888510980100) (lf 12885426234) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 9150621013826612281444) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 111063023042630) (lf 14430150867) (lf 14430150867)) (lf 3277079)) (node (node (lf 11879456905) (lf 774704904928591900) (lf 11879456905) (lf 11879456905)) (node (lf 9002839869819446395028) (lf 8560172030501967134728) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 105784551419033653416149022) (lf 3195211)) (node (node (lf 1279039888305635348) (lf 1008900882047959084) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1153027620096901296) (lf 8559982885914686996500) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15638257893) (lf 14228185172)) (node (node (lf 15369412773) (lf 1035933474257174592) (lf 15369412773) (lf 15369412773)) (node (lf 927853687049044106) (lf 936849887898239002) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023607) (lf 119856096477274)))) (node (node (node (node (lf 1138821) (lf 105563585773596) (lf 1138821) (lf 1138821)) (node (lf 12416508069) (lf 1035945568885194824) (lf 12416508069) (lf 12416508069)) (node (lf 121509793800333) (lf 792723699068698660) (lf 121509793800333) (lf 121509793800333)) (lf 140753999085758)) (node (node (lf 95118293082253) (lf 14630469704) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 666607513789169672) (lf 11879702699) (lf 11879702699)) (lf 9003002017000365523092) (lf 3162407)) (node (node (lf 46732801187861) (lf 8265096193911231774748) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 666609716973174796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1035953273856082082) (lf 3162463)) (node (node (lf 6375612447) (lf 1116991671687921716) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115943860034904068) (lf 7453367392674450538516) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 62129856897071) (lf 85771236016156))) (node (node (node (lf 2483101701) (lf 116559775957036) (lf 2483101701) (lf 2483101701)) (node (lf 15637881009) (lf 1026932872340865100) (lf 15637881009) (lf 15637881009)) (node (lf 7449862223) (lf 101166210596902) (lf 7449862223) (lf 7449862223)) (lf 3350935)) (node (node (lf 647215) (lf 14227947604) (lf 647215) (lf 647215)) (node (lf 11216124835161333678096) (lf 882780298318970888) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 16644751572) (lf 3506485)) (node (node (lf 954862087519248516) (lf 7527091331768779194412) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414162721943142426) (lf 101164465258508) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 61029942616103) (lf 3285391)) (node (node (lf 1335331) (lf 1116991671688364084) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 8560081966206000955414) (lf 56630687899719) (lf 56630687899719)) (lf 679987) (lf 98963563118603))) (node (node (node (lf 13221666949) (lf 12080463924) (lf 13221666949) (lf 13221666949)) (node (lf 95669055742090) (lf 1035945569556414550) (lf 95669055742090) (lf 95669055742090)) (node (lf 123709085573325) (lf 882802288686039088) (lf 123709085573325) (lf 123709085573325)) (lf 3326221)) (node (node (lf 2214731789) (lf 15301689444) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 7231916385199915925512) (lf 12148170899) (lf 12148170899)) (lf 14832853205) (lf 3547567)) (node (node (lf 120407194837147) (lf 918828889500385324) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 8560081960708442816524) (lf 12819292319) (lf 12819292319)) (lf 62129454243941) (lf 3383707)) (node (node (lf 55528894341157) (lf 112157702848570) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101532530700077023300) (lf 909811792090497050) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 2023543) (lf 112157300195339))) (node (node (node (lf 1138699) (lf 14630469690) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 126451354255462) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 130854232637510) (lf 14698602707) (lf 14698602707)) (lf 3244315)) (node (node (lf 1204243) (lf 7822230220953321111580) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 936823495592640520) (lf 34638307581975) (lf 34638307581975)) (lf 12913148743045081579550) (lf 3211601)) (node (node (lf 86322065875085) (lf 1035922479409578028) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 909808493555613716) (lf 5033746499) (lf 5033746499)) (lf 7181262891) (lf 14630469639)) (node (node (lf 125905692565637) (lf 954868681635692608) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 12348604448) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 1117018059967332363))))) (node (node (node (node (node (lf 155653) (lf 9060614250) (lf 155653) (lf 155653)) (node (lf 10846928735012479320070) (lf 1026926275673751616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167996941) (lf 107756837699616) (lf 5167996941) (lf 5167996941)) (lf 16712130793)) (node (node (lf 1155211) (lf 16643981370) (lf 1155211) (lf 1155211)) (node (lf 846773498580074636) (lf 5460866824533992112136) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8043744303020015894674) (lf 1071984267011932264) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3440925)) (node (node (lf 10403094675) (lf 85769423634460) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 666609712812425228) (lf 105015777091751) (lf 105015777091751)) (lf 15101305041) (lf 3391829)) (node (node (lf 121506572181645) (lf 7084369478396991160372) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 7674584206371291693076) (lf 15235375299) (lf 15235375299)) (lf 876645) (lf 1106032))) (node (node (node (lf 1597575) (lf 119857237147676) (lf 1597575) (lf 1597575)) (node (lf 15637815463) (lf 125351842578504) (lf 15637815463) (lf 15637815463)) (node (lf 990906280989720716) (lf 882795691616272420) (lf 990906280989720716) (lf 990906280989720716)) (lf 2105569)) (node (node (lf 6346382602072256233604) (lf 116561923440716) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 7231799291609604079624) (lf 12819226795) (lf 12819226795)) (lf 12618104422856248672326) (lf 3326247)) (node (node (lf 117108525670547) (lf 8486529180390187106332) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 6493929530858903093260) (lf 16711622839) (lf 16711622839)) (lf 128108474425541) (lf 3342687)) (node (node (lf 6375596055) (lf 918833287546896436) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 7674755343157132083220) (lf 117111747289221) (lf 117111747289221)) (lf 131407076245678) (lf 94567328989228))) (node (node (node (lf 2483200005) (lf 100067638165556) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881714614408) (lf 963886876006727764) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 53331750412361) (lf 936839987327451174) (lf 53331750412361) (lf 53331750412361)) (lf 3178761)) (node (node (lf 1433745) (lf 123159932829786) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 6493992579054663139336) (lf 11879686289) (lf 11879686289)) (lf 1558297154224275530) (lf 3391803)) (node (node (lf 118209782210711) (lf 94565114003500) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 1044912086343483404) (lf 12685058205) (lf 12685058205)) (lf 131407277777123) (lf 3252619)) (node (node (lf 11476967587) (lf 918834386655871030) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 7674728322658879438870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023651) (lf 7114014731))) (node (node (node (lf 319495) (lf 112162400469046) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 119854284488794) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322190992) (lf 104465953243198) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293455)) (node (node (lf 5435957257) (lf 136354877866086) (lf 5435957257) (lf 5435957257)) (node (lf 169328347856916) (lf 909828288926007304) (lf 169328347856916) (lf 169328347856916)) (lf 15101304989) (lf 3227975)) (node (node (lf 981870491076804746) (lf 954857686116761644) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 175926223028256) (lf 7674728317161321299980) (lf 175926223028256) (lf 175926223028256)) (lf 66527500755017) (lf 11543085067)) (node (node (lf 99517413499043) (lf 123152819290170) (lf 99517413499043) (lf 99517413499043)) (node (lf 99739700883462732043010058) (lf 6494019610548032061466) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986798647) (lf 116555749425159)))) (node (node (node (node (lf 155659) (lf 136348770959466) (lf 155659) (lf 155659)) (node (lf 12282290339) (lf 1116998268758081600) (lf 12282290339) (lf 12282290339)) (node (lf 5167947789) (lf 127550328717344) (lf 5167947789) (lf 5167947789)) (lf 2105565)) (node (node (lf 1155085) (lf 125357211287616) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 6051162634893771505672) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 936856480941473860) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211553)) (node (node (lf 12013723795) (lf 1008892084880998428) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 6493920523659648335884) (lf 105015642841239) (lf 105015642841239)) (lf 6913040483) (lf 3424599)) (node (node (lf 990895282651873420) (lf 8264961099116549947444) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 46734412161093) (lf 8560036929110215540756) (lf 46734412161093) (lf 46734412161093)) (lf 925773) (lf 85765799510027))) (node (node (node (lf 1335443) (lf 10469851164) (lf 1335443) (lf 1335443)) (node (lf 12416589989) (lf 7517061192) (lf 12416589989) (lf 12416589989)) (node (lf 6376005711) (lf 8781415882289246978086) (lf 6376005711) (lf 6376005711)) (lf 17248821441)) (node (node (lf 139275) (lf 126457528238156) (lf 139275) (lf 139275)) (node (lf 16040583343) (lf 8559964864919107715080) (lf 16040583343) (lf 16040583343)) (lf 15101255893) (lf 3178801)) (node (node (lf 117110136348821) (lf 85769424027676) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711688377) (lf 6272586616372495335436) (lf 16711688377) (lf 16711688377)) (lf 1099005867797004484) (lf 3514795)) (node (node (lf 12819095703) (lf 9150566944242804670516) (lf 12819095703) (lf 12819095703)) (node (lf 954875284410613892) (lf 101165136347158) (lf 954875284410613892) (lf 954875284410613892)) (lf 7584161873) (lf 864790088797028363))) (node (node (node (lf 10000343173) (lf 112162266251316) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1026937270387376212) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 101166478835754) (lf 62128917192781) (lf 62128917192781)) (lf 3293449)) (node (node (lf 1695883) (lf 14630649946) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 828753600028393480) (lf 1466419) (lf 1466419)) (lf 120410684874907) (lf 3522875)) (node (node (lf 963870386419851398) (lf 1026915279751938092) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35738356244535) (lf 828753600296828940) (lf 35738356244535) (lf 35738356244535)) (lf 131407143526567) (lf 3449251)) (node (node (lf 12013854883) (lf 1026920777712959542) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 82469680889878) (lf 57729796874311) (lf 57729796874311)) (lf 1859763) (lf 9329049658))) (node (node (node (lf 1368199) (lf 12214681654) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 1117015860944126048) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 107764488323140) (lf 5839167571) (lf 5839167571)) (lf 3162391)) (node (node (lf 9731940489) (lf 7527046286976412385308) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 882780298453483528) (lf 99517816152213) (lf 99517816152213)) (lf 8265136760400524181660) (lf 3408201)) (node (node (lf 18143888236557) (lf 981879283881033772) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 693635711173345300) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 66528037642313) (lf 12885426187)) (node (node (lf 11611185285) (lf 126451354222650) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 765696605356900378) (lf 120410282221763) (lf 120410282221763)) (lf 16712130743) (lf 1026938372113596502)))) (node (node (node (node (lf 548883) (lf 98966515908636) (lf 548883) (lf 548883)) (node (lf 15503646887) (lf 1035944469373550664) (lf 15503646887) (lf 15503646887)) (node (lf 112713566560397) (lf 765702101304426532) (lf 112713566560397) (lf 112713566560397)) (lf 140753864720572)) (node (node (lf 81000834017453136398098442) (lf 136352327729216) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 7231754255613330292744) (lf 7449468971) (lf 7449468971)) (node (lf 14832804037) (lf 1044949469739221062) (lf 14832804037) (lf 14832804037)) (lf 3326241)) (node (node (lf 7748434236364146507923) (lf 7896125283639350624284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 666609715362562060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15369789603) (lf 3440987)) (node (node (lf 2214846491) (lf 954862082686664756) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 882806691967041556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 630829) (lf 1008892084880637963))) (node (node (node (lf 1089541) (lf 105564659515436) (lf 1089541) (lf 1089541)) (node (lf 15637880997) (lf 954875278705459276) (lf 15637880997) (lf 15637880997)) (node (lf 7449731147) (lf 101166210400294) (lf 7449731147) (lf 7449731147)) (lf 3252619)) (node (node (lf 385031) (lf 123159530176596) (lf 385031) (lf 385031)) (node (lf 62126769446957) (lf 7231817306008113594376) (lf 62126769446957) (lf 62126769446957)) (lf 136354475983060) (lf 3375413)) (node (node (lf 954862087519248530) (lf 8412526040109193527340) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1414164371814629418) (lf 7453178237092054122508) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1099005867796758692) (lf 3457387)) (node (node (lf 10625756950164884652048) (lf 1026919678603984948) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56629748359235) (lf 828753600967917590) (lf 56629748359235) (lf 56629748359235)) (lf 974947) (lf 981883680853491723))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 8412697199984778100822) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901283135817486237712) (lf 101166881488944) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244301)) (node (node (lf 7600842271574581133446) (lf 15033303136) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 6494019600652427411464) (lf 3959873587) (lf 3959873587)) (lf 990912328639266970) (lf 3440961)) (node (node (lf 50031738740763) (lf 7822338316140471222316) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575599) (lf 8560054939110678544396) (lf 12953575599) (lf 12953575599)) (lf 1108013067185963174) (lf 3187075)) (node (node (lf 8338730055520019054755) (lf 105560632983610) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 101165404782618) (lf 44535120437257) (lf 44535120437257)) (lf 2007269) (lf 9329049672))) (node (node (node (lf 9740205138888510980100) (lf 589882) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 125351842627684) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 114361557975110) (lf 14698586323) (lf 14698586323)) (lf 3293463)) (node (node (lf 14026940553) (lf 774704905331245084) (lf 14026940553) (lf 14026940553)) (node (lf 9002857884217955877012) (lf 936823494653034504) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 12913153249393756520478) (lf 3244363)) (node (node (lf 1279039888305635340) (lf 1026915280154820652) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1597507) (lf 101165002129428) (lf 1597507) (lf 1597507)) (lf 16712016103) (lf 14227767307)) (node (node (lf 15369281669) (lf 9150503900445091135552) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300426) (lf 101166210138144) (lf 981897982156300426) (lf 981897982156300426)) (lf 16577781975) (lf 1035953267949748324)))) (node (node (node (node (lf 1204357) (lf 10469572636) (lf 1204357) (lf 1204357)) (node (lf 11208532105) (lf 1008926169741606984) (lf 11208532105) (lf 11208532105)) (node (lf 990906280989769924) (lf 8560081973902582349860) (lf 990906280989769924) (lf 990906280989769924)) (lf 17181884606)) (node (node (lf 112711552868493) (lf 15033172040) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 828743704423596040) (lf 11879702695) (lf 11879702695)) (lf 1761367) (lf 3211559)) (node (node (lf 46732801122309) (lf 954848890023739420) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653868811560468630) (lf 8559955859918876213260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876069) (lf 3211615)) (node (node (lf 2080595991) (lf 9150449850652492824628) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 7674728321559367811092) (lf 117111747289283) (lf 117111747289283)) (lf 110620845065368920025317422) (lf 1116978477548142603))) (node (node (node (lf 4630585349) (lf 123156845821996) (lf 4630585349) (lf 4630585349)) (node (lf 15637815433) (lf 1026932872743518284) (lf 15637815433) (lf 15637815433)) (node (lf 14027448523) (lf 1044936279760633894) (lf 14027448523) (lf 14027448523)) (lf 3449251)) (node (node (lf 81605370723245044590002182) (lf 14227996756) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 74771488571400) (lf 11879702701) (lf 11879702701)) (lf 16644833494) (lf 3522869)) (node (node (lf 10256632915856606773254) (lf 8412535047308448284716) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559221) (lf 882782497342226444) (lf 12953559221) (lf 12953559221)) (lf 57731273252903) (lf 3482023)) (node (node (lf 2617548835) (lf 100063074795574) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 101165136658454) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1666396739890462770) (lf 1116991671687872523))) (node (node (node (lf 13221798021) (lf 12080513076) (lf 13221798021) (lf 13221798021)) (node (lf 94569476931722) (lf 117655261233238) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085556881) (lf 7674728336952530599984) (lf 123709085556881) (lf 123709085556881)) (lf 3162383)) (node (node (lf 3288473613) (lf 15301738596) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 792708305905909768) (lf 12282388643) (lf 12282388643)) (lf 14832853197) (lf 3195205)) (node (node (lf 120407060603027) (lf 9150503889449974857772) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144030826654) (lf 882806691430170636) (lf 864796144030826654) (lf 864796144030826654)) (lf 66527500755045) (lf 10469212167)) (node (node (lf 10773348923200854310916) (lf 116555749425210) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532530700077006856) (lf 936833390257373210) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 8121147495) (lf 112157702848523))) (node (node (node (lf 106507) (lf 15033172026) (lf 106507) (lf 106507)) (node (lf 846773498580123812) (lf 1117019159479058534) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134467) (lf 936859785516154954) (lf 14430134467) (lf 14430134467)) (lf 3277083)) (node (node (lf 1543675923) (lf 810733702350274588) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 8560226073697495678984) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1843297) (lf 3244369)) (node (node (lf 103914386186389) (lf 1035922479812231212) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624713411) (lf 936830091722489876) (lf 13624713411) (lf 13624713411)) (lf 61030076604459) (lf 14630469643)) (node (node (lf 125906229436549) (lf 9150539929242110165056) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 111063023042592) (lf 44535388921925) (lf 44535388921925)) (lf 206716307161192) (lf 126450951569419))))) (node (node (node (node (node (lf 286725) (lf 7517061131) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 9150611986836148224064) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436448837) (lf 936856480001851424) (lf 5436448837) (lf 5436448837)) (lf 17249018089)) (node (node (lf 1269899) (lf 12885491776) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 5534653800828964536328) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 936856480001867844) (lf 1744981) (lf 1744981)) (lf 3490077)) (node (node (lf 12013707411) (lf 1116978477548388380) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 6051198665889813790732) (lf 105015777091735) (lf 105015777091735)) (lf 17248821457) (lf 3424597)) (node (node (lf 846763051944411276) (lf 819754093060210740) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1017928978064244931) (lf 8560027921910960783380) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 876621) (lf 774704900767711243))) (node (node (node (lf 1204363) (lf 123155772080156) (lf 1204363) (lf 1204363)) (node (lf 12416508041) (lf 1117018059967332424) (lf 12416508041) (lf 12416508041)) (node (lf 1695823) (lf 7674728330355460833316) (lf 1695823) (lf 1695823)) (lf 2105537)) (node (node (lf 7526974222789667537028) (lf 117661435084876) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 675614715594063880) (lf 16040452267) (lf 16040452267)) (lf 14430134423) (lf 3195179)) (node (node (lf 117110136283283) (lf 1026906484464451612) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 675616914617319436) (lf 12953526453) (lf 12953526453)) (lf 128108474425509) (lf 3408225)) (node (node (lf 6375858207) (lf 7896161325630509187124) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 8560226080294565445652) (lf 125907840311429) (lf 125907840311429)) (lf 62129856913489) (lf 94567329038380))) (node (node (node (lf 4630683653) (lf 12080070708) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279761125512) (lf 8265123246295321624660) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 62128917192783) (lf 828759099868315690) (lf 62128917192783) (lf 62128917192783)) (lf 3211529)) (node (node (lf 1695889) (lf 125358956118106) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 7231862342004387381256) (lf 106114751766673) (lf 106114751766673)) (lf 1558297154224275482) (lf 3440955)) (node (node (lf 819742003734659206) (lf 94565516656684) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684992669) (lf 828752500785184780) (lf 12684992669) (lf 12684992669)) (lf 128108608643239) (lf 3375481)) (node (node (lf 12013838499) (lf 918834387058524214) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 882787996645490710) (lf 44535120453701) (lf 44535120453701)) (lf 2023635) (lf 7516667911))) (node (node (node (lf 581639) (lf 116560447045686) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 1026943867457142880) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329751184) (lf 107764488126532) (lf 123159329751184) (lf 123159329751184)) (lf 3326223)) (node (node (lf 3288604689) (lf 917610) (lf 3288604689) (lf 3288604689)) (node (lf 169328347742228) (lf 936849886690279432) (lf 169328347742228) (lf 169328347742228)) (lf 14832804045) (lf 3260743)) (node (node (lf 981871590588432522) (lf 954857686519414828) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926222913568) (lf 693635708623208468) (lf 175926222913568) (lf 175926222913568)) (lf 66528037642341) (lf 12080701492)) (node (node (lf 125905692565667) (lf 125351439925306) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 828755800259641370) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2040055) (lf 116555749425163)))) (node (node (node (node (lf 286731) (lf 136347495825419) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 1116998268758130752) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082885) (lf 1044949469739221024) (lf 114912724082885) (lf 114912724082885)) (lf 2105533)) (node (node (lf 80999653353768227677749252) (lf 126456722931776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 6272523563778688778248) (lf 7449485359) (lf 7449485359)) (node (lf 186922681532436) (lf 8560226106682844512324) (lf 186922681532436) (lf 186922681532436)) (lf 3244321)) (node (node (lf 14161207443) (lf 1035913683047874588) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 828743704692031500) (lf 105015642742935) (lf 105015642742935)) (lf 7181492323) (lf 3490135)) (node (node (lf 8117414155484147122316) (lf 8412535051706494795828) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55530505183301) (lf 6494019607249497178132) (lf 55530505183301) (lf 55530505183301)) (lf 925741) (lf 918820090991050763))) (node (node (node (lf 1597587) (lf 10469900316) (lf 1597587) (lf 1597587)) (node (lf 11879620745) (lf 136347495825480) (lf 11879620745) (lf 11879620745)) (node (lf 7449747535) (lf 828759099599880230) (lf 7449747535) (lf 7449747535)) (lf 3162371)) (node (node (lf 385041) (lf 13691076684) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 693629111553441800) (lf 1450033) (lf 1450033)) (lf 16711868629) (lf 3211569)) (node (node (lf 117110136283269) (lf 1116978477548781596) (lf 117110136283269) (lf 117110136283269)) (node (lf 1116998273120780468) (lf 828747003226963980) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1099005867797004452) (lf 3457383)) (node (node (lf 35736342749213) (lf 1008905280094470196) (lf 35736342749213) (lf 35736342749213)) (node (lf 1026932878448541828) (lf 1044917583901622294) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7584161841) (lf 918833285130780683))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 1026937270790029396) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192777) (lf 936849888971980842) (lf 62128917192777) (lf 62128917192777)) (lf 3326217)) (node (node (lf 1433759) (lf 136354072559706) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 7231871349203642138632) (lf 3691421747) (lf 3691421747)) (lf 120960977617098) (lf 3350935)) (node (node (lf 7896026205551422750854) (lf 1035922479140896812) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35738356244527) (lf 828755799320117260) (lf 35738356244527) (lf 35738356244527)) (lf 135805726941351) (lf 3473785)) (node (node (lf 15235080355) (lf 9150611981338590085174) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 1044917583901933590) (lf 44535120453641) (lf 44535120453641)) (lf 1728691) (lf 136347495383051))) (node (node (node (lf 1122313) (lf 12214730806) (lf 1122313) (lf 1122313)) (node (lf 103915728511147) (lf 1117015860944175200) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107603027) (lf 1044942878038360132) (lf 6107603027) (lf 6107603027)) (lf 3211543)) (node (node (lf 11879456909) (lf 8264916049926136627228) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759972) (lf 7674728314962298044424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332690034775) (lf 3457353)) (node (node (lf 15944730714125) (lf 981879284283686956) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231151792) (lf 7453178241490100633620) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 13282160193960349040712) (lf 12886040640)) (node (node (lf 15369347237) (lf 7517061178) (lf 15369347237) (lf 15369347237)) (node (lf 120410416439491) (lf 882806692369694746) (lf 120410416439491) (lf 120410416439491)) (lf 2023655) (lf 117656804786262)))) (node (node (node (node (lf 548899) (lf 100066027552796) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 116555346772040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301381) (lf 8560054952304818077732) (lf 121510062301381) (lf 121510062301381)) (lf 16577847487)) (node (node (lf 81000834017453136196747268) (lf 13690830920) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228243495) (lf 630578719320277000) (lf 4228243495) (lf 4228243495)) (node (lf 14832803989) (lf 127550328913990) (lf 14832803989) (lf 14832803989)) (lf 3195173)) (node (node (lf 1220629) (lf 8412634117704157593628) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 7453151215494289850380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15504007363) (lf 3490139)) (node (node (lf 2214846487) (lf 98963160514612) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 101165002440724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1957999) (lf 85769020735499))) (node (node (node (lf 872488965) (lf 11543314476) (lf 872488965) (lf 872488965)) (node (lf 15637717129) (lf 963882477960216652) (lf 15637717129) (lf 15637717129)) (node (lf 6375989319) (lf 909828290939273254) (lf 6375989319) (lf 6375989319)) (lf 3260675)) (node (node (lf 385055) (lf 125358553464916) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 693629114103578632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15034138836) (lf 3391797)) (node (node (lf 954862087049461892) (lf 810742498443296812) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629402) (lf 7674539165976971395084) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1892455) (lf 3162479)) (node (node (lf 87046201075363972919820304) (lf 1035926877858742324) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 47834058006599) (lf 6494019608349008805910) (lf 47834058006599) (lf 47834058006599)) (lf 974931) (lf 981883684142137396))) (node (node (node (lf 13221601413) (lf 125356405981236) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 981902374027870294) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553901350691461298487312) (lf 936849889374634032) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3260685)) (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 8781415865796572561416) (lf 12282405043) (lf 12282405043)) (lf 120410617757850) (lf 3506497)) (node (node (lf 85232590831888008332066826) (lf 8412634126500250615852) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575583) (lf 828759097855049740) (lf 12953575583) (lf 12953575583)) (lf 1108016365787996326) (lf 3219847)) (node (node (lf 1351717) (lf 1116998268757737530) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 882790193923620890) (lf 57729259970569) (lf 57729259970569)) (lf 2007253) (lf 136348770959432))) (node (node (node (lf 1188989885118226438) (lf 13690830906) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 97318390243469) (lf 1117018059967381604) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 12348801094) (lf 14295916739) (lf 14295916739)) (lf 3162395)) (node (node (lf 14027202705) (lf 6715425576528734748700) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424645268) (lf 74773099495432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12913153249393756454942) (lf 3342667)) (node (node (lf 1279038238836817932) (lf 1026915280557473836) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 882786895388737556) (lf 4765294659) (lf 4765294659)) (lf 16712016101) (lf 14228217940)) (node (node (lf 99517413499013) (lf 8043735284817523802176) (lf 99517413499013) (lf 99517413499013)) (node (lf 981896882577490058) (lf 104465953177632) (lf 981896882577490058) (lf 981896882577490058)) (lf 16577781943) (lf 125353654567012)))) (node (node (node (node (lf 1335429) (lf 112160655638556) (lf 1335429) (lf 1335429)) (node (lf 15637733541) (lf 1117015860944044104) (lf 15637733541) (lf 15637733541)) (node (lf 936861435992506508) (lf 882806693040783396) (lf 936861435992506508) (lf 936861435992506508)) (lf 17181819070)) (node (node (lf 112710479093893) (lf 15301640264) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 666607516339306504) (lf 12819243183) (lf 12819243183)) (lf 52232641470535) (lf 3227943)) (node (node (lf 10182981046450943836164) (lf 954848890426392604) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288719541) (lf 8781316788803793485836) (lf 106115288719541) (lf 106115288719541)) (lf 7047258149) (lf 3244383)) (node (node (lf 4228112411) (lf 1035926877187407924) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 8560172037099036901396) (lf 125907840311491) (lf 125907840311491)) (lf 13503521126143398363182) (lf 1116978478823964700))) (node (node (node (lf 1409392645) (lf 125355869110316) (lf 1409392645) (lf 1409392645)) (node (lf 15637880969) (lf 112157703094348) (lf 15637880969) (lf 15637880969)) (node (lf 16040730831) (lf 1071957877524906022) (lf 16040730831) (lf 16040730831)) (lf 3514795)) (node (node (lf 1187979) (lf 136353669906516) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 936823494652723208) (lf 106114751783085) (lf 106114751783085)) (lf 16644833492) (lf 3359031)) (node (node (lf 10256777031044682629126) (lf 819749697295401004) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559213) (lf 76970511826956) (lf 12953559213) (lf 12953559213)) (lf 61029808136231) (lf 3359091)) (node (node (lf 2885984291) (lf 981884780365283382) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 936849887629803542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023669) (lf 954863182198259723))) (node (node (node (lf 7231862348606289805445) (lf 136351522422836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95668988559498) (lf 8412724223781565628506) (lf 95668988559498) (lf 95668988559498)) (node (lf 123159329751244) (lf 936845484885590064) (lf 123159329751244) (lf 123159329751244)) (lf 3211535)) (node (node (lf 5435957261) (lf 136354743648356) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 7674638242969750470664) (lf 12282388627) (lf 12282388627)) (lf 14832853149) (lf 3227973)) (node (node (lf 711654513434574986) (lf 7896161321232462676012) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581121) (lf 101164465569804) (lf 1581121) (lf 1581121)) (lf 57731273498697) (lf 10470088732)) (node (node (lf 11611185315) (lf 1008926169741606970) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 1044919782924877850) (lf 1663051) (lf 1663051)) (lf 8121147479) (lf 112159515082828))) (node (node (node (lf 221195) (lf 15301640250) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 136347495825514) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 114361558089808) (lf 14430134419) (lf 14430134419)) (lf 3326235)) (node (node (lf 1812111379) (lf 9150395794262824747036) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1044909887320735752) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 53332689952801) (lf 3260753)) (node (node (lf 103914386186381) (lf 94565517049900) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161584323) (lf 1044916484389994516) (lf 14161584323) (lf 14161584323)) (lf 58830516477995) (lf 15033171979)) (node (node (lf 8412526040113556504708) (lf 8412697187890150195264) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 114361557975072) (lf 44535388921869) (lf 44535388921869)) (lf 206716307161192) (lf 126451354222603))))))
set_option maxRecDepth 524288 in
private def p22689 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3352666c05919990fc604583f08157021405540a9810a02a2297c5d50a5d0bce2ec82f285eb176417a43f381160fca1fbc08b07ed085e036821684bf022412f42598112096212bc08904ad0976044825c828f01ac0a3414d80d605320a7c06b029d029e04280a6814b0214052414b80d6052a0a4c06b029114d62ea85348a63175429845338baa14ca24dc5d709350bc62ec82f085ef176417b42ef8bb20bba305c5d30c150586043816082bf021c0af4165810e059264dc06d19352dee1568d50932f35a403846a180d61a82324c6490e8a1ac415b858f057506266848996830f0624309818696830d0c13e46af8d5e05b40b58b168d5f2d040b78b7a8d4f0a340738361056d0dc635786a686d70dc4307836a8def1b3c37b46778eaa19da32cc28b01ba343413286589b2f01f406e82690082023a654c089195132c60288cb08cc7012c0768078840f019410340bd8cc602f2693cd27012536562d584548cbb1b84322463980c2020c31c8d8880ef02f432e87550c8a01da6bfc37b1afd34ae69580bc9a5b03dc69646f38eae1bca696c089053603521fac08b07e901d603080748dcb02f4696813e8cc302f432e86610eaa1d1432286e500eb01d41de43f981160fe26c9c06d053a03526c8c3d508a501d600480749b1f0bec68c4d859b0a0fe26c6c0e3086235ea6c4c42900c20dec6c44d8b80c236261e783be9b0f038c21b853d1af5361601280d48ccf199c05e4d83893212fa6c0c061027d35fe2be83e6996f13fc65b4d7d9a921bf26bdc3d10c6b018431a4d0f8cba02f2351cd0f040d196604786590d45350e0308d429af335243584d7781c235d603080769ae703841458d189ae301846914d6f86c20aea699c4ff08b134660308d330e461a8c1028013000e3462699c0610c9a19d46994d2b9a56082233dc6710cf51aae39186aa9a3b022468e426d838a09b26b6c0d308cd1b7e3a286de8dd71b3c3754d279a4e02f232fc65f017932de05e8459196e19726afc0891abd35ae6b0836684db0224136825c9ad3352c0d94d679a9219526b2c47109de131a128c08104a11b163ac86c49ac701840708197036604f4338868e8cb71c04367865a8cb31c8c32c4d3f810a03bc13b8d3e9ac31d2c36a4d5f83960a8c12f4d5d90b6342645d811b10591c4e05e8d0900e5140623485008d871d6438946438c861b0a3a5c74d0e95199633280bc8e0b1d643824d5b85a20b926acccff05c5355e16882e29aab1af436d87531945354e35e86db0ea61802334c6690eae191a6a8c43f01a918ee076863a99e3030c0648cf09a9f01ac0d68307028d073e16881ce9a9b02f46958d0c8d3f1d1434f4d4b8d1e35263a286489a8f018c05e8d2d0281073e17181cf066d35163ad86c29a8700ec0384d418d4e1abc15c4d019a0217fa329c7570ca5342e68582b89a7f01540524d3d8eae1a9a695cd2b0d3d34de0328d369a4f19743aa86508d37037413482b88c77021402580a48c731bac05e863b0ccd18c634d86a30c6218e432286e91a4d34ee33080bc8c6b02f432e86610c6218d432286e51a4f349c03a4d398e8a1b9269bc1c1040d34d61bd84a3078934ce0388005027934c604782b70ca61abe3ab86ae9a5f022c21e80d49a5334a405e46718e8a19c2696c6711a571d143304d298cc6072409e46b38c721aca693c009077d19b63aa866c9a4b018c01d80e11a4701c405e8d099a12191233ec73b0cf9345668a869a9a43067409e4d1f8eaa1a6a33cc7570cf134760e2825e8dc31d543704d1b8d1606d20b1c08702c51a8608181468ce719cc39d86a09a3304f40388d178cda34563aa86449a271d5c334425b8112096a688c6390d45343e35180bd0c72199212dc2a504b5059e04381669a1b070410241678216059a685c0bd0d5a34263aa865c99e3014c05249838b06260a665c1f319951b0604381668c83190436041cf99e21b0a0e6c1cd039e174231fc7090c0218fc3a84d078bba15942fe4d0582a605ca681c70905a218fc35d82e499cf339c3614d0185ca33fe3a486b78eb21ada67ec5d919f912962f183bb094933f616b82f099f7045c1724cf98b760b9267bc1c7006533d60d8850099e71c1c24546d18e5618fc36b83648c87190c36883648d7f1d6c35f46b983620d9231ec6b906ca18f436a4cf18eb61ad2677c2cf05c91c1e3a687068e231c443ad868099db179c30d4ceb8e0633a63ad871099cf1d6c3a34ce589ca0632671ccdd0ba133863428cdf8e9a1ae266ec02d005e146a66dc1d3054e096266cc3410c29335e15182588e53139c1d1841c88d31d2c3a6872888bf117c06384688a5b17542964cd58c46182a669c46d0911334600e802f0759333e1528258999b0bb4083813099971764193833d05dd33260818130998f189c19f8614998b1b9c0e4c73b0ce5071e0e381c90ba1330e08484849983138c2104cbf8852115a03cc06900f11c6e3aa871a997b040c0994cbb89c6109265cc4530dc232de3aa86f8996b179c2f78578996717640f98534996301a407a8078995f07f40f48032995b13ac1a38614995713ac30a4ca9854e096a12bc1cb04ad329e2e08ca589c61852651c5e10c01328623b84790065327e64f858903e626e264fc1ef03e624da64ec2d5069a0cd264dc1cb0546085a64cc4ef08e2131251cc44b089e28e21edc3bb07b5) (q (ReplayFast.packedGroup 6 0x3ace5668c33079630d2758c5e91d5f18ac3054ea99d521e92756c3e118d13aae042808903f20a0a754c08501120b0c0f5827e9d4f07ac17b4ea5867a0bba751c269169d107e20f80cd017e119a740c0cd017e022c0428e809d4313ac2104e9f82a60cda5b4cb7516d205b45874e9d89b23a5274dc7490d6e356a74ccd5305c93a5e0f7827e99cb0d04042808719c935566aa8d5a9d2b022c04384d29d2715642974e8b88de122a3bbc08b010e136c74547698ec61da408d87769d23122c747c2e51d1b1af43854dc1810a009c00d80871b82061a745c47509a93a26042808905053a1e406858310213a16313861c9d0715142e84641868619026f9c4311be51e9674188090b1e1e92741c5830b121e9a3fcc2c305011fde3fb858b0b0a20223fbc7f70b061fe2320c1eb05050bfe2f082ff0c0219043a94e218bb23882740c467084139fe045808708f6135273ec0270192051a59bc17102d62cda71cc33f1c7139ee30983729cf3345c09e41d380ae02a20e8c1d103a6174273bc0810512199273ace2f068e029a739c53f078539c608086e49cdf0fcc1fc84dd1c6539b60d5815e809f013c03c4a298ad6159c5144e6b8ac215942ae8a249cd301746d04e6787fe0ff45894e659c12328a731cde70779398621583cf1bce0f0a72fc03707fe024272ec4c307c9396e02c81369cb318a430a4d319a62195272bc089054a035272ac0fd02022c0a729c1110d81394636983648dcb018c3724e4f80ba00ca726c35d055a392e31286189c930b1c19f809d05010dc614482b706e20942723c289037e098c1294e45887214e41df4e438352042c0a74e4185ae0d141784e3f83560a941ae4e3d89d638ee05181909c730b0c1b94e3783d60bba71ac62b0c2938ce23d84d0827704140af41358276007409a4e3181e211921d9c0a305090eae1d58021076538be07880a89c5b17342994e2b88ea126a714c1f905e9389e1d1849a9c4b17e42554e23867a07cc17b4e21867a185270fc2d705e538761d185329c371c1c3634e198a2a00ca679c07f010638042378cf30e29385e70882e49c2b04ac24d4e138a2a144c0194e118b721802707c475099d38362e384ce9c17175430a4e099ac20d92703c12d05e9381615685a48fff046c0bb47fd8ffe160c3fe433b85a20cea701c07f00fa06c40ba4e0188de1322310c5f10c4137fe03286e91a72344469d800f040d37f604184350e5937ee309841c8a87150c39fc7250e7d37e602b80a69bef0fd41fc837d197537d632986e29be70dec1e88de88e77018c251873b198a05026f8c171011d37be01e80e307ae01ca6f6c4e5032137ae01e83cb1bd30efc6f3c65d00e5379602580a69bc70a846f0c43f0b49377e23d84ce9bbb06a4085815e8b4f169c29c859c9bb704440af4dd98352051a4cbc3610332265a6ebc52b075d375623d84d9099d374e0af81630226133a6e8c263037e35026e7c7430b1a114a6e6c4e90c29372e06785a49b9317cc30c4dc78dd60ef26e2c34505dd370e69383ac9b8304dc274818c9a2b06f46a18d15040936fe2e2860a9b7b0b5c1774dbb885a1cb26dcc06b035a03526dbc5f11b6b189430e4d67806e0f5420480731ace02426d9c2a1059536c61b4835c9b5f036401b80709b5b034c2304dab89ce18526d4c0ef04ee0b2a354c1bf04a61aa40ee4da7836a1a4400c4da5826604ec08382ee9b470ddc1de4b7b835a01ac5bd4da19a4e0ec26cfc207002e0efa188c311061a1742335c66b0ca936766a581b49b3710240484d99827e072400c4d9184f618526c6c031075d362e25181409a371cb468d467b827e19ec0ab4d739ae60d726c3cd4900e5360629582489aff0d742f88d73855a18626b7c377077d35a62c5883e9a830a246a082528e1f01142c581dc8b7b1c3c2de4d358cda3422699cd491ae934c66a480709a5703c420c80a89a4f0e041bf85d09a4b06843964d2180e2345c6844d0f8c4a34362f886188d531a64354431b81ba01041348d0c862b0c542e4831a9a1b01f4698465980fa19623adc07d1a4d1a8e03286a28eb301946954757810636323aac28b1b0d18e621886388c63019c318474d832e34923a2c0e51b211d0e2168d328e830a346b7473d810635fa39dc4331a691cde0cb8d808e6b065c6b947338856362a038c06100e101ce0308072840b0194102409380fa024a04bc07d012d094e040825282af01fc0ab415980fe05621e0c06707810efe03383be811f01f404743bd80ce0ef21e2c06707890f0e03383c284170194105420980ca08220a0c063028104fe031813e827b018c09e43e581060f92048c07d0121025603e809484ab020412a43e781060f9a386c74d0e191a0e3ac86828c671d1431947318e8a1cc234cc7450d3119ae3a2866a8e5b1d54687462f8eaa18ba378c7550e6d1b6e3aa86f08db31b6c36c46cd8db61b3235ec6db0d791a2636d86888e571cb439547178e5a1c5a387c72d0e1d1c2639687088d0f1cb4343472f8e7a1cd2392c73d0e5d1bbe39e86ee8c6f1d6c31b46cf8d9e1c92380c6cf0e011c8e39187328e431cec39046918e761a4236ec7570db91a5e3ab86968b7b1d0c2de473f8e8216f231bc73f0b79006631b80188c6718cc00c462f8c5e00624cbc0e100c2265a684c10100c6348266dc08919b5335e0448cd6999f02246674cd58ba6) (ReplayFast.packedGroup 6 0xb0c1424f398ae614ba71ece3d19453cde0fd853293cb160c4f24f358236209a799c1ef0a653cc60f785349e5f07bc2974f2d83de0a1246fc8df0b0a23a2795c1b102e53ca606280c304be00b40af4f278bce1872792c1b1141d3c8e2c2858314093c8616282849e3f160c2c289269dd733e424549b3937226cc2c189b49373162c2c289b88fbf03943ef472f89ca1cba6ebc05d1bad196603286589cdf11047374ed581ce3baa03ac0e500e939860728e608e77069439d45a78872169a31cc0e50c71289e2218a269d93010476a4e0987a23822739c5d71d9128a621c8e728abb15745144d9b81be366a6f8c03f1be1359e06f8d668e8703a43a1474181ce1d0239ec4310e793bee0778efa9dc700fc7714e7581e239d26ecc10b1bb1388e1938e229d570d0c7554ced8c4633b278ec05503fd3c6e1fa83f308ea3c661be849a9e2f14fc3184f1580fe020419d4f138aea296a788c661000600447314f0f8b9a1552786c5cf06313c2e13186a69e13110466ac2a70b4918c666a86308ecf07043b34e6b80b204e251fca3d147e16342c58a3a947f28f453a8591147d28f62c185870b0a28f2539c9650b1e294a515c5690ac615b45394a27879e3ba22adc55b0ad2159c5154a21944e39ac5104f07837a0a5c1024de581da3792782c04d19793c0e23a84d09e0314640194cd78396335a6e4cdc906b93bfe0858d4e92d70d0c4b54efd8386085a77dc27100ae029277cc05100f11fa629f87e89dd705c477546998caa1a640ee4ef789ce126a3c2c3c715f51e0e3c285830f053bd623784889dcf00e47734e77832e039c372425184a21aac73b4ef385f238fa778c3670a061cac36b4eef834a3bb6251813e896b15dc25a4eeb84d2023a774cee907aa0f5c64a4ee9990e0f646454ee781c201c2772c1971b3b03846ce4ed98a0a3b62771c17101b60242335c03f01b619aa770c5cb09353b7e25f84bd1dbb139c239849a9db72aec55f83c715793b66283861495530f1c5544e09879a382276bc2fb0e6936766ce80709dab09a40494ed38a2214b2768c19b03693b3e0de82049d9b093c64e4eaf953a2e5c1e78b989d3f173c2e484aa9d37038c145872d0dca191400280709cff07043514d37852234da738c2691a15354e6a98d5a9c9b2ffc1e78bfa980f30141e78c069c7b1d2435b8cee9c4f17f431b87469c130f245774deb8a2214ba6f4c133138f17644e34d8f852e363a2abc6b705cd154e2ab85c50aa52f661e58c6a967f00441e2466b82e219aa599cb3317b205bc59f4b3382e205ac5994ddf8cda04f2557c47309ce389a3f9c1bd0fe52a6e1bd83e4953306747384a8b9d36180a544ca8915362a140b68a9895132a24545816f155d2a260b8816b151119ae048866b023d361e52c8ae299ab005c0038de894b7179c66a4a59879e0f5463343238bda0c8c7574a5786ee37aa51bc20b0ce60502505c3471c79272e35b82e48cd3047c3348070938f0d14655497f89be18524b5c1f9101338b417748058a2215522dec5e30b7a129203ac64b0dce0f3c03a47f385161a8a318c631040d1fc62e585cf03a91fbe0de87e98532081a3efc4531b0e1bf23e6c37d07e11f260ce810102811e9e03181a50cc91e6e1c285d08ecf0a44105471782f604ea33dc4dd07d6377a200c19d020205ac33d43df9c12180a012c5dd0bc218943b38db71a1e0ab401283df13da1f343e489bd0b420d6c06a89ef0b0e16044ed43df89c6276c2c389ee804b17740128a7b0ece36dc2f08d0f004a27441ad83df069616e42db85a114ca1e6c4968153066e1b1c36587070e2e13243d384e109c6294c2008a3e8f4f36dc68782ad100a202406a86250b6e12b452984010b0228fa200c40109111e6e6db8d0f055a1684402880901aa1894272850908ba1fbc2daca3f0b2a25fa012c5e110de009427186c8804b1d9c6878625004a10fc28440258ece12b46db835b0b720d2c2c483df1a1e0ab431285b7004a16d400d802b010a1e9c3f987e90b0e1f7c21183890762175430a8489068e1c0c3cd8d451d3d16d631287671b6e343c156835b0b6a1b223f7c0d501e21cba3e0c58714691cbe1a3818d1bda041436046c98b0e22c22dac50908ba1e1406a402581160fe41fa802501aa160622e850887bf1d9c6db8d0f055a165c1a586250bc216e42da84d91cfe38cc6ea815103560f7c22083370d921cbc3f885890b02161c12687ef06ba1f044a089c71c9203523f8c5e10fe2282c76189d08fe31d9c6db84d91c6606ac31285db06be39343f7c5090ece176c74a847b1c66375425684ab0ece343c2208db7055a176c0858ddd061a36e422e80f10ee617442ec86111bda04dc01083f28ee711041c283f28ecf18942ee85df0bc2176c4e587ef0fe2296c3b38a570c3a18641ac835b0b42035452e84d90bbe17ec2c4896b0b0a161c52c8a3708ba027421283a309751d9e2ee85df14b617844e5877306b20d6c3f887ef0c4a176c30c85a10ecd1dce2ed8db48ecf035452e8587146e117452e84c10b1225ac04e8df719811d7e42b8829023622da388c75f0ee6046c3b341758e2205d2765c5ef0c313b2623985f90ba13b1e2db85b91d213b1627285089d8717cc1a98e849d8311ec2554ebf865a3aba75ec18d0316014c0544ebb8a0e32ea75cc2db024e0bd275bc34701460a0275ac0570155))) (q (ReplayFast.packedGroup 6 0x40e43694f0389b63c0a821c6270682175c6e650418696187281fc0e300e540f63048baea07717ec25e50398d8a40d281bc11b19dd40d616883369a9703840d98d4b00e540ce1e58c8e8a03140468350318236123a817c5cd0b8a0c6231bc2d10c6d40b616a834d05f940ae153902983a2097a796c33f1e593b5601f8ed49f9b028c7e64f278c5a3b12764c0dd1d9137c606d8df09cc7188c793415d89be0572694c0631a5104fe0cb813e8e6f0f5401e807280eb01d41e781c90e6e00540028e62953301fc54c42bf858e0afc06a50278c4a409626c8508a047016c66881329e4f179c30c82ad1e4d37ae0f78deaa043013403c4e37868638da80fc5ef0b46186a80ecde30c3d406e08d8d5aa0330d0c30a501780b60eb2670cce11ab540563128614a0270fac2674a7f86ae0d5406a4a41a02629fc2c68a40a027160c2c38a42a023015c02d8186a01f02140458422a01b050c18c500b8866130c54d50098b8e172408a5007874614b2802c513074214b2801cfeb09a9400629a852f0a260eb27ffc6790c8d3ff62a785d09ff70d046f64ff981ea092262cc3a918b13fde28a81e70a5d3fd60c8818d020a396a7f9c05b026d3fc623e8386824707f409143db88860f6a751c3a108ee126a623c60f0321304e6238ea318253fae0458fea9f93171c2aa415d82ba3f22232c0c308c93fbe0d481489b37010c6cd4fed83561b027f5c37d006504fe07e813e9fd30a9412f438387060fc27f3c319062e06b40a4463d8c7a0b8a091c3450245317e2518a9895bf2b7c62e83cb18bd39367268ab8995f056c2684123995e3f6409182f09fcb00e40394fe386323f8608785d09fbf0f341ec8ae29fbb14bc2e685130a2a0bd47edc12300653f6616c82db006531661a283a118b1318616e8c609a57015c69544a98952129c2e84fcb88f63f2a630c2df00652ab655684a315f12eee5dd84a318c13a6e0328e9a98b304b47ea4bc198762ba462c8bc10e6a30027ebc4490a053f5675c82f505b200ca7e9c12d05ed3f462fc847f05be1742750c0a31d413c4617085d09c4b019c7884145828a389272cc4e51cb13f3e08381090ba13f3627584229f97137c267472f81aa026c3974fc9890613427e3c34701463f160f782829f8712041f94fc1804e3f02552cbc5154a0f3c5e147df87fa1f7a6c2c4411b0929f62af8a7c9c4318b47104fc1803604dc0c74f3d8b323cf27dfc21f06313e5e2378f9688bb117422d80d49e0317d42e885171e0129ce28c8a729f7b0e7424d4fbb83c207c40194a038b12280a4bcc9790b1229da7dcc65b08a53e2e36d86509303164c2c2898084a30a241284e8d9d1a1232533cf8b14cd36160458d849d630cb47584fb79f4a160c2c4858512ed3ed6220879b07f11216018848494bb014c09b496994ba163c4b445978b2e324a7d9c10f0295119606884649f63182c2f584b69f5f0d2c7af4fad8aee3afa669c38d19a529ce10785548a63144429849c5938a16542c3893e938b27142c4893a949729cc2c1858912cd027e2758021013e0e9c67f4a499496160c5244fab8b0623aa7d4c51503c614ca7d3c3f51f031104649499f8ada267a7b4c4731ee1063e0438085031d3d761fa8f5d095533fe7b4842294cb0e8c4b7c37d07e5256e10d860a8b6b16d42c385890b06256a4b6c96d14ca16244b7496d8b0625b24c1ccff0b12260a4aec95d1f0133ee2c48583128111ae23585bb19f6126a758c5751d613e162bb8a5a92b30df41fb45b58b6a16342c7895899ff29fc2c789809927188c7c2496d8b1e25b2646ccff05cd2bee6468c9307962bea7d2c8db0b2621024a5c59312953e8e02980ef014917fe0d885fe9f4314540f1852e9f3f17d42e841d5841e14640ea4f9d89b611d47cdc05d1f33016424d4f9788e2257a7cac39109113e4e02e83b09f23128c58d4e8f9d1e123a391c7230dd13de616785e50c6d386629a852f074e38624b0c9610b0a25922fbc5110bee3de27c7c5851f1d35666ac8ca29f1f164c4794f8d811a05e27c5c58912e13e260d888549f0f0c943054f858bce186251dc2cf05c51e6e1c1879a92bb161c2c4895c92af255c51d85930b22256251dc9750b2a28ea7c1c5c709a13e064c085951481255e2c385850b12255a7bfc11b1e9d3df602a80a69463161c2c28a309ef70abc13e4f79842a15527a7cec71e9d3dde21e83f299f333e42464f7583de09f26acc2cf1ab13dce2c1879899e7046c6794f718be217427b7c1b111a13db603c82449e770cfc79d45578aae18027b5c125006533fe67f86028acf159c2b589129ed30fe421e84249e33022c01981311e313d9e0d8882c9c2b139c1d28e149c6b0cfc71a4f65820a04c27b1cf630b0a160c5124f63945a162c5114f61889e140a7afc6231e4d3d7606881469ea7033c0688f529eb700bc01081369cb3174c72c4d6b9ad618027acc38507f13d5e3128eca9eab189c30c4e278a1e17747134f5384be00c41fc4f518352042c0b04f4f8c023d363a486b70e0a3baa7a5cd590c053d2623f8f47820612aa7a1c5710a223d0a798c5771e613b4e2b88ed29e8b182455c4f2d85863cb27a1c5e90aa1155e2ab874899d711bc7008ceb0911358608d881a8bff0d9c6b085fe9e8316fc30a463f8c7e123a79fc5850b0627a271ac5d31c6911a628184690c053cf61dd85409e77) (q (ReplayFast.packedGroup 6 0x390c7f0cf911601390e187814f021a3f820ccc0610e9a1cb4580819503322c0c588830f1c8542c607b8b191d2e2c5458280f3150a03dc58c80d71f2201d2857c147160139fe24e84a31cfd42b60cd8b04996f10b465b4db19b622c3a7e2cb0f04362c1a7cfc59f160d3cb603480f301a93c7e0b4815e9e2f0664146872c9dd302041498d3a9d2f10b458d4d2d85160a445868d2d1615393e6938e4e86132c3c1848b009d0f0f34741cb351639399e145842b00ce03ac063844116362c5c0418b05033613fc39686f91cce0f1c77c8b129ccf10ac2298ef91ccd39fe0a78b009c8b10dc58d4b33966614fc3748d110fdd37ae07280729a0b2c34657c239161d314607585b308b130b629e82068e7b098c15c472386122c3a2b7c539162642ac1e48e450e4615ba37ac37b0e7a1bd469c8e4507920f445898cb115092f6e0408e7e97672c2c71f8b02974b066c58d46f18de21ce60758299079e3c5a398d07316251bc6542859f84662c3a2cec5ab051e03ac2cf82b90a7210ac37887390b391bc62d5828f01d6167c15c8539079a1cc42c9856e8b3f14e414785ab08561ab4378859e80932c3414780eb079e3c5c58480490b4f086c5874049961a2e9458e83cf051e10ac0758b07007601cc322864f0de21c042d3858700912e9614780eb079e3c5c5848b9d84522c3a5b6cb6d16092e0e0858b6f9606068458d4b6d832a37645814b698fd22c5259ac23f161d2cce29f837708720f12597c347199d20e62a48e8281370d1c04d81908b23164441c4b25965e2da2590cefd049506ce07081b295af2b5c133826316492b5e5908265176520ee4fe890b02362672419c83b1026046c4194ac589be32ba547cf1f105920467338b9c901b20345d284031631203620483fd162d200e1bb8e4490030a4468a413980a604e232dc05b0271115632d8454802b00541de47f9a07a17423ebc3cb18111f5607a90208fa720a42c8881e8fa30f3c1e38af28f73007c01883b08f6f06c468247b188e63e7a0c7c12d031d032e3fb87a5019615643d887d50ac237ac3e947b1819615642b2856d1bd620020c7c34509d2063a3c5c1f31e71190604280890c811abe3db878b0f621ee41f0808b010a021c35787d117b605c459a47d18116021404386af16dd1eae27383a3201d1dc60eb8f388ec7139480a442181160214210459984ce09945c1424f8b9217342a840cb8196021404486410f49032e1278e870ab21fe406580c90b3237043078f8706ba3d7a2fbc55907a23ba22ccc01b004e04c404280870ec62a441e88770849f2a3c2fb8ac5019a032c04485590fae0c8c161880d10061f442d288110f56093c2cc8ad718a2088c29e8c2c8faf1fdc56285f70ab22ccc40188110ac61f5a599c0cb017e02140448f870c1e3f1416545f7958a1fdc2ac85f6958b1fdc2ac8ac50a223cbc3d24ac5817e032c5628a8f0ff20b2a562c7f7019a032c0648085011215647968f2f03de171414185a50c1e0d7430d4a9196662db2547c7f71d2e1e92546ca8f158a2a341318a90958b09941338ac49d2f02140448e969e1f172478750ab960e148458950a982da06d256ac49907611fe604280890f4a0cfc3fc4ac39a8a40d2547ca8f158609a456a503d806200bc1704ee189ce0e8c7708e1c975b40f45d64f3787523cda853c283214b03bc05350a38a2a079c70e465d8cba412283bc41301e241da850c1bd213f0a2c103509d883237e27bdc21704811cde0728736849b0d3464e8363049a3dea6e6c5d7068e373284dc30b0ba142667e780329b1b007c6c6509781c6350a84ac0530155234684a88d10b16235284ac51111aa15cc2c78f2f10793e1e2f68f86a12717c430e4f3d8ac63cf2169c2d305c9424627f81b6a11b0184071828901790c6e1b0828d063535e66bc8d42811f05c401f80db011e165477150838c260a02597d08d21062cba084c10502121342847c4e9093536f61908dbca11b05c45974b2b82e205ac595508b8bb21742844c5f514e639040194f1788723c5a843c0d900e52f5e153825e967b189c53f861c96632cc40b7816b16792cc6598817117ad2db65b68b14a10b2dac0b68b7696db2de40b68b6c965f2cec0b58b2ea10705bc5ea4b7396fe2c740b68b72a10305c40b78bde8d33010413486991d9141fe2c7882ea0fb00dc047507b9f9e04c2080c10102ad41e61a0818c97532ea42518ba2a0e7103c8394d799af20ada83bc43d08c5253683b858f0b16253283bca250b0a28b283ac0c301a2118a839c43d12dd41c60af906b803a41aa837c2d5066d2cb6040807f165941b633c868c86e306fc1318370a0d700bc1d75069806200bc1708d26a0cf103c231492b921e15a449550658a2215c42974fef82163fba831c04d026d41860a6814b0186417e00e8078a0bb37fc1df905b8022005c351488b911606c4411459d8b1e16242ce4f398a223ce282cc6630481415e26c84d0a0ab040c0a55053835a0532828c4db1c65413e02e81fe9b7f0cac0f9904f05de183c6df852ea09f17342974e418a2e155239fc12d1c8113ce27981570cf21c722a0c73f0a8133f619e904e863f0c7c67e504f863e36f2826c05d1fd538c62098e30a0973ebc1b24d958a7e14ec63c404981d6365200cc37900920062389c0610e254126218837b0779411e07f819502ad362e0d28d8aa08b) (ReplayFast.packedGroup 6 0x534586829f16220a6c5858333053a2c240e08b8301a6066407d802f1a7a19e412a81590afa40aa0a6cb15029a2c242a38a8500c2042c581810f05522c441518b0b06663f845c1807f033210e433286b305761fce1b08b0485773f841b882bb1dfd151e0858b03021e053458482a916220a8c585833316222c141b08fe106e20874583414d9fc22c6c21d814c886b3f8429f87f31f3d05365c1806502162c0c03f81991a7634e43328d11001e2c5429f87e90eb2005c17c83c5093a05321f3c4c107f1043e21a8b1707ce042c087802f0de910d67378b1f004e008c00783e701aa035c2a38b0902162c0c0cc802d086a2c5429f8b05032a2f6c7fe4e6f804e008c00783e701aa035c2a38b0902162c0c0878199005e00b458d81a10dea2c5c219825f16162f6c464c5370b490f9e58a8547161223247378b0b084e01940858b0300fe066485f8b1f08822c6c58b81a109860dec33386f70af60f9a85fc42702162c0c0cc8b1b0a7e06845ed48c98a8e042c08780750c6a2c6421e84d7119242f685c8a8491932c0c03a8b19087a2c5c58d84c3163e2c140738b0d119208f42a948c996122c5429f88c8a1770564218902b89823f161fc8b168deb0fe41f984dd09a118d60118027001e035c03a80d5087e2c622a3c7230a8d088e21c8223150a01241e782250c6a14e458e4547962a2a04087810d005a085c2a68b1f02162c0c0cc8fc50f922a142a3802d00ea038c58c8b0d087a089458b8b1b163a130c37a8ffd84be2c2a2a3c7c90a8e2a127e2ca81021e043401682170a9a2c7c0118027001e03547e28a85044603d458c4fc5804e008c00780d501ae043c086802d042e042c58181990a8d3bfe58e8e83843e2c1a2a3ca810a9a2c7c21c853700fe003c0a685f50ba2151c58e83d116da18d2662ceef16350c4e58c80f5150a0f446ba41999dfe066458f828f1e590506662814083333bfc14380fb005a066421f844116322c5458d8b171f8a085c17c8e8706262c042518d8b198b33148244313805a3bfc1438fc5042e2a040878313061e2c448158e829d0f0f3c7438a849f8b16840ccceff050e008c013802d001e035412f8b0b0b4a06647e2454d8a9a3ff277fcb0905222c2c1438e6f805a097a696c299163e003c21f8d2c8dcf10b40078eff060e2c0c0a6849d162a0f3c7378b1709864124373872109f539be6a7802f001e0c1c0a68eff21762c347378b1f0532088458450bb851e39bc58f4cb7833632da855c2071a3e19146a14f07834a2c6a326c299094614fc3264eed8be61864306860f0322057a741c293161535e60d1806300ea1914006872d052e0a347968b089a2b00ec10c8b06995f0a846a84a998102098c68545ad8b5a1d0a007c00f16291a9e380845280eb03a4582400f8d4e2c640078b01160a03a421581a9160601fc0c98d79161201940d68b11052e1cb437c8b1b09fe01d454283cf08a60fec05e872101a213dc26084c3162e1c4c3e6803d162501d66bc8b0900ca1a9c58c800f16022c14074842b03522c0c03f8193035a2c4414b8d3b0d3e34e4061807500f20be40289061162612743a0c3c71b45003e7c8800e80eb35e458480c3009e3452007c6a716322c14074842b001e2c440d58b03153235e4584828b161a1a9c58c8b05085603a403a8cae801f1a9c58c8b05085603a403a8a851af22c2414b800f0a7a3a0a353c741161a1a9c657ccaf15091d060618d7916120a2c3a08b1d0d4e2a140678cb100f2013c855801f006a2c1c0de8e55040e1a7434b81dd04c2098c12c8b0a9cab14f458a4d159e0e2c1a3a0c6a70d5b2cd454246a7962a1a9c58881ab160601fc58280e1163606b45808e551dda2c746bc8b09032610dc2518eef1d360724586864b1a8642f2353cd1516022c1407081a9160601fc58d8d7916120a5c7768b1d00ca064c5878b15086e1cb4356823b161a1a9c2c787409a2b35e458482fb052e3bb458e8b0501c23b5c68a90baa17b08c458350bb960e08c45864eed9dda42e60708b049ddb42dc6bc8b0903262c5429e83d120ba0a5c5888eed1a2e35d2136c26d161542de58d9097886e2c527f0c0e7160935e658782271af23f843368b151ddb064c0d681ab160239547768b1a9fc3191484b8fe085770a3c15d5097a16e2c74112821f161a425c58350b79e5a038c6ba83d1162942d61148b08a167138424d50b189460f0a7f0c7c9150935e66bc8b049e5b3a5c5864efd973a2c726bcce97019e095e5868a8516220d8414680e10b4e2c1c6bc826104c6095c5854e9784422c3a15dc5a90575398614490b1161928de1e880bb015e0a1c1bd8a370a6e085c77e802d160e00ec03986450dc20ef424e8fe11c8706b40a74a37815e37cc01d8fc48adf2c4c1bb856e8447088c1158b0d0b3a2c723e4c227161d082e11d8b0e801f068c03182fb001e34ec6a3869f0026082a007c00d001e28da326c20b0ce61f222a7cb0105730c3c588419981022c54033854b163a035c06380c3018a02fc0cc8a8501ea3cb458c8b05161a10ac2d9828904c62e946854199837e075c58a854b163a14dc06b80c700760f440398df30c8a191c3268b1703321a5c3598b0d0512098c0ee82b9215616cc1be8b19081e0fca0ccc0f716323a5c58280f71632035c061803b0a6e02045408b151cc212740cc8293052a2c4458f854d0a9e)))) (q (q (ReplayFast.packedGroup 6 0x2a1403a806b00da2c0485c8b09162a0f44587822d160e06f401d80730c8a1b8468f8207017619ca03ac14d00ea2c7c1288a85053242f458a843904ab0f44318407581960944542800f02b20a8458c80d500ea110458a8b171b121ba46888df300762c1c10c8b091a6e09b2128cd0504a22c6407a8b35163a032c5828069001e2c5412a8257163e10fc06a82ab054e0ab45848b0b162234dc34f86b11e163e7a12bcb1504a22c6459a8b1d0b52167c658856e84ab03d459a8b1d019601a4007853d0a722c2458f82ab1aa109461998b35163a094458a828b08560f3429e8c510dfa34e434f8d9e84a32c1427f8b1a817b10ac1e38d6e80c72c545848063160e094458f87390b3a02f2031c28b00ce01d42138023001e1bc458f8441162e2c6c041837b1d0e42b482e86650e5a34ec29e8d110c8a34e458e83bd1cfe0be412a806284a30a2c2208b1716363a1c0418075084e399c542803b215a1c4a100cb1f08822c5c58d8e8706f6020c0dd806700ea109c011800f0402070c0e58b0716160a2413190ad1532199469d82510b661aac69c8e47077a0efc2bf8e7f0942127c251854316020cc415c4223834a069c2a74065963a082c5868b0f00ca08a4584823501ea2a1458380c5087e088a127cf0901062c5a111c8c9037a0a2c7f090aa80cb2c3c58e90b5163a082c5868b0f047e08d45428b0700760a2c5828fe1087e008c23384fd1636425c0cd806516023b5c3a68d9d162201fc0b48e6d1605019621f80650046003c54081470292088c18184a7161620e466a42238102008c007814716360be484b819b1a99082e1058b1c833312740a4415981ee32ba087cd8f1611008e58a8e4500462c6a05ec6ad1639018e11b8a848047056458480231fc23cb2011c0bd1606008c03182f9005a056458482a9042e2a0408981110a9a043c5858081049d043e71f86271d95018e0ac8b0900460aa40878b01034a2c54251819901f6018c6a380811abe2c2a031cb151fc218d41118b0d05762c7a011c15916122c540118027001e095c03180d700ea3f8458c8b0d195e0a7458f8223057714e41128b1c80c72c4458a80fb021e2c0412b8d8b0ce2056458481a50946018c0cc8d471dd22c2c151864c84af0564584810f1602069458a84a303320be474b8b0d161e3f84113821b04ae2a14583803b00e6193c15d87130dd614dc59f42578452089c58e83d1150905661898b0d162a13ec58f853f02b2043c580800f04ae088c17c843482b32c540878b0101f60a6c14f8b0b16220bec0ac8d8a89f70c4c58682a109f6193601680811ff913ee1898b0d054218d412743718a7e0672189cfe104af043c58081a5162a128c0cc802d033a14fc58f824f01022f5c585424f821e2c040cc81a5162a128c07d86e4833b37fc82d83c4817b093c05e8b1f021e2c0403f8b150332008c013800f054218d40ce80d501ee2c642158c5f1635067605e8b1f021e2c040ce807f162a018c0cc8427088210fc3338b1716362c643758256849f02f458f810f1602067403f8b1500c606645868fe1216e199c375824f088210fc58b8b1b1632095e1bd84a31d0e0ef2127cb15021e2c045868b1b09463f840ce819900fe018c85b86670d9e00bc27d84c109863f1205ec0bd1612043c580819d162a066429f8439049e0c4c5868fe104ae0bec1b88b108627093c58a80bd1612043c580829b053e2c2c58881c105f6193458d424f962a02f4584853f021e2c04007824f06263f841118b0d086b0bec6d88b1086272c5421c80bd1612043c580819d00fe018c0cc86651a220c4c58684350fd22a142a8c0071a450c4e0878b01017a2c245878b15087206740cc807f00c61994688853f045a1fbc5834257962a10e40878b01033a066403f80bd161214fc3ac424f962a10e405e8b090a7e043c580819d00fe066417c875904472c540878b0101f6008c013800f01ae01d406a8b19087a2c6c39d8b16817b2c540878b0101f6008c013802d001e088c05e80d700ea3f8458c8b0d053a364c6578217087a2c7c58d82f9044a2c5c58e85390e7502f685b810f1602067403f8b15033202f458f8b0f0452089c58e8a850a7235ea05ec07f021e2c040ce819900c6088c85b80bd03922c5407d802d0556085c17c8d8b1635088e0a8810f04462e74127422384462c640a88257055215440878b01162a03ec0118027001e152c21f8b1d01aa0c4c322866d1989088e0a882570552154429b810f1602067403f8b1500c6066421582230cce2c7c375854b163a0f34339d0b1163515460878fe10c6a2c34112824e84af3bf40a88b15021e008c013800f0ab2093c1558551084e10ac06a8b1901ee03d412b8b048aa3043c0a88559049e0aac31a8537021e2c040ce807f162a066458782271af62a12127d009049e15442e581148a8f3d541ae4371853e0a945868b0b1fc22f6a199c7c916110aee0cc8c9b16160204389425580e6001c10241598ce61d9a0a6ce971611043e58a810f029a2c7c1558b0902b20a9c58581c103320a8458682070a7a2c741568b11161e042c58183331fc208d458387f306e10566087814d163e0aac584806502162c0c1568b11054e2c2c19982a1161a3f845c180d300fe066407d802f0d3a1a7c33c90bb1a7505360ac869d021e0534586829d16120a6c58581c116d105660858b03021e) (q (ReplayFast.packedGroup 6 0x156c517400780ae3faa002c005000e2c240068b11051a3cb2006c00716123a5c00682f9000e2c241288a85000a02ec02480d7161a03e41478289163e2c2c58a8065193628dc29b8b1714ae1cc2006c007161200445808251150a001402480d70046003c00b8b0d01f20a3c144828d163e2c2c5888b1500ca072c1e88d75001a191469a8b02802f00140088b010092005c7308b0a802f005c5888007161200445808251150a012406b8023001e072c0068b031a2a348200bc04901ee2c640038b0900222c041288a85000a02ec05b80d71a2a01c43228d791bbd00367368ccf0d82137c04d4007961e001402480c11a5a2c641458b0d04a22a1458280d7000e2c1c6a1864f0e0208ec58e83d90b5a2c6a003c005051608b45864005a16e01ac0068007161201b400b8b0d00222c0402480d704a22a140308d23006a001401e803b1a522c4c58382f9017101b60248023001e0204041807f16162c5c58181cb1cda333c36084cb0135001e02480d700da2c3403a835f0c92012406b8251150a01c40358003000d01d60068011160201d4783800780da2c340088b010092035c1288a8500c21cb469d8d231d36191434f80071aea081c1dd8b1480eb0044580804901ae0944542808100fe02c45858b031de63462036c00d00222c0402480d704a22a1458281971a322c3c17c8369002e020403f8bb2802f00445808049160a065c07b8b1901ae094454280610e5a19146ba83cf162900360088b010092035c1288a851622068c0878f2d0092035c1288a8500222c0458881a3021e00340088b011622068c1288a8500c2012406b80170e5a19140368b1300ea00d401d8b070173070c02480c5018209445428023042e14dc7f58b17043e2c543ab8b1c80eb00445808b110346094454280610092035c00b8d2280db0944542803d0092035c12880711509005e5888b0504a22a1403f8b030006008c0078f1f132d00360088b011622068c02480d701820944542802305f2005c584806d0102020c0068b0b162e072c03a8b13209a2c1c03bc13d1a2e350a03ac06d001a000c17c80111602068c02480d704a22a1403a8b0d01ee2c641ea8e7900e501d6036807f1606003417c8011160209445428023001e2c141b08f1f1ac501b617c80111602068c02480d704a22a14030872d1a761a2c338806d00222c040d1804904a22a14011800f163203dc5828b0d1a120d845818f1f036501b6128804908863a5c07c401780222c0458881a30092035c1288d8f15090046008814d162a005c370804900222c1407b8b1900ea127406b8251150a0f3c2158a2920920f0c58f8b170a6e3c245858291174a389200bc011029a19140248011160a03dc58c8075093a09445428b15163610ac0cd8077052e2c3c3738b1080232c5458680b916120a2c03a849d028219143708d1f002206640368207002e0f020ccc25101f20122008c1410c8a2c3405c8b09051601d424e8251150a0f3c58c806d00222c6a0a0cb0d01722c2403a849d16360a2c21b90ad00ef012406b8251150a01840ce806d16320f3c03b40b98046003c391814680ef1984001820a802310dc370804901ae09445428061078a0044856872c80eb008c007814880d742b458d4049962a008c0078049017201aa024c023001e012417c90af1e0e01da031c43d20cd01260248b0900c62c640368251150a01d414582091a3e191435286eb00ee3f84011800f00e200241e2849d02923c1c58040778046003c035c06b033201da036c53f00d901de7228063163201d40248b0905163f840ce837100db14f40328b1e80d7018c58c807500922c241458251150a3f84035853700da2c7c0328e4504a901b603a804916122c041458fe108723e441b8406b80ea0124584828b04a22a147f0806100d62c7c29f84390ffa1544351406b80c62c6403a80491612094454280650a7a1ff43aa8b1a80c701d40248b09051609445428fe1001e1ce403183cf08562c7c318853700da2c2c04482a701aa01ac5808f07049e01da036c0491612094454280750e722c7c031806d16220ab40a08f07160236e40438b6e8283012458480810856094454283cf00ea0a2c7f0807780c201da036c04916120704040842b04a22a141e7807505163f840308023001e01b469d86610d3e127410282fb02922c02036c42b04a22a141e7807500922c241458023001e068c580806d040a1a9468f8645207e00240a4849d1b8d01b60d18b0105f22db2024c075055e0944542806d05562c7c0a08b1900922c520a0c06d05462c2c1558b1f00ea3f841288a85173a2c742d485a7160e374412b857d0d622c5c6a490731bde2c4a036c06d001e050458c8d2f162e2c5458d8141163201d41288a850046003c10083d1163a019458f8223051e3f841288a8500c237f4322821f1a862c1a100c4310106050458c806d00ea3f841288a8504022c740328b1f051e42b4389803b1d05088e11181a5215d080603a8251150a003c06580d5087e2c7c29c828f215a1d5a0a0c06d00ea0944542800f173a2c7406583d901aa09b458a859d163e0804220821716362c5c17c82230612128c0a09049000a1bac327820a84db2c7458a853704a22a141ec80750b66167458f844116362c5c6c48d390dfa1d0c582425785121cf203ac0751619082e1e78dea80eb082c0a68e5504a2) (ReplayFast.packedGroup 6 0x2abc16ac81f0b0e20b2128c3470b1620ba0ecc95b022e04840c482d50236098414b81d905fa06c41a1860f069e01b408b8251155e0d46456858711c10d3e08b85651a0e0f7c3a8834b0e563f5c1a78aaf05fe219a1a7c86505ff17e430e42fd913e226455788970b0e22820ecc58b1146162c0d882d10ad6180c7a583df0e921d443a981d90b0a0d3c1a886830d8a1cac36c8e030a060d9c22284511a82342c19d81530ef50b560c4812102320a5c1a3860f10d2231444e88270bf2054c46888d31a0e1d243629041206906263098117031211cc24d88830b16163443f83a310ed0a46227856d08d106261a18347120a0d0c1a385830311094e285853282430d1c0908819067e048443981190c1e21f40d88e6503830d2c849412183820cfc09085831121070619f889302430b542f0849d04c20d342788ca31cca0bfc3a487470ea603f409f86c50d861afc36c866f0cea327483782fd06c634f468986b3010205ac20082910382039c73b825307c613142c1846f0e7a356409044f1893a0d3416a8ca31cca0bfc3a48753033603f409f86c50db219c464e906f06c61a3c040828902d610040738e7709e206d23a5c583125d1c466f2827e8dab160c2c389a48913160c42d44358b0e276a1c5c5cd0b96050c08a43098b0627e2171c153023610d20f6c1df03da00ca08cc4ad09620a5c1a383430c26183c08c82e30716046c7a785f10c3a0d2c46788851d16054c184438b87160d2c6db438b916622fc43c889902a640d4363874b0c0615b445e433586ca1b4c36a86b70e96385a171c84f05c61c4441887690be2186430e8853108e212c156834b02a60e2c19a835b108a41bc6738ca2871711bc2448ceb0e06351419c857b1ab90cd61c6884d08ba1422171c8470be218741a5885f10a63a2c0a987030e1235143a88e11066d04661a38343102a0d0c2588347103612b414b860f1042209408c8997120d04660aa8119106105566818e8a82330b4427e8f4f023a04642f8861d0ec21d7440e834b14661d243a986b70e0a1b641718ef506ca0d8c1c580e70d8a0cdc19a8155037e369a519c6030ada20ba40dc297068e0d0c19f881b095a21245198f7f111128d62bd885a946712b4258860f140227f441889d71d1617c430e81530e060d2c5614831917e20c408d885e9457036c0494a29869a41ba510cddb19c6057a4f2ca330b0628d239acbe517a62f845d58735156104f61c8813c91b717ec25f4297852e0cfc309860f11b638ca4f1c06d12b510d66708434933315dc79749979e9e206408d8878920b2774482811b1331256e3d888dd0b0a239a4a5c58b11cd236e2f8861d119706ac11647b18b16160c46d42978c260d1c2fc87b085270a5c1498c2a90070d1c1a186111e6e41ea2cfc8030b06167c53648b991aa224c0d8882e900729bc79289308fe71dcc26747ef871204f23f4c1ab1bb51f462f887b18f623b023e4c927136a293c7bf8a788f633774719476788f641442f88ddd0955170e2e485c30b9e40a22b3c567124d1d5e0868e428eab0aec26a464d832a19323a6c3cd0fa11d062eb87b08e77020484647398b963f22398c43115351c8e07b83c28e2710ac3a040b9868602e237bc0f71b651bc62738fbc8dd7136480946e9806e421a373c5f51c811ab621e8e308d5705ac823458189c6160217dc62505f51a9626d8e0e8d4701f4596467f8aee36fa33ec0f1213919ce1a28fdc8ccf0b7c7f145818c5a1602332cb210491198602c8cf68c9b036c8544649851630b231ac26520f918c602b837d082a0eba2d9c0dd1ce116b60d58e568b530f2440145a78b8e3c322d0cd8718e9167e7b388908b3b06c4778457f8aee0eaa2bec3a3200a14b42e58515211e38547b5456f846614d22aecf810b49156e0e28bd68aa3303c3048bfe8a9f084410a85a48a87138c80a44fb822e282a265c5e90a2215c4832895b0aa912862ea8ca4893f138c284448f867e0b0c7ba44398b9e0b740af9002886b046c0b943c589ba0fb41cf8422878710fc23343c18d3a1a7c32986b11d92163434d43bf8b0a252a1d2c5f31fcd0a9e24c82a686e3016c56a42a385462b5c591436980b61264668813686670904198c2a9042d0c7e303861486270b241b943099c3640d2181c19703690bee2f785a10c310aee267816485730d1472c42a780b63d6c1d842a3811a2b5c5d88269176d0a660468265182509b600f802d0265097602d8da084af15d47c342559056094645c811b10b1093e2f7861c845b35cc30e422388663972103c18d00a6062a102cde72091080670981f90a6507de1a181f91fa9058608281608397014c053400d801a28ac0e5856b0aca29c20e5ca2b14f214745158a7c838700c412e41b386863f6417a41a3874a3bda0cec3431c5106661a181eb1b79055e0ab81678b06232a0abc02514c105360178021026101960328b5b1696098c5aa41418352059a09ec11b1a06123a087c5d9203103e61a28e06818327944f140b983ee04bc17a40b7806632841ce908e813703c405240758c263a9417b810700a6061405384e7026501b60f78f3880d70d041b74009885a037c1ff84c302ae19fc33e86f70cae0f94004809080cb01946258267183901961348265182d01263068c46804706ac0c34017882638bc0108f76802303a46dd400f867a0c7a006ca210aba))) (q (ReplayFast.packedGroup 6 0xbf65568afe85c70d0c75342d388820fca14bc07f1a49094606180d108cd080e2eb8daa834b066c0d28bae80d301a4026909883b30c3c19841c1990a365461e41af905e046c42e41898b3200120bcc1ad028d05ce0c3819109be3fb20b2c081051234ea0abc0f708cd04f62e7847708f23eec07c4121814633fa08ec98112f104662f98db482270d6480f40c188e213bc2de400b81820d1c00581131262002c06083470e96044e08c800b0182235c0b9800b052e0304089811d0242054c46741218362055c438411d822605cc0d8800b052e03040b2860f0bf2233c0a98120822703040058884818305cc0b28297068e0d0c257813d0182044c09a860f036204740bc811b035e21d44318153031106be23781b109161c2c38286890e4e1edc281844f110505e64338f87117a15dc0aac58b116d04760d882cf023a067c43c411d88de046c748411381820d1c3078113095e05cc0b2826102f2208440c882b103a11bc2f28155023a06bc381870b0d7e35147bc86bd205a3274286850f1476080c35441af88de3bd47ca83891e6220a20bcc8171f0e20bc2bb858b1051030614b8347104a12bc14b88b3052e226c1a18347095e04d40b2811b027a05cc0d8829716ea18245bf80c1038205e44f0413d852e04641a384af02e6059413081af1242291c4ef8a1d027a05e452f41af895e21f40d7891b1e6a05520d7c8b502a61274237811b05c6406c0d786b50d7633a434387091c02131c3ff848d0866100c0218a2b09f21c6c3284173852e0cfc1a38165001605cc500890913a612bc4fb81d913fe04f44f841d982e60a5c19f83470016280425789f713a624240b281798fde3cc20b9c00b067e05cc507833f001607640b9c173067e12bc184833f02e612bc4fd4173867e0d1c0b288731ac205520b2c343067e21241a1817902320a5c0b2817310b9067e0a9815682e7183c0cf860f0c12211c42a88531f0e05ca0cfc5eb0c1615dc2c5885682f30d0c19f81190c1e002c14b89ad136217c430e834b068e23fc4ce81b11ca20d0c4cd834711fe054c36286c3066e0ce42dd8a350991044e1a1800b022605e424489ba82f3002c1a3829702260f8c2fa8343067e183c0cf89d714020b440a98179107627f416986c70e0e3a2a0bcc33f0016044c0cf85f5141e162c2c68a0713ea05e455741d98b0628320cfc3e3052e002c08988cf110a054c08c88d7036217d43078121a0820942089c1d9033e0f8c090833f02260bfc08d82fc85ff055417ec4af1111044e09083e303b2054c0cf8119022623446708f2a82270f8c0cf8119023612bc45a84af033e0f8c08d812103b2054c14b834705fa06c444c81c102ae044c43342fd895e22f20ecc19f07c604641a38343067e21cc0ec811b095e21e20ecc87d0362220c2ba84af026a2dfc43a81c1889e16bc2ce419f8686211c1a1833f10920d0c08c83e30242183c0cf411382262f543048bde833f095c42a817382a606c44228157869a190c514412187c60a5c1a1806d095e214c060c87b1166231c09e889a8017055c06081c100160484545856d0aca15ac0b9833f141105ce19f806d1409055e0e0800b05a2048414b860f1ab61ad46a2819f02e6076468085db02ae054c169d041066d0766060856d0c1e0a5c09081c10016067c0b98d5b0d6a351467481191aa616dc0ab8153067613242bd8a6a82e7356c35b86d30d72354c1a58172833f0704090800b1ab61af43a980c1068e180c683856d10560d1c1a740c18382002c0908297068e03040cf8d55103a356c35b86d30d761a1c30786b90f6e0d2c17f89be833f0cfc44340c18382002c1688121052e03040ec8153033d076608c83471219067e0ab8e9881830704090800b1ab61ad46a282d1066e0d2c307909280170464060833f001621ca0bcc5111005002e1a38819038204840d8800b06ce35ac36985b91395002e0d883350696183c0ec800b0aae05ce2ed861c801716bc0d88335051a147c16986010b720b9435d86870e5605cc0bc8e0319ea140c0cf842d081616cc005869885a71d243a886830d6e1cac0bc82d30a06102c34c41d983620cd414682610c0632343a487510d061cac0b9817919ea140c0cf804101ba10b42d8840b0f8e1d6a0e0c16502320a5c1a1833f0242183c423885310aa21240a981b11e561a1c36b81c106c906260898b6682cb0d0c1a388fd06861222089c165022613c2090c343068e04640ec818910aa04842fc833f109220540d882fd068e0d0c1c5885900da26e43af438b8686158442e412186860764090838b131e162c4c9438b83b204841a1834711ee0cfc08c8985131a06c42f882fd00da26442b089928313184c19f8343068e0a5c08c85fb022e04840c481d9071626ca234d081168a05ac59c438b8f0611cc24d8ea3155e0ea423486af071511a64c689871316262419788f7130a06c4224815317aa2ffc232816283b3048408b8297068e0cfc30981d908d21314239849b1d460ea43b7878310c20e2e2398c611ce6384c1c584f1828a058a262c33f03b2222419f834703b23582234c1d9067e223419f81d90b16224a200c7c114a50f8e1a3806d151d0f7e2888532869f01b42b342fd8c1e41041ef4251a08a0d920ecc34703b206241688117052e0d0c412881d04a220a417e8821069e01b412a434f88de1594713882c85fb) (q (ReplayFast.packedGroup 6 0x7841a94129868a371417b81290ed10d4e1a285e50ed20bc21a8c351127a161449f43518b12164c4e6419d8bf6032c2ac835306a200344a9894f0bc2244c7fb8f2f196617342898389033a045c44d863f12810d8e2ef85e113910d461a985590ac20d447b1836303de263c29a436386c60d461a985650ada15ac53885610ab2243c0f7853507460d422b0c3531226254c4c4894106a63d8c0f785590a6a0e244a88561129e38f408b8a0b130d25461a9894f059e25423f9c4d90fe523de47b827c92a70d4c2b6856511c5254608d8e8e92270d8c487c56506a624822b0c90f0ac2244a3f9c5c50fe5253e01289c10ac2270a4a0ca150ac228620f4c1e90e111fa63f48db49237144480349058a22401c2da48d787420b6444d48638bae218a373c663048917de2fb8e0915da0f4c57a46c39fbe2b9c1e88c748d1303c47be43538d1201b41a983628d7f17542a14661909a056c116452f9b6e16043bd43638d7e160c2c7895086a70d4c2b681d70d12009464f8d5913a216244a0435392361a2215ac4d90ea9090e16785e11efe3a644938117141628f208ac6250d8500964cb85f30d12156401281ef1e5e14d446b85cb0b9a0e8c37384e10c4a233c08c87f31b9a058c12184990229009601286e706c60d4c15a436382321b9a15ac689132e254c27081e3019607d438485f30baa1564802901513021d2c1a48125120a126a012c689132e246c4a985590dce04641a9834b004a13844c485d501963e84297853511ae405433087090b9a090c1a48125022a054430087490ea61b1436c903513160d8c4ce85610ada0ad44a7499d93da15944ec498b93162752373c6e7207524162ea852912091fce2e587f31c95266e1a38e0a932f1b9c4c9c5fb0975009637380250bbe17742b68a1a93233f3c099440193ca1634200497b8daa216a490c97b1241263e1d1898786a215942b08986931b17cc30e4243860e0c3c121498b8ac215b44f94953864207cc70f849912a526264c48561133d254e0f98952930f261c5164989936e15944d0498589ca26124c3c587142126163168cd8869f0d3c26748e183e636f2373c6890dce26142b0858311c1261634486e711c61594451497b8b06163c4bd497d91ce162442146e78baa156428882150dce3f444be498183ea078c019497d8196156479c8fa103ea00ca4bcc45b0a11254e2ac85349263144c28a889a924329ec2c4897c923714447494661803a0ea446b8559200a1754065852d0b961714330490d824a423a484c7c70a59234e41581b111a5241624885d091ef3df414048d78196156429a852f07521f1a393c535073e1c9a468ccdd1f9d233e2f9835b0c3911b62368636918f161c45540a9803a02a2462c4730955081e10380a920f122fe2cc90711e05135623a84db0eaa041426a48b58bae11d42e848b3809a126a456c00b0505226e09788ac8cc3198424d43bf877e226a344c6890ad63d8a344c68911b922b609380328dd7160c52643ef899e1bac79383ef1eed226e50189488d1315b4344487d82060c6243dc2c31f6d21e63338fe690ef0414099413d831e04f243ac34710e7028c275818c90d318b4035486789c6043a432cf5f03563c0a0bac1750991218e239881890c3068c019485f857a0b1406a4859a0ea08b242ac4e70bae17447da84910839214e1858240909f1e943bd484d9fda36d2425c6c120f11fe63fc83f287d30fa40ab484989f633ba2aecc931cc615743524847a0d20eba1c5c35907151aa61a386a89077012411680230c3920c60d684aa8487091c1218051104303cc03c481b9d8a03540788dec8f0703442d247038e062072217c783085d0d963c18364869f1e0c1a746618f06198209ec783027907b63c181ec88731e0c21c45ad8f0616b22bec7830af907de3c181f683671e0c0d942018f06080240cc7831e01205e3c18d2e800f1e0c00348038f06393a3f7c783209905663c18158816f1e0c05b47c78f06384a3e0c78316791ede3c19088857f1e0c15f477b8f0629fa339c7830ce51dbe3c18fea82471e0c09147698f063f623aec78318b111763c1845c8e9b1e0c7ea474b8f063182397c7830e5d1cf63c18fba8e4f1e0c70c470b8f063c6206ac78301a900ce3c180328e131e0c65047038236212a1c9c393112d1b8e2c2858b14591b4e82b8fc309a51b467068e4a8d8711ec6db8ac51afd1afe4a9858914591af631189c68d77374c26946b58f0617bc17d8b3c8d5f097c5eb82a50c351aa605182828d13162c5128583144512160168484815702ac75a8053093519d60d8889c8c8712ec2f88e331bb23b02071c6d10a0501de07180768bcb1e0c0948fda8b8703dc6c945bd820605222dcc3cb188516de2878f3c8b671394710439586ee0e522d8c4e31c41147e316834106e50bd628f82f48b5f04b407c85cf211d16761e58c0a8b33136c715457b8b4a18622b3c42b0779155e3b184be8a3f173c24d43b3868e0eca1cbc58b072d142e0968345211e173c17844f189e22bf48198c9489f30a942e144f1944e1d3457c44c7a0a63d7a262c4eb084905be262816f02da2df2262c00502d62d0a246c263168d11660058284885f328424d43e38b0629da1ccc6e30dba0e621c5c625203d0d962e8834f89061204019433b885e16ac22c43378aee3e1a19ac41b1bf10bfe3558fff1dcd) (ReplayFast.packedGroup 6 0x2bc43c28af6911313c47b14329867a0ca4315837290ff016c4c8487b80b60ec2437cc5518a60f2c56c4841908212ea424c67f1f6d16e62dc884890af2b2456583c7158d21265698acf078e2b422dcc5b907aa0f3c62045b98b7231122fbcadb078e2b72278c5f709e10db61ea83cb17950cce199836c8d87086c2aa43138c5a0c4a28cc6c30a3116862d0885717b22b9a285c499073a142a404c33d1c4607cc424880890db06f41e0909e8a332bac64083cf18f107de19e83290c5607da28bc5cd0a2e146444d82f08da71364369486b8892290a42bca59078e2b82428c2ef05e2016465e48498a56235c752484580b60dc401781328c7f1b0c4cb41f78c7e07dc10185b483ef07dc4b541f992d607e44c782f6908319fc194862b067a21ec1b948379e8a2b0226fc4df1c1520563e3874b1ce515863d583a30ac11d8e77087ab0746139c7518cff00aa10bc85180a5018e03c41fc87288e4b1bc42f984d91c961aec22083f30da61b9e017815e8dab17cc72546a987661aa414d90288cc30aa4310c2ab0c351806479811b12c917864a2858f13dd155e77083a3214607ec21741e58c4a19820d9c1e50365143e1d185988a171c24178443583ce14ca157c5110e81048e285818f0742048a126cd611111090e7708e1d025304ac09287c6817302e4436886f017302e41a88243017206742f085fd0ea61b643a486c50252002c15781eb04990abe094800b048602e40ce85e10bfa1d4c36c87490d8a1adc42d8a3b03ae09361268880848702e4448421399ba3dc207cc8d1026502e621a81290426243c12180f904261904094800b03e602e41d483a109321d32109c435033a17842fe87490d6e0abc1098583035e33bc42e41af835e22f2109c19d01f20abc109812903de160c256800b0bc217f43a486b70b0e155c47e850f0daa180408b8aae8aaf33bc08b8aaf11610abe07c82af0bf6155a157c2af086b160c4be42af8426067407c81290bf6002c0f785e10bfa1d4c36c87490d8a09342ea8763097e0abc2c184348aaf07a41a285d50aad0abe23985d50f562abc70a83a3024a3ea43e382e11ee1084e2c1889281f33edc109890f01f2121c09482438bf612fc6db86250ada03446bf42138b0a03e42438583048503e607c8585116d03e610980f91f6d08062d2862081f31784094819d0bfa1d4c36c8f230b0a03e4256890f0bf615e40f5834310520d9c1578b41050a326c37340f983d624f40c7820101f1084e10983bf033a17842fe87490d8a161441f8ecd10fd084e0ce85e10bfa1d2435b82130b0a26a467781170ebe282c5184213825206742f085fd0ea61b643a486b70bf60cbc79187250b0a231c4d984730bae002c0ce85fb147633bc0eb81171312068c25680791052300c1b38579055e17d4109902904f91c960ce85e10bfa1d2435b8585147e212442b41298252264a31bc95f0776258a14ec29d042d143e7c4881488d724fc2c789d086a321042c788e685eb163c53a41e983e607a2174c27d050a326c82c420185d228fa094c90506c606742fe8201126204a43a4886d0d6e1d1c422886b0a1e0d444e284e7074611ac31b89bd0b1e24e2094c5fb097a080449889a50252162441b412989c20bd41008931120a0d8c4d2819d0bfa161c3a787251242143c09489a10746229a094c85d025221424d2c85b10823e946ac8e3d03ae045c7708595115d26863a486b70e8e11ac7bc48a7914e04a445847e99c3a1eac3f4493184020bd40f987a50b6a38743f4c9311dc10bd67db82018bf612f4100895b03de24141b182f50fd221be2c1886e8fd313840ce85fd0e921adc2c1885d059e238c713858708d60e8c45842f590b621b471e81171dc222bc2c688e68403256c2fd82f5097902e61a18eb9040214cc2e680b885eb07bc27082f503ef0e841d4849903ed0bd61a18eb9040204bc17a47098b9e1c223aec6250a110cee075833a8c6b036431a43858b960e122dbc0e90b6d07a63ae81e88eaf17243f441e9831e07a2378c625119d13ce186875688ef11dc37843c185160f0221cc2df087106860d084f283ef3aac0fb4299855e0a624cfc0e71e2d00460cd8010801306840044385870a1bd22dbc19b2121006604180188afb1eac2be42019d560802094c5e30b6d048e0918128923715cc48d4905920a264a4cec75f0b0a3572414c8291ede2232482c9e31f6e15cc482499798de31e41e38c80931f016c6d2475d831e1d724c5c38d19a63bd452a421384260af41204989813a3c824c3c0210142016c67f49819922325c1e58afe92a707ac1a182e31c6e0b644a88da50142250614289410505254635483b312830af412f490f93c62502174c5cf05d2243a26ac4d507e6034409d8f028973150c25c47e98b9e1fa482b455397ae154a452c391071e22924a7c663050922fe06888be92831e2c7db44798b9e11e423b873d05e524f61a28fd29227173c487c6f10e112436312847520ae232c6da476991361cf417b470985b2226c0d187688b5f13947fd810520f1090e53a8a4f048626d20fec60f04f907a609685af211e07f40f446838c4a3b1231fc203147d18063008d6b0e920abc3418f8d0509179680e836e8bbf10fc2a3456d9b6e3814687456b819615642e38a730e1115960d6861c85ff130c17f43638bba0d8a2b0c5cb121a1f1a1a9c12903e2))))) (q (q (q (ReplayFast.packedGroup 6 0x188c33f844b09623d8c52d818f0686043c1748201047a1c8c2d0418f823a032419584af027a09b431185eb0cfe003c2ec81f701f104f608e832b05c62122064c59d01921af408e40c9823a0324097c1991091032606484b7023a19fc2ce862310ce3eda064c11d0bce003c064813d023a124c33f844b025e167431184e7021e179c2ec820305d617441ce855d013503262f38623019208b209ec59d09ce0474195867f122611e40f0412d95be20442fb412188ba330208ec12d023a16740cf84eb0bb217c430d81eb067a19041d986a9003e00c40d98953047611ec339887b024104b608e819f068a16742ec84b8823b07642ce819f03d2063c096813d03460d1423b811d0e99078617981e10b65067e0cf861b03d616740ec88eb07c60d0c3f481f884031834686419f8b3a176431085f10cea067c26e867b08f638cc51081ab019e08020cfc675001e176430d83430b3a150c19081d911d6162c0cf46758bb2186c1a1859d0a8607ac3f484be8c43076447583e30c3616740f587088c3707644c145c99cc616921a9c0bf00f10ad61a9906b056907de02685f103ee08b22ceca3f03b219fc520421388fe084a198cb31210a001210bc217066218820cfca071052067a224cca904b6186a0cfca63125227ac0cf89ce86d70d7430e420b84162252108cd4f0c39058e0b181ab0c39082e442834d10e1076600781d9033202e20f9c449112d07664878fb703e616d43f4859d11c2184c30782d70642371470f800f0be6084410585331f520dac30e85c903b217ec33a84ba813733fc029809b014a10740638f5884173edc2ce85fb0b6a07cc1908e1f00b60b5c2f987e91b8a176443f8133041607cc384c7e9097519d62e584aa8417172c2f98f46807700ec105463f8be212ea2fac18917010c5e1c68391122d08462f9835904220c5a2e4c3191e0a09022d9d08b093614ee1c0851a873b0e743cd853b013637ea2d8c5b10b16164c4a345b19286163c4f4459d801e02e22a9cedb180e0f542ce453d817223921f1c58b07c5145e6af85528a1708e4388449f9f5623a2226cac501a9112e24c8844884b17d425d411d83d6047220fcbc715560f2c5e6429d9f420a721c9c8990726227a1faca670b26162c4b943e98ede33021b5cfa3059603dc212435392b222fc78d42ef95720bbc5fc433d83d62542199c0b914810ca6010803101160d941fa424b8896092a193d0a704f90a76125829d048d0c8e51c844c85ef35a442141f7819e030c0fb42f19db21682177c3cb17f50b2633a8886858303cc14242498b1620a2118c8d3111d07de1658f7a82f3117c2d040698b1e164c46e400f864e01a475483530042003c19e80790592189c1b9406982f2003c2ec8ea9199607cc71185c90b9a0b64034804d13220e8429941799f6e003c19e81eb0586253a091cbc9078e2f3a007c33d0bb2003c09184e50c5a1852091c123001e0c9c39f8cfd097e0bc41914123801e16cc7548123001e0c9c19e835303d60b0c018893d02f1048e7db867f001e0c9c7db8123097d05e619984be80eb0e3c1c88954801f003c3168327067a01d41b94127893e0eaa03ac075001e07cc45881270b620eaa093c00f03ee0c9c03a833d04620c4c0f985b11ec618fc231843f1a1d01d60078327024e0b0c03a4127867a18b41b94075864e003c458833d05ee3a942e685c90bb221fc2998fb6801f049c33f8327024e003c7db833d1c6a07ac79d898900e9049e093819902f10866042808b083d05e6093833d11c23eda093c4bf001e0c9c0fb833d1d52142c76f812702f208640f981e10e7a15e412482c1059222241288147102e23142e28ff084330cf41938ea90a1607dc2398ea50fd2173416c87091ec615e41c3824907d213c20bcc00f064e3aa419e850b1dbe049c09781f708e6176440c85f502f23a12007c32703ee0cf410c8cfd05ae17e400784af064621447df400f84320cf4470890f0af20864007833d11c2066422f82ef12990bc6118832884330bc4193821903ee12bc22f867f03d60eac2d0894c85e30c9c10c81f7067a0bdc75285cf0bd63d7c1ab86a10955086610c84be85df235c2784219864e0bbc160821905e20dac0f9845f0a790dae752824705b2085a178cea9101215e210cc45f04320bc43c583ab11110bc622f83270ae60b6e1d588a684333aa4177832703ee0cf428b874105b60b643b4802105e2086411887b685e30cf4193845f05ee12641ef88a685df12fc19381f705de0cf4178836b02f30b6c0bc88a885df0c9c17782d905da090444882ef064e0bb4125845f0ae63d8c24c85a090c70f2c61442ef824e04bc754832703ee0cf41778ccb10c607842bc824887ef3d7401783f691af126481148d59db2117a2b6cd0f087e15b2468ca9115120f2c598800511a205b45b5481187aa0f3c62d480d901a20445cd48d196ee0f2c5bc48c7805e0ec2454c5c9118911365178a13089a287a44dc4e909d60eaa2f2c77b0bc9225e4518897089a2272124c24911230cc41b5444b8a960902224c44911aa112c454484191222b321b6caa506da226a0fbc1f7108222c62708e20914f16847b1489b95522a9a0fbc4bd03ee210229ec5191ec51126224844f116114ee27384228a7314e429d853d18f514e661a8539187d0cce3158eb10665207e2c6881e912330d41e78c388f0b) (q (ReplayFast.packedGroup 6 0x1d540ad878507d6217a3c2c4eb099d1d567e3834710e6282c08287418d82030c0688f531d42141c2338ea083db3cec7ad81ec8e1714ac1d546c389c618942e085bf09a2392c30e81ab055a1aa622e90268ceb0de420182231f160242336c4991fe5048e336867502462f4233ac3c9079a2f12336cbcf17960f4c5e146678c122f3a2fac491076106260c485f48343130c0d0462d8c5a184c2844659868217543138caa84d709ac1b3461b8bd21d021c5c5110ae217a436142e78e0a1adc173435385f61bc41c580d48603006c1a941fb86020cba0f3c1fb03ce00ca2a8c5d1038e04443f7443180ce020c2188d3a8a370a2c7674439940a249c0d88a68885323c44b881b1129103e602e80f888232b9457484c31565085610a83c907ae2af20e2c1c5019207fa05ec409197202f21fec0c501860d7206ec0dd02c90f0621483fd0e89005633686e1094610dc00a8eee870f12140e342cb8822185214fc88b1181085660283d1157508363cd8f76833318a44334179803a231a0b9c0c51b5904ae14f8cec8183188c2f380c106d50496544816f079e2a42060c0d10b9102de5af8a9307962d72055c579001a300a03bcb97153a0f2c5ca404d85160f02003c007097a01163118256800f3d8c03b8007008a12f42f985d900ee19d43118f5f096e0a9c1ad8359025604942de8033205e0e1c7c0857a808b17cc25e821500b2013402d82410b4200263918c92800f17cc2ec8077097a12dc2e9867514b63d7c003816909d2423c0048663047a08dc0288cb1030e06447f78b2f205e199c05b81f305f230e462b8b9918462d8462780450cb1002603b84bd0cea12dc003908f09d23d7c1ac86230ba617cc2ec8f631d86002483580ab018205fc30a40c188be210427480c11b9a1aa2060c45f05f209040b98347165e07cc1658ae71846313c06b8800815713a40c583470d5209040cc82ca801319d42e985f30bb2068c40480b6800f01dc25e8f5f06b619d42e984b70be6176400380090b32136c106805120d610e41d24009897a296c0038237047a198c76180770cea17cc2ec80ab0012184c14289568013117c33185f3097a188c0b18b2514b6156425b8f6309361d34028906b01860e940a4870b059a002441480c1105500265928b75175a2cec2a88c0117aa2ff407e8008815712f433a85d3096e17cc106400780ee12f433a85d3096e17cc2ec8f6302f2126c0558865041a41ac3aa815f0fa6001c592417989ce12540bc40ab897a188c03b86750ba612dc2f985d90936146c02b861b214a02ac6c882408c37015c2f9867b1085146e25b8077097a19d424d85f30c46058c7618f63164a146c22f906b1c9a0e94414882b059a03062868825104e0304411451b8be619d42e985d9041908560a681310e9621f2106c67b0f0901de25e8fb71ec6296c1158225043e083422f85a1054e206403b420d842a12f425b86230bda174c10686e70cf6186c249851a8c37085425e84b714b6087c11586230bda174c106861b0922146a30dc4e70c351e1640488608c37186c3c24843901200ca03bc45f1d5e0be472681f315ce315c6118bbf01fa065c03b4819861e3d7a408c43f1925146e30e851b2135202616f8ce28fd308043dbc3a30a691e2e77082008f0b017c21743c187823b3a339c5c70ce51dbe3068e7a805b00b400e81fe8ed330d421b8c3a8ec72e645ca83c7172d1d3603c8ef911651d062b8860a886b10d44a045c98b92324a39fc33115220f1c0b7c16f17ba05bc59b8b708e7b2bec3c283cf07aa322221ac51508691c4626e8e348e1307b413f467f8bf219fa373c5d30c4632b2364c629066d1af60ec90268d5f099c62441298a4a04a2354c5ed095e176433a81ff209e3e620c4c005031209a45c74699894e0c4233fc2df201919ee0a684768ceb17b42e986738b96173c43c46418722268a310cc25184e0f3c42b4323864629bc4358a2e8c37028421741d98de217cc0ec45f7803600ac1d8900e8bb300b416e820d1fcd0cae195827c8b6735f46ba45af80a20ec21f7c5c707dd16761208ef90cc6108a003cd8d20d6001a103cd911fe902a610380a90d81157647982f312c9148e4b382f311e9143e2c58593126d13862c2894a89ab002c1a441f183e22502173c11b05ce148c67c44b9915622dc1c6889e872722941c944798bae3da2235c62d20490e162208384889b22d442a444b81d232da200c6e71eed0f8e2f88f5487b706440828fec867b3e0c7aa42b599ca13941f7844c84db138423a826d056a0cf21ced03d0f350d461a0897e869f1dbc1a743438c4a18646f08ec483e3014c0f842d5880225ec17982d48253172c094908e86430ea41d08814815302a4190420789ca0d04103433d84da1662195cd5f04810c8627285af10950bce08d8ec71e9a17f2175c11b1d1a40da174c967206e23d2171c38907b509b60a684d48403080436488e68403160c2c688ae83f3294452283bb143107de0de869883e30c9c0e580c504bd07ae67d846a83d325f42c1835083c312140e641d988ba0d646da41b38b9617c4255419f887e187a0ccc0ef030d063e0e886ae827b143c3b1412f89c23a8a08ece8b1495043e1ab815e8193243c06440f980ae2502064c11d01921af42ce40c9823a04bc08e80c9095e04f433f85eb0bb2043c0f880f8821f0474064832b027a) (ReplayFast.packedGroup 6 0x52434c8c350ed20e140338297051e30fa01dcc1118662a0c290803b0292052c06886730de900ee023849d186a1da41bb83c91b461c0c1cc4011819204d2001c27104b100060008b4d01da2b3403080ef185e30ec5fa819b01ba30e427f8107085a000c04980d7018635dc322864b0c9e1a443808e5303721d0c5f182b3052d000661d8bf501ba30e427f842d0126035c03e80bd08a61bec37c86ff0ca61a4401d85b701220004020803700223044566822f185e0ac404a403b82722e245fa8107018605a40b6803a8273037461c8c3b17ea13fc216809301ae00fc0b8816118660dc47dc8090820f13040a781c517c6041c5a6816d17e9041e00185cf0982071426884dd0c263c0c5f1814f02d22fd40b58b89020e425409c82ed05b207c20e2c14f02d2000c0618dda829f053c5fa4165894630d20b0c4091f72366a0a7cc3b0336037461c84ff01ae06d461d819b01ba30e427f842d0d161c6c27b40f38d2a06d205ec0dd081630e201dc16117c5000e06e8c391876000c27f8bf4800730ec61a8003169a2fd403e806701ba30e4216809301ae031c01d80110df2114c1fd83ff08120af461b403b8076037461c842d012602f456680f3185e0a24615814f0dfa1bec69c86f30ca6059461b837b07fe412411183e509462f8c26081411769059606e8c3902ca3b242ad8c1082cb0fec20482d306fa30ca0a7c09301ba30e406b80c71506114c62883fb07fe30f41948c36817b037461c842d0126035c0b286fd0816114a01dc0dd187210b404980d7187e00ec61780f3159a02f461b83ff038a114a05ecc3f007630bc0798acd17ea019c04980dd1872053c05e8743038b059437e40bd807630bc5fa819b01e62b3406e8c39085a024c06b80c70b3602f461981650dfa1c7c22984f707f613043e6416581263524374414f959a2fd403e80dd1872024c00886450dd100ee03e806701ba30e4049828f0b56112c5fa4003986a019c61d809301ba30e40778c2f17ea000c61b8083007630fc14785ab089500ee61b80ed159a037461c8c3b0126053c01d8c32829f10b401e87de807730dc5fa819b01de30bc0768acd01ba30e406380c5007630ac14488c90c7100ee02b8c3701de03b456680dd1872053c01d82731b02071201dcacd007630420a7c0dd1872031c06286450dc223246c4400381de30bc06e8c39085a024c06b80030c8a193c3708701029e114c19d837507f60b4c61f400397ea066c0778c2f00ce037461c842d0126035c0638a830006114c628833b07f630f461f8329185605941c18d39029d0ca63b982d31e1215241944383818e0ddc15ec96f1865053e04980dd187203bc617833b187e10b406b845307f61dcc5fa819b01da2b3406380c315060ef4399849d094614dc5da8f0918561cec39084f709820e0c1f885d1005e17cc0a7400397ea03b456680dd1872024c06b800301de30bc063828f051230fc61582bd07e600c45eb42bd81da2b3406e8c39082a1cdc619400380c21bf437c8d490022000c039409381ba30e44208c3501e603b403383c7079a30bc5a68bf5186630f403e82bd0ca2024c61f828f002230ea049cc3b17ea066c049437181ba30e406383fb07fe25bc61b42bd80a20af41fd83ff186e0df41b883ad09322e2215ecec9046e3042049c0dd187210ac03382bd012630da1b8c3711daa14ac608409380a203b45a6807d17ea03cc61780d7046e30440208269074e19440498df11b2e0fec5c4816911ad0e9e1be80dd01ae2a0c4cf872d18620a2461582d31e1213e42a485450ae611346d042bd80a203b45a6807d17ea03cc61780dd187210ac03380d7018e031454183ff046e30440208ec904d219443ad899f051230c461585a509f2185c2b988391a4e17d206ec0f101ea2d345668daf01ea2fd40788b4d01ee30bc06b86450c8e352432982bd073e023c5c48acd00c200dc03e8c351d661da41e8849900b6267c06e8c3d186230ac1d38c111d92365c1fd816902da33447368be2874f1c2c29583fb038a098404942bd81e22d345fa808f057a2e22047c6470ca6023a15ecc35057a30fc06187690c8a1b841d3849d187600542de8bb4874f0ef46d1904906ea30cc61b840f05a50e7e0cd8c3a86e30ebc1b883fb1dc62e2215ec0f7185e0a3c07a8acd01e22d3401b807d17ea035c61d843b033635c20efc4fb151507560ef81d484fb0ecc2ad8eb684f317a421240c18baa01b40f782791fee3cbc29a85c5074e09f41e2839f066e030212ac2550ac61c0c44c40c18182085c06282bd1ed90e7e3db839e878b17540f782790a6a3fdc30a841b128109f619f82c307d509e62bb8279067e133213cc3c50b8a18642bb83c50a4a03242ea84b5194a144c03684e3073e14542e285cd03de09f410b832f121a33fc7da8279013a167213ec1ef078a14942ea8ca500da138c807851503b209f465d44b58aee12d400584bc896b15dc25a44cd894212d610184be84fb263413c88cf06b23fa46e4827d0b4a110421f8dfa87d7185420d8284878b07bc70e85770baa12fc652839f801612ea14dc5d5195a3f1c1f58a0b068e21cc08280870146175414d81e7073e0f147e6879b1ea6394a14dca0b068e21cc082874107660a6c1a38873010e282c082872704860fac05185d502b640a423d84cd024212d21f5c34710e6021c2e381ef0766))) (q (ReplayFast.packedGroup 6 0x14dc6f08c3f0b36228a001c0af006e2e240258c33008e004c61b8003159a30d475982048007000c5da8013006e2e2400c80fb01fe2f8c0d481411bba3f2c0a4401980062ed40488c2f045e304405a80af009630cc61d819b002630dc01b8b89000202246158293052a06fc6188c3f00322dec3918691010e021427e8b2b036902260018bb5012230bc0258c33002630dc01b8b89011202f461f8c350cc62d3411e8403187a3b8c6fa85a8817b004c61b8c3b086600dc5c481590e4606a427e8be302d60682048c001051a0a241478c31185630fc0448b7a800702d41438013186e012c6198379006e2e240238c3b0336020c07e813f1b3202f4566814b169a000c0488c2e800706ec1178c11037e000c6154091802630dc000828d05120a3c6188c2b187e024421f84fd08cd02f60e4864b01b9012e06c8bb5006e2e2461d8165027e19c434780bd009602bc18184fd002630dc0a58b4d0832117a025cc3b01b22ed40b28037171203f40098c370866066c0418a830dca036c0708b4d159a012c20c8e7511a9036665880d917c6037c260814081bf30d46588acd01c200dc5c480bd002630dc77386450c961b6c3488731020e0fec22f40d9959a00dc5c48013186e0bfc61d40bd806e2e240b481710cfa2d32027c037171205c4027401380262d345fa8037171205c4027843d017a04ca00ac6631599004e61a80d9082630e40098c33078e10ac5fa80e907f600dc5c48c3b002a066c27f81b508a605ac37e8be31a72025438940d997ea04cc61c80e9002630cc61d842d033613fc00a81b502d2379456683d50272373a00acc350d1603640098c330d1e352439b8acd1a7230ec5fa80370e26025400a803b80762ed206cc013030a30ca009c0371712004c5a68173009e05c45fa401380ae000420a80a703a60df41d68dcd002630e421e850708c1004e000841503a6015c053837d075a18c428e8487006e2e240b08acd007205a461a826101160f3c07280730c8e344c34b811f01f6004c0f381dd1821013e61c80df006e2e2401f818d159a013c61b8d311cbd013e06c804e831b0584027cc391866013c0c2c3c71869013e61c8c33006e2e2401f8c351b36195436f8409009e0ddc1cb404f885610241e3804e81b3036461c8173881e04ca06cc0d902c22b3206cc17318762fd401b8b8902e213fc06c41738886000477c8840829700dc5c4813f0cde194c2028ee2817b00dc5c48001082602f45a6865701b605c4348810708cd04ce21e800108c5041e27e839f0369037601b8ee7171102f601b8b8907f6104c7718b4c812b12742518fef176902460008c3b006e2e2421f8bf50b5a039c0cd8be302d6130c0da906d0d55023639b8d7d078100f60b68674806f000404a9021159a13f461a803d1872210421580e5011a30cc24c803707f6114c06e86fc806f023461980e5006e025427e80011bf2405c5a6837d0dd230dc32783ff0d4d00f601e8c33006e19f45a6849900b6025461d8bf50a0a235c43b8133081e2f8c0848c3702da130c412403d812a2fd461d800120422b340708769186a0f2c01e80730c8a1b8400a8da3176a127408190550de20522046c037012a13f405e87371afa1d1201bc09509fa00040b48037169a05ec5fa8be3032a02346198091187203a40da868f1a921cdc0834091806e2d340c18090811b00dc5a68183012a023401b8b4d17ea05ec5f1819502d2025427e8c3901d206d43478d4902c22b344208d76806f02540b484fd02e62b345fa80371082036606c86e90c9630ec3488ed0806f00dc5f1817d01230254046ca831db100de5fa8173159a00dc06c814b1866023404a84e502d213f40a8864d031a1a341a2865301220fec1b44173829630cc0b0c0011df1052e0b080df01b2052c61c4161871202540b484fd000230ec8108acd17ea066c0da868f1a923acc374414b8faa2b3209cc0e90b6503766998acc817b00041fd840903962d3204acbf50002408406e80bd012a003c164881c812b02f404a8134817b00048108acd029602f4619816902c230e409c8d67169904e609c81690002014c0c1817b030a2f8c03f8195114601e40748a83159a018401e87371a961914325835f0d2206d4223872d050e0acc6178da9063e091a0b0c7d5159a03840b98be302c2071432286db08be1ab461d8c37186a0fec80541c5817a30cc3ea8acd007a03740394161817a30cc3ea8acd007a05a40b04173817a30cc3ea8acd007a05a40bd8161969a058404886551a920374374416180020fec201846502e6205c61b414b812a12fa06eceb3017b025425b80011df202f422f81f3187102f624e80dd186a0254566814b187210642078b4d186e02f41e88c3d097e016c3038de91fe5052e61a83cf17ea30ec27f889c81bb052c04a8179097e000454185eb204203720a5c095096d03767e785250a52091a04ac0951872037404a8c39093230cc09c848700024084566803d0e6e191c36e86e3073504e600083d5020f408456640dd8932101c6194095812a117a05ec65d0dd102561fd8bf5090e1f5424c8acd18663acc070803d00e6191c36e83951869024e081866c809f037c22a80908077000482f8c3b1712000477c8c33008e2f8c0b58a83009e198c03c80c918222d340c3802101b619d461b803b187a08f4617831b1b2e30c432881ad028e) (q (ReplayFast.packedGroup 6 0x1bdc13a8cad033209bc0ea8575026a0d9452d823900bd00460018625204a41d42e984d9049e06ac26982cb20ee415c061802f002200ec2ba804a8023000c0618625204a136412781ab09a6018c83a8ed31ec641dc82b848307f606b40c984b31eae13f4260808d002205a437382b904b604dc72d8035049618240528215015e107c15180b5012e2c9c1e88a86816b19543288d490e3613d427b83b717862a9c6f78bb8815f3b9454680af012e194433b8101156a0f2455b40af952a0f2454b40a580ca029438e86790ca6025c59c8101165102964c084f509ee0bf41db80b51dca199a008c0030c4a093c25984d90356134c81290770186018c008808d9da63d8c0d5802311a22a3a025ca5b0e72032410d8d5f0119000e0019027015e172201bc0371256249201bc55f0ac6249a001c0c9006e409c05780a5005e3a7402586f10be6046435e815900061fcc06a80f5017a12ec2eb84751e061a942cc88b50aa207ec42940bda04e1bc474e85f300061af43f981190c4a02bc05284d90fa23b0440d86110d31012e02580370556409c05785a480970324017832f006e02948138e9d09b2012c2bc8643017a04bc352859902b2103c6588dd70481012e01b9027015e372c02540bd8186190c35280630b31012e064802f065e00dc81380af1d3a05640258ff901a9012e052902709b2000c2e384cf20e642cc3214037a04e02bc0178e9d0c4a136464986d51c96187c06485c7099e415c0d5832f006e02f4025853c817b170c154881701ea199201bc037192615e201bcc930daa392c2e384d9099e409c05780a5006e190a057c4d9087a10fc36840a5815e409c31280d308b602f42e39057014a187c0d5813a814b409c06984d908b602f42e384cf20e617240648e9d03b202bc3ea802f1bc616941558643065e029412040d3815e409c0698e4b087e02f2069d02709b2171c26780c9029a3dda05ec0030b4a392a057c62509b202bc2e3905702fa3d02057c0030685023613f8348806f29942cc4031849a23e2017c037005e189426c9027006202bc19e861f06ae213c2c0808c815f00c4813803709b202bc06185810177023436940af8062409c01b802f1d863a7426c884f0f823d7c2e384cf20ae02bc067813b011a41cc77b8642815f00dc74e86b50b4900c68138625015e21a46da861f054203dc01840b58fae3032057c0af1d3a0d541a080370c4a0d5c40d802f109e003c2c09043204e3d6c7bb40afa04e00bc01b884f01ee147c3528dd5065a12ea01bc02f1d86189426c80d3018e0344813843d08b6067c21f80370d7500be7618e9d0c4a136419f8e0b016a02bc05e80d9099e00bc7c080c904da190a017c0af1d3a036401740af816a1364312833f1c160984761835f1d3a13f426081691e4e056c057835508ba003c7b180dd10360afc3bd87d51bb2035c1b480df0bce17bc65a800d1302069405d81b701cb303460483cb158102ee349868b0d661c6c27a84f7177602ec15b40df89b2037c2678e9d1e4e02d40ad80af06aa0cfc3128ec301ba206c38b800f08ba1fcc0ae87f90bae07b206fce9d1e4e02d40ad80af06aa0cfc3128ec301ba206c15f851f0e2e003c0ae84d90b82171c23a847b040e12ec09b834304fe182400f851681bb13641f785de81b313643618cc6805f136431280b5017a133c19f83f3005e057c061846b0d6a179205ec5c70906043c30e40b5867e189426c905709a60cf42408ca705a502be3128869033e0afa054ce1d0401029623a84d10b323e747b2409589122172048c5e70c7d02362008dd2811324bc49183e1123101ce30e84f30ba1013e2898532809714e40e04047a0a6187201dc6632042061a01bc547015200c62e382b480330a6c100401580a604140bd8130802700c401081fe8007392c1568db480032fd40008c3b0336000c61c804f01d213fc5a680191866004c1fd8df902d206d401d868e8027000c0278b4d0026018400a40139876000c61c84ff01d2004c61b84330336020c01b8b89008e34ec68d867102d205ac5f18ddd00e62ed2023c047176a012c01dc003009e2d3461a803b0cc6210201dc013186e0dec6a48d39000630e407480371712159c01d8fe51599012e001804f169a00646198057010a30ec61c84ff01d2066c0098c37006e2e24000868f0dfa06d40dc8cbf02d205ac15980a5066a2f8c617827104ee042c7a8834f0fe2133a023c003009e2d3400c8c3300ae30ec61c84ff01d2066c01b8b890002012c617804700e619bc33886970d1e06d40b480a51df634fc1308c2b182206fc3874073806e2e2407e80731875011e01b8b8901fa000c61d8c3909fe03a40098c370866011a025c037171203f461d8003187213fc0748013186e10cc025804788ae011c37e40739dde30d2025c037171203f461d8003187213fc074819b056606e43478047986a19c477740198006013c5a68c3b187213fc0098c37011a0052001c04b1866004c61b80371712000c5a684031dc6194c0448c348007012c61a80030cc63aca001c003006e2e240258c33008e30ec0cd8013186e00642188d391a9201cc824803b159902260018013186e30ec219819b0106019c32f801981b6038400a8b4c800700645668003186a00ee61d8037012a128c01d401980de012c759804b186630ec61a80af050e004c61b843314ae) (ReplayFast.packedGroup 6 0x1ee007876c802f026400780a50ba605a405680b3016201fc04080c90bce188c0538f8101563d7c73184490d462fb403d839d17a6005c1fc8beb098213fc27b86cf01e501ee1ad807b01aa0be403f80810d462f9c07680ef060e0c1439a40ab8c46179c0528449015601f40408f5f1cc606ac1ae8325169d029e05286230bce01fc0418081014e11245f440a7814a029c055c6230ba605fc0c08614814f188c2f3808300fa02042248b52814b1b9c052858d0b0e201a052c7dd0b061f6a044c0031f4d003e044800f0131028e679877c801f12cc3ba800f01461d841a08e58814702843428cdf0e0e025408d8eea814301fc03e87ff012902263bf80890132032403f877d01461dd42578779012e11c42778d650e2a1c3425280a081470254041807f1c021c643668f150ed5028675887fc8133203c2c1880a811301fc03e80c901121ef43e78f150d961a1c04c879d0ffe05dc3f581170b3202842eb84db198e1ea2050c5930ff616541d187e0813302643fd8585101502661a0862709bd0226064808901321e8438887af0b1a1eea04cc0c90b1e1eea044c0890bce164c7d687808113174c313835101121e1c388878f0b1a1e62044c08909b638d43b2408980fe01f404c817701121a1204cc11b0f461c443ec858d0fcd02263838cdf19de0b942dd848b1d861efa042c0a3147d009e25780f90016009c05c86270053080c1004027821211cc2f880270c4e00a42eb818f0016189c101808501320b0c47b408588e60b0c13f90831f3500a601380f900520b0c0058627040617c406484730bae063c052848f012e211c19382810d1208d427840298016009c3138203095a17c407c84730ece058c1fb832308be0dcc8528bf318fa00a40448b60804f12b407c80dd0b3e00a407c80dd095a167c0138085010e17c406484730bae139c33d80a1026200cc15d8aaf1dba071c0e88631115902866ec84730bae04440d98f70810b12b400f80a10051009e256859f01f203748288027010a12b40958028810b009c256859f01f2037423981a30051009e07c80dd0be2032400585d7004e02ac2e6907b0016032425680f901ba009c055859f010a082c07c8bf707fa029c55788de810b0b3459288ff1206242c483834d0c7a2fdc0eb84f91159009e0158085004e2c943cf40ab8bae11cc7b884ad0b3e03e406e8119026602ac2f8813d0f8e040c46241338b3e03740144119855e237a014c45f06462ffa013c029004e046207cc0f912b504be310885707aa218a095c4e7130d03e607c800b1ce6144c09581ef1d1204bc0a18815064214d4099805304761162099c1ef0f1504be0f7878b01f212b400581ef025612bc2fc84730bae125c6c18e0b0a6a08a411d831d03fa0d64814412b81f239cc28a800b08e607bc09583a9025e126c0298940825f183402f412b81f239cc289800b03de3a2440a867f025604bc11287e8825f07bc19540f98b9a03e4799812e811305b4044412f947e03e416f82dd05ae173423984e7201e028476e803302623fc443a83ed025d03e625680f90932125410084771d021d2a07cc2dd001603e2050c00b08e602840d18059128104be16f81450d8104ae33182c100f104660198dc10261045662a8c6506c22fea087cfed1f96057a084c8df14820a6c4c14107818a35b2074c0e911c50406278823b0b41026e33d809a807b010c01e40fb854204aa07bc813106a06c441e40e98b162362072c5831175037e06489aa81bb032419740d99106160c44040d3864a03242578006812f025c45040bd842a039205dc37f0be902d6001884c80231eac00840af89ba404a052c2330a15025e2c188a2811b285c7bf891080e7009430140639aae356c0eb81170f15017e060820080970bcc52440358bd215c4402402f891226ba008c4e70aad000e01a802f00061a942cc840f204d000e01780031eae168c312824f1d3a004482b81ab0d510046008847b097500be0258011005e1c94199404b806a00440018625049e17bc01784d902ba1a0c02585cf099e415c83981e50b320c3474f84ba809700d400185ef1d3a1a0c017804b00be0764209883a80bf012c0018683006a3d5c2d18625049e0bec2f78e9d0da608340d586111035012e00886a51baa12ea01ac0c900063d5c2d18625049e3a7426c8109006a017c35284d30356018c341845d0095018e32d8e6b07bd017e00180350baa189412785ef1d3a017c341806303b2083418585731e1d018e031805f800600d428880c90bde1d5c45a8134806b032401a8073026a11d402f4073806a018e008802f022a017c23a84ba80bf000c312824f0bde00bc4659056806b000c7ab85a31d3a1bc4813845d006a012e00880c91eb612ec7bb8dd4806b18940018f570b461bc474e902708ba1c940b48f630fe60d4c07880f5006a035c17c80110192093c2f78537005e13042eb8475095a126445a8073205207ec18582ef029e21bc05b8bc1051601f40cd82090eb21a7421b865315c618d4626403b80ca06243af8569035d0046001857500060bec3128f570b46004474e902708ba1b4c3f9824f0bde00bc52d803b02ba079418285548077000c0088e9d09b23d5c2d1902708ba0bec05d403581ee409a008c0030966174c7ab8625049e17bc0178e9d09b2030c81281ab20ea415c26985cb0b9e41dc03182cb0022)))) (q (q (ReplayFast.packedGroup 6 0x25a050c0a10bce09fc25884b31cc6000c04f40138966004a050c177096612c433180a102e605f2050c0030bce18a42bb86c900da0284122417d812e198c0bdc3ab013505de31480c112b505d6259899c82e703c440884628257164441f402d805a04aa050c02d0141027e016809e82e300b4165416d805a0e1a0b5c02d0ce5059e0168e6882cb00b434c4161805a084a0aec02d0951056e016854282b300b41884155805a09720a9c02d1005053e016854c829b00b441c414b805a41a20a4c02d195905160168dc2828700b47e74141805a3b6209fc02d039904f60168d90827300b430a4133805a1742098c02d1db20bc429585188253137406f411d805a2612041c653010503d62d0809681e7158c04b40eb8722025a06fc167119903765248f35005d02be07a83c281570f3c04b40a587a2025a048c3d7012d023e1e5809681070fec771402d8ba6127c2eb804a8027296c0648f63096200a4001808f0ba61894009802d134e15d406f83bb01221394656811d0112020a048c0c9132a1894001809111f6058c0a98bf0805b296c2ba80290006023c52d8559096205540fc8a4514a211c42f1850d13ba0b442cb85408027296c7b184b1005215d40528013005a076c4b0402d8192143a009c0910962296c7b185d3000603246108237002600b47c98e5b070e01dc5718f1d016e005c17740a583f2163c31b408390b6268c0528eac809702a403987530db21d44395804b015e020c00680dd149203cc0558583123a06c47b08a16815729240ce8a5314a2247c3f285890bba06c435c85ff051a228c2808503034e10b407580aa81bb02bc06e882f015e03742c1882c81bb032406e819d01920bcc42e40dd9efe1222046c0730e921adc06e8d570b61012e0648095015e012c45185830119012e041800d0152256c03987530db21d44395819d015e04a40258f7f01e606c467a86b906ce140c0d3828d08a2111422787e514a616240554129833a04a4496891d1e9e163c03686008253160c2c4806d0a4502ce094858f016504a64a38583128902be0f4801912b5020e05781e901521394312899b1ec602bc06481e909ca18944cd8083023b0d1c0bc83ab1fe638ea041c0af09ca18940f4899b0bf603241a3811d00061bc404183530af2264c2b684f10cc640840c8411d89ca3f02057c0af0c4a003408e80c904020d2425040af815201cc3a480c9023a1ec406e80af1f1e164c1738966815f17ec0574121a0fe204a08ec0c9015200944c982d51b6e0d6400586f10c4a138c35f811308ba1422089c4e30bed027617d862502261bc4001835308ba02746fb8120815f1ec43e440a9801a02e2050c1e1042d026e05084f0810b179c7d68a3e80f724ec499895505d623b2035cc1300f612345ab400d801a189c02f8ec3010a16d43d2806b0c4e138c4bc852e80d716d4006809b015e1754035808507c602a439488da81531104095409b810a026c1e183e2813701ac00685b50cb217ec04d80a9097d026e0358627001a031c06285110af5021600685b50cb202bc761808503ae04e2042c0c9010a026a054c5d5019202a409e81e31f9e124c788409b833a032409487710271021605484e70f160e8c04d406b819202bc2f9819d0bb617f43a487050b8a0034098896d00d6075c08b80a9023901ae3a48705033a17cc2e2800d019204c42da81d70cb23b842998389026500367db8085001a189c161806a810b0034042800d015e04ec16183550682420c68e828482770d041ed907880531bac527400d81923edc1008627067e080c27080290bf600343d8892710ba0bcc52740299f6e1fdc19f802905f617bc313813b06de1dec2c08a3e82770b1c3e040299f6e189c19f802911b504ae064839d07f102be09d80af025628fa057c62709ba331c74a85c10b7e02bc268861d1eaa1dec1638e4904fa3ca209dc12b1f6d04e6064813082530d8c2fe87490e8e1adc09c83890262292c04a89210276075c1298128827716242c182e919f504a62f0812912d104e62fe87490e0a04ce5258095026640c483f413394960254818855d0b0623d2098c0951ab207aa095c12b0bf6000c25f412b8c4e17541a885fb00061d9c25e41298bc611b208dc3250966001a08cc7e9025202a2079c30913f503b64189092809f0e8402740dd8a1e24d42c7885c816716244f7400f801e1e9a058c00f0c5d02b600786328157003c68540a7897a03e425f40a5871e1902051c1ab1ebd028630485a0813f40a4242825e81330564649408f8b162332041c0c5018e1cba040c201013e1584054407f894e3eca03ec26504d2305203dcc130532099c60c4017811e3b9a007c017001e180c0ce800e802f005c3e580c90e921b1478a885c802f03242c1885b0e921b1478a87c4801f026400b808300f60324050807d095e003c3c987950f121e4464c87190d9a3c543c6400f801e1db405080990efe380c0d886870dae412a03ec0a1019201ec00b800f00fe020c03e80810f6a1eb43c4802f014a11bc0d88174810301ec04080a30ee9028604c84b3013201fc04180a10d0233a46a280a71c02132423884b10fc5029e064807b0f6a3c543e140a18192005c3b080a10ee9020600b808080f701ec06c40819ee61e5a03dc0170ec201ec001877e80f701ec04c807f0102380c3408d451f5e0ce2052c0c90f65) (q (ReplayFast.packedGroup 6 0x9473e8103092e05743e38053086a1a846ec802d01a2144c1f3842301db12bc0064025895e03e401240e798d62b9c0478c74806700cc63e406380c612e2072ca9d011e2e5a06fc0b3172d036e06d8c0b181e029455f40db81b602ac0548ac081b72af40508c0c81972d8462b8269184500ce63f84c317e500a606d84910a2217a41d183a1075201b475a81330c4601b42f48559100a032c66b820f0066044428881430c360e2c113822100ee00a440940db89d217a41d083a9019615647a1880514e615ac0198499029e04440c5860f099500a654680a5005101de54480a5152100de03b8036817b02ac64040b9897609e4305409787ba025a05bc3b5012d02d61dc809681670f1c04b40a9879a025a053c3d5012d02861ec8096813f0f4c04b409d8792025a04dc44f012d02661dd8096811b15a404b4089898213b2042c4c10d81020626980de80fb135c06f407b87da037a03bc4db01bd01d623d80de80e706ac08740698be203b201ec0db0079018e28e8392805300a40318b5104c62d62031c07d0d5d017e3048bfa809702f404b403b8192052c1d84029982a2d241328c1a801b00344ae4025801a260a00cc00d1481005600688de80230034084400f893e003600680b9002201cc3a486b7001e018a008c00d09c2080404b80730ea61b6400c800f01920d241df808d02b6004421c826b12ed004600783f500320034270858f08520a42007c201009602a407c903b0c4a012c05484e7001e03e4284903a801f012c00780a901f207bc81d87f703b1003e02584e7001e02a4039874f0dde009407c809709c20054008900f0fda108417187f48023012c05484e7002217ec053850903b202a200ac00f0fee02a42fd809d014d0046008804b015203e481d40118c1e056a007c04b01520be400c80f9012e139c06485fb00be0e8c008804f0fd2183c25e8493005205043a68ebb0e52154c2d08101025e04b439e8053002a039c1148cc90dea16e41b684270516146c688800e803300ec03a8fb700d2006405480250192077c2c1885c80eb01a401d8f3e80d300ec270801901520094064885b00d225d40ef89e680d300ec27082f480ab11d406f403b8032012c0548025019201541d181d703c607d401d8117191a025200cca3f003216d2031c04b019202cc031809480ab02043bb81188077139c807842e806f133c06f402d9e06037a014c9890401007e1c68096802f31b463484c317dd004e07288bc8007004c00f80970136000c2bb80130ade296a009c0030aee296c00f80970966004c064802909c6139466883691d6a005c016805104664002016c125024100a600f86290a11000e00f84b30c5200a4093801f0bce0cb475f809700061dbc11e81008007398c64985e71b6a0d5c00f862d065a0c4c0018d85083a0212014c01f096618a4093801f0c523b1400f8097002600a431d809a8053004c06484b3026a00b452d84b10052131c64985e71b6a007c04b800301be18a44448123047208cc113850909c60154034803b19b638fc2aa873f006e26744068ba9122901a6064813510663e5c41f880d00ea01ea02ac01f0c5214242718088805b007c04b84b3019218a430485091d8a138c1d58135133a1d8a014c325192600a452d85450962179c00f80970c520cdc2ec802d045614ec04d402d8052173437884b10966179c18c83a50b7a05e401640298c52007c2598029066e049a014c0c90bce12cc00f8029064a00b600f80970bce36d404d8663002618a406484b314b61d8c11b823d04b601ac76288328053025c0a18ff320c6026a00fc01f0c52095c04f401f800600a425884b301923d6c6618c93087e179c314801f0b9a00b40aa84cb0b9100b60648135087e36d4282802d020a0e142828141023a060c1fe842308c500b606481351b6a000c05a8a5d070a04ec2118858803f050c0998137003e0b82014c029005a324c21f8e630bce36d4009806900aa34ac03b82f680d300a42f38c93087e00b400984b302e6061c05a8cd100ee04aa014c02d192610fc2f38db50696025c25884b30006032404a806901b205cc0c38151016a40d40e786c703b61c1c0148cd100ed00a6014898b115501a62f38c93087e00b46da8e6300260154695806900ef3b4c2e44055830e008c043845c805b00b400985e701923afc1a48140805b324c21f85750b91005e2f380b4802702640098233046e296a009c09903de12cc064809900aa1414314813d026204d400184b10bce05b404b816701421824016801302c6234418b80b705de01dc00b8ae0805b0154649809909661414314813d0bce000c258816d02ce10fc089802c82cf03241d5817902ce044c0ec82e082630d1c7fa40a1814203240ba40a18966032409a809701422a8c5cf83cb1745028606580550c5202642828c93087e04f451f802d83b200b204fcc93087e172202ac4b301320324314805509ca0d1c09e8ff480ab026425980970c52027c09e805504f609dc13984e311ee031c0bd85e7012e12cc04c809b02621c2c0a2821b1e1e172204fc099000612c42f384b302da025c04f809b075601740bc83e8813f07bc04cc0a1058a028404c8003096612c427285050c2603ec2f38177013e0a0a0bbc0970cc60cd404d409982ee18a406680d1013214220bbc75d02ee118a016c0030bce00b42114037806e) (ReplayFast.packedGroup 6 0x1cc01e4001800612dc0618237047a198c013822b0001009e0018099004a009c059804c804f000c04c8025004e307c62981690061013600c82f918aa30840268b5e802b000c25b80c30032032400a8099004a013c831822b0cfd013e06f8b94802b005406180e5019204d40018067011e01260a48fb6808f10fc0464043803205ac25385a680733ce410e805480630a2c331849d00320be4767869d0ca6365c5af8b5d01662ccc01280af16c5009e00680c9026a01640408b94804700640648301000d008603b8100803b00b403e401980320074061806700c2159403f8047028e0234086814d02c100760f48019003a418404180d703de003400580511df2144c4c483ac803b07a40f78f3901ca0a7200cc0ed0006006401c801d0092009200ec00d003a026c460401d801a230a00cc003096e010c0748049004a03dc06480c300c2006411e8105006200740699020803b0084061822b00020c043318237047a0094001803101a601e401182ad054a0074067802700d61c24042853f030e03645fd40238192013c01180a300b202dc592809b0b1e0a144774031822a02cc052402180ce0184010847d00f201a406280b88033012401280f700c2017c02e80190062015a02ec06700c2039c33082410032017401d4057804a0184064808d0032029c0bc803b00ae1e0c0428187133903de00184b700c2034603a84aa813302bc046408f88be0b6a01cc0c30ab203a40858003093a12dc06883fb090e010c0748099177a023c5cb80fd0cd62d7c3318ae300723b9c3238d13023e05a47b7858b0159023e001849d096e034407480990186010c064808f01ee012407a40f78926030c273823d0e9a034c08a40e980be03a2024c003020e094403380610171010e024804280b30324006805881a3117c0f980248093162c02440a598c6314c1b08bf88123025c06880ca8103026c06e405b80b60244040405b95de323c0528c868063016c01d400f81f200c2001c003001d039e07d800e81c3046c00740a38146003a06cc0f901ed035e4cc800e81a703e41fe40cb8b92003a05cc0f906d50116022800e816f03e426a40b581f220a2058c337001d02b607c88b8812f03e411640959f02003a046cc93001d020e798800e80e33d7c007406f99da003a033c623001d018e2f6800e80c3179c007404f81f20d72024c0f91119010e07c8892807f18240074011801e00940088609174d00462ac8011004a089c5c58233170a06f401f8b91051608fc5d38663000a01043248ba080830104134869d0d3e1a5c35881dd011a1a6a01fc0250472003c0128609002100d600782210069009600780250c523b140078025096218a401f8043173203240d78049190202e412a4049801e15dc0ba402597fe00940618043173200fc00780f9019215dc12481ae804b003c5ff803f0086032404a8169009e0e24012806f0cc601445b08049030e20847d8815118ae156411b809718461bb418d903901b10096007804f17fe00fc0218b9915ce00945b080491f62003c07080390aee01c41d580830c8d0096573804f004a003c5ff8ae701c200fc02180c90c0e018c6118061029215fa030c00f0c0e15dc02b8043173200e4030803f11360ec41ba81c30272313c038817f037e19145f980ff0161018e385852b14161ee478e404f807e010c63580e7001e198c02484c51f6215dc031403f801e03e402f8c75096600345ff803f02d20a7c04c8230807f00fc5738bff01c2010c5cc8039090e013c5f980ff0cd1013e0068bff0086121c01f8ae701c22e6401c8fef009e2efa01fc00f018631d403384b3001a010c5cc83010cc608dc11e8b610aee08ac6118c5717fe00fc06980011daa41840de886d0caa2efc05b80fd0159017e789800e8087032463a80670186023c63580f50cc6017c8108237047a2d841158bff177e035c61180cb18ae010c0008197051621b405a840d0eb5023e336808f054d030e52d800e811f003c30285250285017e0819063001a16f406190208097003c02585590c12017c41b808f17f1042e007809900be3032084c325001d016607c81af00b103e6007832d01f104160a585ae820311a45b940f9801e18ac71c800f0bce3eb47db40ed9f0a003a072c577001d02f6042847f021612aa053ca9d01562e5a014c029001d02767c789268013002400740918122027457a405380a6028404f80a915d9014e0298af301662be2040cc95011e2bf2029c0a70156322a013cc71190602cc63d4017804e005a012c02500a631e202cc0c9117204d45ba4055806a003a029c0a118e9009e208808f004d00f6007860900fa104400b808f00a631cc63b8b5f007a2fc2029cab9001e023c02f404f81fa19a201bc055006d00ce0948080805b00cc20880ab004f31dc5f884c318e5009601280a501522b9a012c0bd15d5006600c8ae10156319a00cc0b3014e2b8a00ac0e517290036257800d002900465508ba7014a2e82006c4af001a2abc00c400d804a016400687ab07460044484852d020600b2008c025002233342938478801b12bc00681ef004b00940138e1d005b17144624027895e0062008c4af0021009624b802508e639f4013800b009e00b41d182431bb21a8467880d10dea108a016c027001603b2013c497005a0e8c1d480251bb21a8406180c91992009c75e402d9c5a))) (q (ReplayFast.packedGroup 5 0x324003800500ce02dc0078009018207a2004c001019200240308005029616bc006400f80ce105c09c400d8002001c0648135133a0032003c001000612dc002802520220184033800709d633440a280231d3d001e000800900c2001401290110076019c4cd81e8800b000c00282510012019c0308096800b00040648003096e001c33180250052061c0098009003a006400d800f005e03740088005002e03ac04f8b8d170e2e4c00f81f6802f061c1988e8f059e2402007c0010192000c038834b096e001c33180250052061c009801d0032006c015801102de003c071802d1886323c62e8b65184e06f400b90a105160102016c0eb0a6a02d2015c001000612dc0038663004a00a40c380c9013602b40d78b77013e2dfa009c001002500a600080c900c23d248314027803211642da40258012019c03080a3012d005e07980ac800300ac030895b000600540138039011a201448d806d000232a400b845f0a62036c0148eb5004900ae4ad80671b9a03942be85b4804f018403380090121009603280d8800300d400040238422000200ec2270001006e11c8000803308cc00040178436000200ac03f00010036008800d0152028454f400d954602ac5d1400982120002003c001007e014c02d4001818603940008015003600640048241061e01c2000c01900c6006c000800d02f21ee40038153061a01c200ac01b0002003400180190b5e12dc038838102c90026033801900c6006c2b280010192024c00b8015000e000c073800910be035401280ef030e2c9404e809b07e9006e0468019003601141ac80170b49006e00c801700de153c18a4017812a0054000800d075600cc046843f018e02540008ef900590056000800d02f20eac03380a30092057a006c0070032032400680e0800f00040018087003600ac04580bf019a119c07680bb07620034011801c8003000400680070002021c0458301002e00da003c00300ce006406480b1000d0006061800300ce006403184b7002a045c00080f5020e011c0ab846701e2009c018803d027e087c0588459199e01ac17b403d8006011c23380f104a2117c033801900c6032403a80bd030e005c05b81708063030c037854b0b49009e0388003096e006433f8043000203d422f8219008e119c07881570096005408b80c9004e00c40398187035e163c2c58833016a079c22c40318006011c23380f104a2117c06180670032018c0648171016e061c77684ab019615140ac4027800612dc00c867f000203d4023846701e2094422f8015022e019c064802702e201ec05b8085030d009e00184b7003219fc021800101ea011c23380f10186) (q (ReplayFast.packedGroup 1 0xc25b8005004a00241d5808900163ad4006845f026a036c010881f0159002e033800b1c1500360008009000612dc00d8663004d00260008003096e) (ReplayFast.packedGroup 0 0x150002000c0338061096e00140048cd10046034400080070192))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22689 : (runProg 6 (evenMask 217) (s22689,get4 s22689 0) p22689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22689 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4700 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,Z5630,Z917,Z917⟩,⟨(R u54 Z1930 54),(R (R (R Z7450 u28 28) u80 80) u111 111),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u118 118),Z6030,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2126 121),(R Z7761 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3451⟩,⟨⟨(R u1 Z398 1),Z4959,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,Z6884,Z1368,Z1368⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3696⟩,⟨⟨Z687,(R Z5308 u117 117),Z687,Z687⟩,⟨(R u65 Z1695 65),Z7083,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2745 u61 61),(R (R Z4027 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4741 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1001 84),(R Z5693 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1974 u118 118),(R (R Z7524 u28 28) u99 99),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z292,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),Z292,Z292⟩,⟨(R u71 Z1165 71),Z6743,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2206,Z3503⟩,⟨⟨(R Z463 u12 12),Z5029,(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R u84 Z1422 84),Z6903,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2576,Z3754⟩,⟨⟨(R u7 Z720 7),(R (R Z5360 u100 100) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R Z7153 u99 99),Z1746,Z1746⟩,(R u127 Z2868 127),Z4191⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),(R Z5748 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2019 71),(R Z7605 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3339⟩,⟨⟨(R u71 Z319 71),(R (R Z4869 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1213 84),(R Z6791 u80 80),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2295,Z3579⟩,⟨⟨Z519,(R Z5219 u120 120),Z519,Z519⟩,⟨(R u126 Z1542 126),(R Z6940 u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2634,Z3839⟩,⟨⟨(R u1 Z823 1),(R Z5449 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1789,(R (R Z7254 u28 28) u111 111),Z1789,Z1789⟩,(R u121 Z2952 121),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4800 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5820 u120 120),Z1076,Z1076⟩,⟨(R Z2078 u100 100),(R Z7716 u99 99),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3385⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1282 u93 93),(R Z6840 u28 28),(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u126 Z2386 126),Z3642⟩,⟨⟨Z647,Z5271,Z647,Z647⟩,⟨Z1614,(R Z6996 u28 28),Z1614,Z1614⟩,Z2671,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R u84 Z892 84),(R (R Z5563 u93 93) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1879,Z7320,Z1879,Z1879⟩,(R u57 Z3022 57),Z4547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4712 u117 117) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u20 20),(R Z5644 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1937,(R Z7466 u80 80),Z1937,Z1937⟩,(R u108 Z3117 108)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4828 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z6715,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7800 u99 99) u111 111),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3458⟩,⟨⟨(R u65 Z422 65),Z4983,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z6888,Z1375,Z1375⟩,(R (R Z2504 u80 80) u111 111),Z3713⟩,⟨⟨(R Z700 u80 80),Z5316,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1712,(R Z7097 u28 28),Z1712,Z1712⟩,(R u62 (R u54 Z2781 54) 62),Z4059⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4745 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1005 84),(R (R Z5699 u100 100) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1981 7),(R Z7547 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3302 126)⟩,⟨⟨Z296,(R (R Z4852 u12 12) u76 76),Z296,Z296⟩,⟨(R u71 Z1172 71),Z6759,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 Z2225 108),Z3521⟩,⟨⟨Z483,Z5045,Z483,Z483⟩,⟨Z1433,Z6915,Z1433,Z1433⟩,Z2596,Z3760⟩,⟨⟨(R u71 Z742 71),Z5376,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R Z7170 u111 111),Z1758,Z1758⟩,Z2885,Z4247⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4786 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1021 84),(R Z5770 u117 117),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2041,(R Z7636 u99 99),Z2041,Z2041⟩,Z3353⟩,⟨⟨(R u71 Z324 71),(R (R Z4878 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1225 84),(R Z6799 u99 99),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2320 u46 46) u61 61),Z3594⟩,⟨⟨(R Z541 u76 76),Z5241,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1547 u93 93),(R Z6952 u99 99),(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2644,Z3859⟩,⟨⟨(R u65 Z847 65),Z5476,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,Z7270,Z1821,Z1821⟩,(R u121 Z2957 121),(R (R Z4410 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4806 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5840 u120 120),Z1088,Z1088⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7742 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3413⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1317,(R (R Z6845 u28 28) u111 111),Z1317,Z1317⟩,(R u126 Z2393 126),Z3649⟩,⟨⟨Z652,(R Z5281 u117 117),Z652,Z652⟩,⟨Z1637,(R Z7058 u28 28),Z1637,Z1637⟩,Z2678,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z899,(R (R Z5574 u93 93) u120 120),Z899,Z899⟩,⟨Z1898,Z7337,Z1898,Z1898⟩,(R u121 Z3046 121),(R Z4580 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4724 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z948 84),(R (R Z5660 u100 100) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1952,(R Z7491 u28 28),Z1952,Z1952⟩,(R u126 Z3206 126)⟩,⟨⟨Z269,(R (R (R Z4834 u12 12) u76 76) u117 117),Z269,Z269⟩,⟨(R u7 Z1141 7),Z6720,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2164 108),(R Z7815 u111 111),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3472⟩,⟨⟨(R u65 Z430 65),(R (R Z4998 u100 100) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,Z6892,Z1386,Z1386⟩,(R u121 Z2535 121),Z3733⟩,⟨⟨(R Z704 u80 80),Z5322,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1726,Z7123,Z1726,Z1726⟩,(R u62 (R u54 Z2789 54) 62),Z4087⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4749 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1009 84),Z5711,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1990 7),(R Z7588 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3318⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1184,Z6767,Z1184,Z1184⟩,(R u108 Z2274 108),Z3547⟩,⟨⟨(R Z487 u76 76),(R Z5054 u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1458,Z6924,Z1458,Z1458⟩,Z2610,Z3795⟩,⟨⟨Z774,Z5401,Z774,Z774⟩,⟨(R Z1762 u100 100),Z7203,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u54 Z2894 54),Z4272⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4790 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R Z5780 u120 120),Z1044,Z1044⟩,⟨Z2048,(R Z7672 u99 99),Z2048,Z2048⟩,Z3372⟩,⟨⟨(R u71 Z331 71),(R (R Z4883 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R Z6811 u99 99),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2344 u111 111) u125 125),Z3614⟩,⟨⟨Z599,(R (R Z5254 u100 100) u117 117),Z599,Z599⟩,⟨Z1556,(R Z6975 u99 99),Z1556,Z1556⟩,(R Z2660 u99 99),Z3863⟩,⟨⟨(R u65 Z854 65),(R (R Z5503 u117 117) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,Z7285,Z1828,Z1828⟩,(R (R u121 Z2964 121) u125 125),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4811 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1105,(R Z5854 u120 120),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z7747 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3425⟩,⟨⟨(R u71 Z364 71),Z4931,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1337,(R Z6860 u111 111),Z1337,Z1337⟩,Z2403,Z3661⟩,⟨⟨Z663,Z5292,Z663,Z663⟩,⟨(R Z1657 u80 80),Z7063,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2694,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨(R u84 Z904 84),(R Z5590 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1919,(R (R Z7355 u28 28) u99 99),Z1919,Z1919⟩,(R u127 (R u121 Z3056 121) 127),(R Z4612 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z997 84),(R (R Z5669 u100 100) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1963,(R Z7512 u28 28),Z1963,Z1963⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z285,(R (R (R Z4839 u12 12) u76 76) u100 100),Z285,Z285⟩,⟨(R u7 Z1148 7),Z6732,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u108 Z2177 108),Z3491⟩,⟨⟨Z450,Z5010,Z450,Z450⟩,⟨Z1391,Z6896,Z1391,Z1391⟩,(R u121 Z2548 121),Z3741⟩,⟨⟨(R u7 Z713 7),(R (R Z5337 u93 93) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1736,(R Z7132 u28 28),Z1736,Z1736⟩,Z2826,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4773 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1013 84),Z5736,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1996 7),(R Z7592 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3326⟩,⟨⟨(R u7 Z315 7),(R (R Z4863 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),(R (R Z6783 u28 28) u80 80),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u108 (R Z2291 u76 76) 108),Z3566⟩,⟨⟨Z491,(R Z5208 u93 93),Z491,Z491⟩,⟨(R (R Z1471 u30 30) u61 61),Z6930,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2619,Z3821⟩,⟨⟨(R Z783 u12 12),(R (R Z5412 u117 117) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1771,(R Z7241 u99 99),Z1771,Z1771⟩,(R u57 Z2941 57),(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4794 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),(R Z5804 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2055,(R (R Z7694 u28 28) u111 111),Z2055,Z2055⟩,Z3378⟩,⟨⟨(R u7 Z335 7),(R (R Z4889 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R Z6829 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 Z2377 126),Z3619⟩,⟨⟨Z625,(R Z5264 u117 117),Z625,Z625⟩,⟨(R u127 Z1597 127),(R Z6985 u99 99),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2666,Z3875⟩,⟨⟨Z873,(R (R (R Z5529 u93 93) u100 100) u120 120),Z873,Z873⟩,⟨Z1837,(R (R Z7300 u80 80) u99 99),Z1837,Z1837⟩,(R u126 (R u121 Z2998 121) 126),Z4515⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4816 u12 12) u76 76) u93 93),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1116,(R Z5860 u120 120),Z1116,Z1116⟩,⟨(R u121 Z2119 121),(R (R Z7752 u28 28) u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3443⟩,⟨⟨(R Z386 u80 80),Z4939,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1341,(R Z6867 u99 99),Z1341,Z1341⟩,(R Z2426 u63 63),Z3689⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5301,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R (R Z7075 u80 80) u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2713 u100 100) u120 120),(R (R Z4015 u12 12) u76 76)⟩,⟨⟨Z908,(R Z5613 u117 117),Z908,Z908⟩,⟨(R Z1923 u117 117),(R (R Z7445 u28 28) u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z3060 121),(R Z4684 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4704,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,(R Z5639 u117 117),Z935,Z935⟩,⟨Z1931,(R (R Z7451 u28 28) u80 80),Z1931,Z1931⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z4823 u12 12) u76 76) u93 93) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u118 118),(R Z6410 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2128 121),(R Z7762 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3452⟩,⟨⟨(R u65 Z415 65),Z4964,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,Z6885,Z1370,Z1370⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3707⟩,⟨⟨Z695,(R Z5310 u120 120),Z695,Z695⟩,⟨(R u65 Z1703 65),Z7084,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 (R u54 Z2774 54) 62),(R (R (R Z4034 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4742 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1002 84),(R (R Z5694 u100 100) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1975 u118 118),(R Z7526 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z293,(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),Z293,Z293⟩,⟨(R u71 Z1167 71),Z6746,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2207,Z3505⟩,⟨⟨Z472,Z5034,Z472,Z472⟩,⟨Z1427,Z6905,Z1427,Z1427⟩,(R u54 Z2579 54),Z3756⟩,⟨⟨(R u7 Z722 7),Z5363,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R Z7156 u99 99),Z1755,Z1755⟩,(R u127 Z2869 127),Z4215⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1018 84),(R Z5750 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2030,Z7607,Z2030,Z2030⟩,Z3341⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4873 u12 12) u76 76) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1219 84),Z6794,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2310,Z3589⟩,⟨⟨Z535,(R Z5229 u93 93),Z535,Z535⟩,⟨(R u126 Z1544 126),(R Z6941 u80 80),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2635,Z3840⟩,⟨⟨(R u65 Z840 65),(R (R Z5451 u100 100) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R Z7265 u99 99),Z1790,Z1790⟩,(R u121 Z2953 121),(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z5826,Z1077,Z1077⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7733 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3386⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z6841 u28 28) u99 99),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u126 Z2388 126),Z3644⟩,⟨⟨(R Z649 u93 93),Z5272,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7000 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2672,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u84 Z894 84),(R (R Z5568 u93 93) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1885,(R Z7322 u28 28),Z1885,Z1885⟩,(R u57 Z3032 57),Z4555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4715 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z943,(R (R Z5647 u117 117) u120 120),Z943,Z943⟩,⟨(R u54 Z1940 54),(R (R Z7469 u80 80) u99 99),(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z3119⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4829 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z6716 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7801 u99 99),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3469⟩,⟨⟨(R u65 Z424 65),Z4989,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z6889,Z1378,Z1378⟩,Z2507,Z3715⟩,⟨⟨(R Z701 u80 80),Z5319,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1714,Z7102,Z1714,Z1714⟩,(R u62 (R u54 Z2783 54) 62),Z4060⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4746 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1006 84),(R Z5700 u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1984 7),(R Z7568 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3303 126)⟩,⟨⟨Z298,(R (R Z4853 u12 12) u76 76),Z298,Z298⟩,⟨(R u71 Z1174 71),(R Z6761 u111 111),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2241 u99 99) u111 111),Z3524⟩,⟨⟨Z484,(R Z5048 u120 120),Z484,Z484⟩,⟨(R u84 Z1435 84),Z6919,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2602,Z3762⟩,⟨⟨(R u71 Z745 71),Z5377,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1759 u100 100),Z7176,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2888,Z4248⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1022 84),(R Z5771 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2042,Z7641,Z2042,Z2042⟩,Z3355⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u120 120),Z6801,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2330,Z3595⟩,⟨⟨(R Z543 u76 76),(R Z5243 u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1553,Z6957,Z1553,Z1553⟩,Z2646,Z3860⟩,⟨⟨(R u65 Z849 65),(R Z5478 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z7273 u99 99),Z1822,Z1822⟩,(R u121 Z2961 121),(R (R Z4411 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4808 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 Z1089 54),(R (R Z5847 u117 117) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2083,(R Z7743 u28 28),Z2083,Z2083⟩,Z3415⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1320,(R Z6846 u28 28),Z1320,Z1320⟩,(R u126 Z2394 126),Z3651⟩,⟨⟨Z653,(R Z5282 u120 120),Z653,Z653⟩,⟨(R Z1653 u80 80),Z7060,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2680,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩,⟨⟨(R u84 Z901 84),(R Z5575 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1899,Z7338,Z1899,Z1899⟩,(R u121 Z3047 121),Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4734 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z950 84),(R Z5661 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1954,(R Z7502 u28 28),Z1954,Z1954⟩,(R u126 Z3209 126)⟩,⟨⟨Z270,(R (R (R Z4835 u12 12) u76 76) u120 120),Z270,Z270⟩,⟨(R u7 Z1143 7),(R Z6721 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2166 108),(R (R Z7824 u99 99) u111 111),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3473⟩,⟨⟨(R u65 Z431 65),(R (R Z4999 u100 100) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,Z6893,Z1387,Z1387⟩,(R u121 Z2541 121),Z3735⟩,⟨⟨Z705,(R Z5324 u120 120),Z705,Z705⟩,⟨Z1729,Z7126,Z1729,Z1729⟩,(R u62 (R u54 Z2790 54) 62),Z4091⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4768 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1010 84),(R Z5713 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1992 7),(R Z7589 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3321⟩,⟨⟨(R u7 Z310 7),(R (R Z4860 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1191,(R Z6769 u28 28),Z1191,Z1191⟩,(R u108 Z2280 108),Z3550⟩,⟨⟨(R Z488 u76 76),Z5197,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R Z6925 u99 99),Z1461,Z1461⟩,(R Z2611 u118 118),Z3799⟩,⟨⟨(R Z779 u12 12),(R Z5404 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1764 u100 100),Z7204,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2897,Z4275⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4791 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R (R Z5783 u117 117) u120 120),Z1046,Z1046⟩,⟨Z2052,(R Z7689 u28 28),Z2052,Z2052⟩,Z3373⟩,⟨⟨(R u71 Z332 71),(R (R Z4884 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),Z6813,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2345 u111 111) u125 125),Z3615⟩,⟨⟨Z609,(R (R Z5255 u100 100) u120 120),Z609,Z609⟩,⟨(R u127 Z1586 127),Z6976,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2662 u99 99),Z3864⟩,⟨⟨(R u65 Z856 65),(R Z5513 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,(R Z7295 u80 80),Z1830,Z1830⟩,(R u126 (R u121 Z2992 121) 126),(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4813 u12 12) u76 76) u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1108,Z5855,Z1108,Z1108⟩,⟨(R u121 Z2112 121),(R (R Z7748 u28 28) u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3427⟩,⟨⟨(R u71 Z366 71),(R Z4933 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1338,Z6861,Z1338,Z1338⟩,Z2423,Z3663⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5295 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1658 u80 80),Z7066,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u84 Z2696 84),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u84 Z905 84),(R Z5593 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1920 u117 117),(R Z7357 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u127 (R u121 Z3057 121) 127),(R Z4640 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4738 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z998 84),(R Z5675 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1968,(R Z7515 u99 99),Z1968,Z1968⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z287,(R (R (R Z4841 u12 12) u76 76) u100 100),Z287,Z287⟩,⟨(R u71 Z1158 71),(R Z6733 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2187,Z3498⟩,⟨⟨Z459,Z5014,Z459,Z459⟩,⟨Z1392,(R Z6898 u111 111),Z1392,Z1392⟩,(R Z2556 u117 117),Z3750⟩,⟨⟨(R u7 Z714 7),(R Z5338 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1738,Z7146,Z1738,Z1738⟩,Z2832,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4774 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1014 84),(R Z5739 u117 117),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1997 7),(R (R Z7594 u28 28) u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3328⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),(R Z6785 u80 80),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u108 (R (R Z2292 u76 76) u100 100) 108),Z3569⟩,⟨⟨(R Z492 u76 76),Z5211,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6936 u28 28) u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2620,Z3823⟩,⟨⟨Z811,(R Z5415 u120 120),Z811,Z811⟩,⟨Z1773,Z7246,Z1773,Z1773⟩,(R u57 Z2947 57),(R Z4303 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5808 u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2058,(R Z7705 u99 99),Z2058,Z2058⟩,Z3380⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),Z6831,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 Z2380 126),Z3620⟩,⟨⟨Z629,(R Z5265 u120 120),Z629,Z629⟩,⟨(R u127 Z1598 127),Z6990,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2667,Z3881⟩,⟨⟨Z882,(R (R Z5539 u93 93) u120 120),Z882,Z882⟩,⟨(R Z1839 u44 44),(R Z7301 u80 80),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z3018,(R Z4539 u117 117)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4818 u12 12) u76 76) u93 93),Z194,Z194⟩,⟨Z1119,(R (R Z5863 u117 117) u120 120),Z1119,Z1119⟩,⟨(R u121 Z2121 121),(R (R Z7753 u28 28) u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3445⟩,⟨⟨Z387,Z4942,Z387,Z387⟩,⟨Z1358,(R Z6875 u111 111),Z1358,Z1358⟩,(R Z2427 u63 63),Z3690⟩,⟨⟨Z683,(R Z5303 u117 117),Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z7076 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u54 Z2729 54),(R (R Z4017 u12 12) u76 76)⟩,⟨⟨Z909,(R Z5614 u120 120),Z909,Z909⟩,⟨Z1924,(R (R (R Z7446 u28 28) u80 80) u99 99),Z1924,Z1924⟩,Z3071,Z4687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4710 u117 117) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),(R Z5640 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u54 Z1934 54),(R (R Z7461 u80 80) u99 99),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u118 118),Z6713,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2131,(R Z7768 u28 28),Z2131,Z2131⟩,Z3454⟩,⟨⟨(R u65 Z418 65),(R (R Z4976 u93 93) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R Z6886 u80 80),Z1372,Z1372⟩,(R u108 Z2491 108),Z3708⟩,⟨⟨Z696,Z5314,Z696,Z696⟩,⟨(R u65 Z1704 65),Z7090,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 (R u54 Z2777 54) 62),(R (R (R Z4038 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4743 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1003 84),(R (R Z5695 u100 100) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1976 u118 118),(R Z7539 u99 99),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z294,(R (R Z4849 u12 12) u76 76),Z294,Z294⟩,⟨(R u71 Z1169 71),Z6756,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2210 u44 44),Z3506⟩,⟨⟨Z473,Z5042,Z473,Z473⟩,⟨(R u84 Z1429 84),Z6906,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2589,Z3757⟩,⟨⟨(R u7 Z723 7),(R Z5370 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z7158,Z1756,Z1756⟩,(R (R Z2874 u117 117) u120 120),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4784 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1019 84),(R Z5758 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2035,(R Z7613 u99 99),Z2035,Z2035⟩,Z3351⟩,⟨⟨(R u71 Z321 71),(R (R Z4876 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1220 84),Z6795,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2316 u46 46) u61 61),Z3591⟩,⟨⟨Z538,(R (R Z5231 u93 93) u117 117),Z538,Z538⟩,⟨(R u126 Z1545 126),(R Z6944 u80 80),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2640,Z3854⟩,⟨⟨(R u65 Z843 65),(R Z5460 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z7267,Z1791,Z1791⟩,(R u121 Z2955 121),(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4802 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R Z5832 u117 117) u120 120),Z1079,Z1079⟩,⟨(R Z2080 u120 120),(R (R Z7734 u28 28) u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3388⟩,⟨⟨(R u7 Z341 7),(R (R Z4896 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6842 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u126 Z2390 126),Z3645⟩,⟨⟨(R Z650 u93 93),(R Z5273 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7011,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2674,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨Z895,(R (R Z5569 u93 93) u120 120),Z895,Z895⟩,⟨Z1893,Z7332,Z1893,Z1893⟩,(R u57 Z3033 57),(R Z4577 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4716 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z945 84),(R Z5648 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u54 Z1943 54),(R (R Z7472 u80 80) u99 99),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u126 Z3202 126)⟩,⟨⟨Z247,(R (R Z4832 u12 12) u76 76),Z247,Z247⟩,⟨(R u7 Z1137 7),Z6717,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7809 u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3470⟩,⟨⟨(R u65 Z427 65),(R Z4995 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z6890,Z1379,Z1379⟩,(R u57 Z2509 57),Z3719⟩,⟨⟨(R Z702 u80 80),Z5320,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1723,Z7105,Z1723,Z1723⟩,(R u62 (R u54 Z2786 54) 62),(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5702 u100 100) u117 117) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1986 7),Z7577,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z302 7),(R (R Z4854 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),Z6762,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u108 Z2269 108),Z3545⟩,⟨⟨Z485,(R (R Z5051 u117 117) u120 120),Z485,Z485⟩,⟨(R u84 Z1438 84),Z6920,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2607 u118 118),Z3763⟩,⟨⟨(R u71 Z748 71),Z5395,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1760 u100 100),(R (R Z7192 u28 28) u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u54 Z2890 54),Z4263⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4788 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5775 u117 117),Z1023,Z1023⟩,⟨Z2044,(R (R Z7645 u28 28) u99 99),Z2044,Z2044⟩,Z3357⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z6808 u28 28),Z1235,Z1235⟩,Z2339,Z3596⟩,⟨⟨(R Z544 u76 76),(R Z5252 u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1554,(R Z6961 u28 28),Z1554,Z1554⟩,Z2652,Z3861⟩,⟨⟨(R u65 Z851 65),(R Z5495 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,(R (R Z7275 u99 99) u111 111),Z1824,Z1824⟩,(R u121 Z2962 121),(R (R Z4412 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5848 u117 117),Z1103,Z1103⟩,⟨(R u57 Z2086 57),(R (R Z7745 u28 28) u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3422⟩,⟨⟨(R u71 Z361 71),Z4926,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1322,(R Z6856 u99 99),Z1322,Z1322⟩,Z2396,Z3653⟩,⟨⟨Z654,(R Z5288 u117 117),Z654,Z654⟩,⟨Z1654,(R Z7061 u99 99),Z1654,Z1654⟩,Z2683,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R u84 Z902 84),(R (R Z5578 u93 93) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1902,(R Z7340 u111 111),Z1902,Z1902⟩,(R u121 Z3048 121),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4735 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z952 84),(R Z5667 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1957,(R Z7505 u99 99),Z1957,Z1957⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z271,(R (R Z4836 u12 12) u76 76),Z271,Z271⟩,⟨(R u7 Z1145 7),Z6723,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2173 108),(R Z7825 u99 99),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3475⟩,⟨⟨Z436,Z5003,Z436,Z436⟩,⟨Z1388,(R Z6894 u99 99),Z1388,Z1388⟩,(R u121 Z2542 121),Z3737⟩,⟨⟨(R u7 Z707 7),(R Z5330 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,(R Z7129 u28 28),Z1734,Z1734⟩,(R u62 (R u54 Z2792 54) 62),Z4095⟩⟩,⟨⟨⟨Z35,(R (R Z4771 u12 12) u76 76),Z35,Z35⟩,⟨(R u84 Z1011 84),(R Z5714 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1993 7),(R (R Z7590 u28 28) u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3322⟩,⟨⟨(R u7 Z312 7),(R (R Z4861 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1197,Z6771,Z1197,Z1197⟩,(R u108 (R Z2289 u100 100) 108),Z3563⟩,⟨⟨(R Z489 u76 76),Z5202,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6926,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2612 u118 118),Z3806⟩,⟨⟨(R Z780 u12 12),(R Z5405 u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1768,(R Z7217 u28 28),Z1768,Z1768⟩,(R u57 Z2939 57),Z4283⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4792 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,Z5790,Z1049,Z1049⟩,⟨Z2053,(R (R Z7690 u28 28) u99 99),Z2053,Z2053⟩,Z3375⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),Z6818,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2346 u125 125),Z3616⟩,⟨⟨Z615,Z5258,Z615,Z615⟩,⟨(R u127 Z1588 127),Z6980,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R Z2663 u99 99),Z3866⟩,⟨⟨Z859,(R (R Z5518 u93 93) u120 120),Z859,Z859⟩,⟨Z1831,(R (R Z7297 u28 28) u80 80),Z1831,Z1831⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4504 u100 100) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1113,(R (R Z5857 u117 117) u120 120),Z1113,Z1113⟩,⟨(R u121 Z2115 121),(R (R Z7749 u28 28) u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3428⟩,⟨⟨(R u71 Z367 71),(R Z4934 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1339,(R Z6864 u99 99),Z1339,Z1339⟩,(R Z2424 u63 63),Z3665⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5299 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1659,(R (R Z7072 u28 28) u80 80),Z1659,Z1659⟩,(R u84 Z2701 84),(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R u84 Z906 84),Z5606,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1921 u117 117),(R (R Z7413 u28 28) u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z3058 121),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z999 84),(R Z5680 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1971 u118 118),Z7520,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z289,(R (R (R Z4842 u12 12) u76 76) u100 100),Z289,Z289⟩,⟨(R u71 Z1161 71),(R Z6738 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2189,Z3500⟩,⟨⟨Z460,(R Z5017 u117 117),Z460,Z460⟩,⟨Z1393,Z6899,Z1393,Z1393⟩,Z2560,Z3752⟩,⟨⟨(R u7 Z716 7),Z5350,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z7147,Z1743,Z1743⟩,Z2848,Z4115⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4777 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1015 84),(R Z5740 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2007 71),(R Z7595 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3333⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1209 84),(R (R Z6786 u80 80) u99 99),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u108 (R (R Z2293 u76 76) u100 100) 108),Z3570⟩,⟨⟨(R Z514 u12 12),Z5216,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1539 126),(R Z6938 u80 80),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2623,Z3830⟩,⟨⟨(R u1 Z814 1),(R (R Z5428 u93 93) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R (R Z7250 u28 28) u99 99),Z1787,Z1787⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4307⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5811 u117 117) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2071,Z7707,Z2071,Z2071⟩,Z3382⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z6832 u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2382 126),Z3633⟩,⟨⟨Z632,Z5266,Z632,Z632⟩,⟨(R Z1600 u93 93),(R Z6993 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2668,(R (R Z3973 u12 12) u76 76)⟩,⟨⟨(R Z887 u20 20),(R (R Z5548 u93 93) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1844 u44 44),(R Z7302 u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u57 Z3020 57),(R Z4543 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5866 u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2123 121),(R Z7754 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3446⟩,⟨⟨(R u1 Z389 1),(R Z4949 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),Z6876,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2454,Z3691⟩,⟨⟨Z684,(R Z5304 u120 120),Z684,Z684⟩,⟨(R u65 Z1692 65),(R Z7077 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2735,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨Z910,Z5615,Z910,Z910⟩,⟨Z1925,(R (R Z7447 u28 28) u80 80),Z1925,Z1925⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4695 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4711 u117 117) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),Z5641,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u54 Z1936 54),(R Z7463 u80 80),(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z6714,Z1129,Z1129⟩,⟨Z2136,(R Z7798 u99 99),Z2136,Z2136⟩,Z3456⟩,⟨⟨(R u65 Z421 65),(R Z4977 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z6887,Z1373,Z1373⟩,(R u108 Z2497 108),Z3710⟩,⟨⟨(R Z699 u80 80),(R Z5315 u100 100),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1706 u99 99),Z7093,(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u62 (R u54 Z2780 54) 62),Z4055⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4744 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1004 84),(R Z5696 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1977,Z7541,Z1977,Z1977⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z295,(R (R Z4850 u12 12) u76 76),Z295,Z295⟩,⟨(R u71 Z1171 71),(R Z6757 u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u108 Z2219 108),Z3519⟩,⟨⟨Z476,(R Z5044 u120 120),Z476,Z476⟩,⟨(R u84 Z1431 84),(R Z6910 u99 99),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2590,Z3759⟩,⟨⟨(R u7 Z725 7),Z5373,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,Z7165,Z1757,Z1757⟩,Z2884,(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4785 u12 12) u76 76) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1020 84),Z5761,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2038,(R Z7633 u28 28),Z2038,Z2038⟩,Z3352⟩,⟨⟨(R u71 Z322 71),(R (R Z4877 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,Z6798,Z1222,Z1222⟩,(R (R Z2318 u46 46) u61 61),Z3593⟩,⟨⟨(R Z540 u76 76),(R (R Z5232 u93 93) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1546 126),(R Z6949 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2643,Z3858⟩,⟨⟨(R u65 Z845 65),(R Z5461 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R Z7269 u111 111),Z1819,Z1819⟩,(R u121 Z2956 121),(R (R Z4409 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4803 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5839 u117 117),Z1082,Z1082⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z7741 u28 28) u99 99),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3390⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z4898 u12 12) u76 76) u117 117) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6843 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u126 Z2391 126),Z3647⟩,⟨⟨(R Z651 u93 93),(R Z5274 u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7053 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2677,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z897,(R (R Z5573 u93 93) u117 117),Z897,Z897⟩,⟨Z1897,(R Z7333 u28 28),Z1897,Z1897⟩,(R u127 (R u121 Z3045 121) 127),(R Z4579 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4723 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z947 84),(R Z5650 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1951,(R Z7481 u80 80),Z1951,Z1951⟩,(R u126 Z3203 126)⟩,⟨⟨Z268,(R (R Z4833 u12 12) u76 76),Z268,Z268⟩,⟨(R u7 Z1139 7),Z6719,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7810,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3471⟩,⟨⟨(R u65 Z428 65),(R Z4997 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z6891 u28 28),Z1384,Z1384⟩,(R u57 Z2518 57),Z3722⟩,⟨⟨Z703,Z5321,Z703,Z703⟩,⟨Z1724,Z7107,Z1724,Z1724⟩,(R u62 (R u54 Z2787 54) 62),Z4079⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1008 84),(R (R Z5705 u100 100) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1987 7),(R Z7578 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3317⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R Z6764 u80 80),Z1182,Z1182⟩,(R u108 Z2271 108),Z3546⟩,⟨⟨Z486,(R Z5052 u117 117),Z486,Z486⟩,⟨(R Z1443 u76 76),(R Z6922 u28 28),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R Z2608 u118 118),Z3789⟩,⟨⟨Z761,(R Z5400 u120 120),Z761,Z761⟩,⟨(R Z1761 u100 100),(R Z7200 u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u54 Z2891 54),Z4271⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4789 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R Z5776 u120 120),Z1032,Z1032⟩,⟨Z2047,(R Z7647 u28 28),Z2047,Z2047⟩,Z3359⟩,⟨⟨(R u71 Z330 71),(R (R Z4881 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),Z6810,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2342 u111 111) u125 125),Z3613⟩,⟨⟨Z545,(R Z5253 u100 100),Z545,Z545⟩,⟨Z1555,(R Z6972 u28 28),Z1555,Z1555⟩,Z2657,Z3862⟩,⟨⟨(R u65 Z853 65),Z5497,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R Z7276 u99 99),Z1825,Z1825⟩,(R u121 Z2963 121),(R Z4415 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4810 u12 12) u76 76) u120 120),Z141,Z141⟩,⟨Z1104,(R Z5850 u120 120),Z1104,Z1104⟩,⟨(R u57 Z2089 57),(R Z7746 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3424⟩,⟨⟨(R u71 Z363 71),Z4930,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1336,Z6858,Z1336,Z1336⟩,Z2402,Z3656⟩,⟨⟨Z657,(R Z5289 u120 120),Z657,Z657⟩,⟨(R Z1656 u80 80),Z7062,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2689 u20 20),(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1908,(R Z7354 u28 28),Z1908,Z1908⟩,(R u127 (R u121 Z3055 121) 127),(R Z4610 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4736 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,(R (R Z5668 u100 100) u117 117),Z969,Z969⟩,⟨Z1961,Z7510,Z1961,Z1961⟩,(R u127 Z3255 127)⟩,⟨⟨Z272,(R (R (R Z4838 u12 12) u76 76) u100 100),Z272,Z272⟩,⟨(R u7 Z1146 7),(R Z6724 u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2175 108),(R (R Z7830 u99 99) u111 111),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3489⟩,⟨⟨Z440,Z5006,Z440,Z440⟩,⟨Z1389,Z6895,Z1389,Z1389⟩,(R u121 Z2547 121),Z3739⟩,⟨⟨(R u7 Z710 7),(R (R Z5336 u93 93) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,(R (R Z7130 u28 28) u99 99),Z1735,Z1735⟩,Z2825,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1012 84),(R Z5722 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1995 7),(R Z7591 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3323⟩,⟨⟨(R u7 Z314 7),(R (R Z4862 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),(R Z6772 u99 99),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),Z3564⟩,⟨⟨(R Z490 u76 76),(R Z5205 u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6927,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2613,Z3818⟩,⟨⟨Z782,(R Z5409 u120 120),Z782,Z782⟩,⟨Z1770,Z7227,Z1770,Z1770⟩,(R u57 Z2940 57),Z4284⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4793 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u93 93),(R Z5793 u120 120),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2054,(R Z7692 u28 28),Z2054,Z2054⟩,Z3376⟩,⟨⟨Z334,(R (R Z4887 u12 12) u76 76),Z334,Z334⟩,⟨(R u121 Z1265 121),Z6828,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2347 u111 111) u125 125),Z3618⟩,⟨⟨Z621,Z5262,Z621,Z621⟩,⟨(R u127 Z1589 127),(R Z6982 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R Z2664 u99 99),Z3868⟩,⟨⟨Z864,(R Z5519 u93 93),Z864,Z864⟩,⟨Z1834,(R Z7299 u80 80),Z1834,Z1834⟩,(R u126 (R u121 Z2997 121) 126),(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4815 u12 12) u76 76) u93 93),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1114,(R Z5858 u117 117),Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R (R (R Z7751 u28 28) u99 99) u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3441⟩,⟨⟨(R u71 Z370 71),Z4937,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1340,(R (R Z6866 u99 99) u111 111),Z1340,Z1340⟩,(R Z2425 u63 63),Z3670⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5300 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z7074 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u84 Z2707 84),(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z907,Z5609,Z907,Z907⟩,⟨(R Z1922 u117 117),(R (R Z7444 u28 28) u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z3059 121),(R Z4680 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4740 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1000 84),(R Z5691 u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1973 u118 118),(R Z7523 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z291,(R (R (R Z4843 u12 12) u76 76) u100 100),Z291,Z291⟩,⟨(R u71 Z1163 71),(R Z6741 u99 99),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2200,Z3501⟩,⟨⟨(R Z462 u12 12),(R Z5018 u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1421,Z6900,Z1421,Z1421⟩,(R u54 Z2573 54),Z3753⟩,⟨⟨(R u7 Z719 7),(R Z5358 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,Z7150,Z1744,Z1744⟩,(R Z2850 u63 63),Z4116⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4778 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1016 84),(R (R Z5747 u117 117) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2013 71),(R Z7596 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3337⟩,⟨⟨(R u71 Z318 71),(R (R Z4866 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,(R Z6788 u80 80),Z1210,Z1210⟩,(R u108 (R (R Z2294 u76 76) u100 100) 108),Z3572⟩,⟨⟨(R Z515 u12 12),(R Z5218 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1541 126),(R (R Z6939 u80 80) u99 99),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2632,Z3833⟩,⟨⟨(R u1 Z817 1),(R Z5446 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z7252 u28 28),Z1788,Z1788⟩,(R u121 Z2949 121),Z4331⟩⟩,⟨⟨⟨Z87,(R (R Z4797 u12 12) u76 76),Z87,Z87⟩,⟨(R (R Z1075 u93 93) u117 117),Z5817,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7713 u99 99),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3384⟩,⟨⟨(R u7 Z338 7),(R (R Z4892 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z6834,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2384 126),Z3635⟩,⟨⟨(R Z646 u93 93),Z5268,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1606,(R (R Z6994 u28 28) u99 99),Z1606,Z1606⟩,Z2669,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u84 Z891 84),(R Z5559 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,(R Z7305 u80 80),Z1871,Z1871⟩,(R u57 Z3021 57),(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5869 u117 117) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2125 121),(R (R Z7760 u28 28) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3449⟩,⟨⟨(R u1 Z392 1),Z4950,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R Z6881 u111 111),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2463,Z3692⟩,⟨⟨Z686,(R (R Z5307 u117 117) u120 120),Z686,Z686⟩,⟨(R u65 Z1694 65),(R Z7080 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2738,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨Z915,Z5626,Z915,Z915⟩,⟨Z1928,(R (R Z7448 u28 28) u80 80),Z1928,Z1928⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4699 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22689 ok22689)
