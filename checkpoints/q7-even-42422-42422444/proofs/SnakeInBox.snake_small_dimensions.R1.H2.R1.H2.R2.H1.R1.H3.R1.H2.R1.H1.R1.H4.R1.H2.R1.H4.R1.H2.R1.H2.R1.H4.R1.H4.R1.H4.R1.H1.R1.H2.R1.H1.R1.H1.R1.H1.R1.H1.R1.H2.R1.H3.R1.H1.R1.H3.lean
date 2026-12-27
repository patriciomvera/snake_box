import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s43779 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 7305658325498614562824) (lf 90117)) (node (lf 1008911880453062800) (lf 12080414772) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 96111964126363120197550110) (lf 1116987273641771052) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 117654455795798) (lf 1843297) (lf 1843297))) (node (node (lf 106507) (lf 3473779) (lf 8191075026037589147668) (lf 106507)) (node (lf 401449) (lf 131956428636256) (lf 401449) (lf 401449)) (node (lf 729157) (lf 1080962874132430900) (lf 729157) (lf 729157)) (node (lf 1630363545428901930) (lf 1130480481410842632) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879587985) (lf 94567328858156) (lf 891803990382592038) (lf 11879587985)) (node (lf 7449468967) (lf 1080949679992815644) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 8855491097756464660534) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 137998776123414) (lf 2023651) (lf 2023651))) (node (node (lf 711654513434574986) (lf 128652189450330) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4228309031) (lf 6863008545114027376684) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881943) (lf 1116998268757950528) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 1130511270421233712) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204359) (lf 3342667) (lf 7969876220142187741192) (lf 1204359)) (node (lf 29140078338083) (lf 105565599039546) (lf 29140078338083) (lf 29140078338083)) (node (lf 5570650179) (lf 8633913994989921583156) (lf 5570650179) (lf 5570650179)) (node (lf 123709890896033) (lf 8855491115348650704982) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112711552835717) (lf 3441023) (lf 7305658333195195957270) (lf 112711552835717)) (node (lf 58827831894059) (lf 9150359765465805717532) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385855918090) (lf 9150422830154240180278) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 1130522262853320712) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 837769595577647158) (lf 882802288551772208) (lf 14161207443)) (node (lf 91882494649641645491159056) (lf 7527082322370501181480) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 101553901350691461298487312) (lf 9150539925943575281722) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007221) (lf 1130512368456482842) (lf 2007221) (lf 2007221))) (node (node (lf 10478020867438799912972) (lf 94568469331996) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 3691421737) (lf 8633913990591875072044) (lf 3691421737) (lf 3691421737)) (node (lf 66526426882133) (lf 9150539935839179931724) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 1130512371275055172) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 6493920523659648335884) (lf 2483134469)) (node (lf 810742502000967812) (lf 116561923440716) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042086981) (lf 8265060178308352278580) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1117021358502264922) (lf 7449927719) (lf 7449927719))) (node (node (lf 1187975) (lf 1138778) (lf 765696603209416730) (lf 1187975)) (node (lf 26941055131661) (lf 819740900128636956) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104460) (lf 8633995060882726027318) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131957436268750) (lf 137998105034764) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 954862087519248530) (lf 1008908577555300359) (lf 1071978764487606334) (lf 954862087519248530)) (node (lf 8855234388183685070992) (lf 9150449844055423057960) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107619411) (lf 1053944574500454458) (lf 6107619411) (lf 6107619411)) (node (lf 16712106200) (lf 1130534359092019232) (lf 16712106200) (lf 16712106200))) (node (node (lf 6375612447) (lf 102265856147496) (lf 6375612447) (lf 6375612447)) (node (lf 33539064422427) (lf 918828888695078956) (lf 33539064422427) (lf 33539064422427)) (node (lf 136354476007638) (lf 1053954470105088076) (lf 136354476007638) (lf 136354476007638)) (node (lf 3293473) (lf 1130534361910591562) (lf 3293473) (lf 3293473)))) (node (node (node (lf 319495) (lf 3539301) (lf 7231862344203410636812) (lf 319495)) (node (lf 26940786663461) (lf 14362034262) (lf 26940786663461) (lf 26940786663461)) (node (lf 117661100425350) (lf 8634040095779488186420) (lf 117661100425350) (lf 117661100425350)) (node (lf 925797) (lf 1117021358502264934) (lf 925797) (lf 925797))) (node (node (lf 2214731789) (lf 1053928081825431563) (lf 8191327234213792120864) (lf 2214731789)) (node (lf 130304007577741) (lf 8265006121918684200988) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 100062403969078) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919390896) (lf 134700107022356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7896026205551422750854) (lf 112159515000908) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388627) (lf 1116985074618499112) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 8265096213702441074752) (lf 119311307415701) (lf 119311307415701)) (node (lf 210014103650366) (lf 1130514568285077542) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10625612834976808796176) (lf 117659287601196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4094124077) (lf 94564711612460) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 1117009263874228308) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 7231799291609604079624) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3244351) (lf 765686707604766728) (lf 155659)) (node (lf 2886000675) (lf 136351522422836) (lf 2886000675) (lf 2886000675)) (node (lf 4362592305) (lf 7822239241346715402292) (lf 4362592305) (lf 4362592305)) (node (lf 53332287299617) (lf 1117010363385856086) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1155211) (lf 3187075) (lf 882786895388983316) (lf 1155211)) (node (lf 92919941079177) (lf 16107044964) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973352457) (lf 1116991671688282164) (lf 5973352457) (lf 5973352457)) (node (lf 131407411962027) (lf 1130488177992351752) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1204243) (lf 1053936877918584843) (lf 7674728331454972461094) (lf 1204243)) (node (lf 16040468655) (lf 8855446047466539712540) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 864793389076840506) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 1130517865746268182) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 1053965467167572064) (lf 1286173) (lf 1286173)) (node (lf 34638307680279) (lf 8264961094718503436332) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609976533143) (lf 9150593972437638709312) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293453) (lf 1130522265537675312) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3490125) (lf 8191246156226359771144) (lf 1335435)) (node (lf 55528894341157) (lf 128655343566906) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 7822284277342989189172) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714698912) (lf 123152148201562) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7527046280383705464964) (lf 102263909990407) (lf 891795194289569814) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 7822230220953321111580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509461699) (lf 864791190053584950) (lf 129206509461699) (lf 129206509461699)) (node (lf 7584211051) (lf 1130484879725854732) (lf 7584211051) (lf 7584211051))) (node (node (lf 1220629) (lf 100064886997046) (lf 909834881834975294) (lf 1220629)) (node (lf 132503030849705) (lf 810740298748952616) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353741) (lf 102261293006906) (lf 132506252353741) (lf 132506252353741)) (node (lf 974935) (lf 1130525562596212762) (lf 974935) (lf 974935))) (node (node (lf 121506572230805) (lf 116558702215196) (lf 121506572230805) (lf 121506572230805)) (node (lf 8120623145) (lf 7822284272944942678060) (lf 8120623145) (lf 8120623145)) (node (lf 6510288981) (lf 963882477289128012) (lf 6510288981) (lf 6510288981)) (node (lf 3293467) (lf 1130522266879852612) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 3211615) (lf 7453151215494289850380) (lf 9463472261)) (node (lf 56628540153895) (lf 13691027532) (lf 56628540153895) (lf 56628540153895)) (node (lf 954875284410613892) (lf 9150503893848021368884) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 65428391780391) (lf 1080987063388242016) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1302667) (lf 819211) (lf 7305793443383040573466) (lf 1302667)) (node (lf 26941055082509) (lf 7084387479601361141788) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 8265096208204882935862) (lf 121510062301387) (lf 121510062301387)) (node (lf 131957436039342) (lf 1130517865075179532) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1237015) (lf 1053944576446644282) (lf 7969930296323065118788) (lf 1237015)) (node (lf 3691421747) (lf 954855486019764264) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 9150639005135377612858) (lf 14430134467) (lf 14430134467)) (node (lf 25502318652) (lf 1130500274499485732) (lf 25502318652) (lf 25502318652))) (node (node (lf 4228112407) (lf 117659019165736) (lf 4228112407) (lf 4228112407)) (node (lf 32439015923739) (lf 7896161321232462676012) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 1117004865827815500) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 1103512765488545886) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3441003) (lf 972854491232059404) (lf 1368199)) (node (lf 3288670247) (lf 128657222615126) (lf 3288670247) (lf 3288670247)) (node (lf 5973270597) (lf 98962758123572) (lf 5973270597) (lf 5973270597)) (node (lf 991345) (lf 137998105485324) (lf 991345) (lf 991345))) (node (node (lf 3288473609) (lf 864783496760524840) (lf 7305793448880598712356) (lf 3288473609)) (node (lf 1062946280693907596) (lf 8633995046589074866204) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 1008906378800791606) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 1130512368053829652) (lf 958547) (lf 958547))) (node (node (lf 50029725442067) (lf 116554944118795) (lf 50029725442067) (lf 50029725442067)) (node (lf 3557187605) (lf 9150666016837537234984) (lf 3557187605) (lf 3557187605)) (node (lf 9003002017000365523092) (lf 8855392024062220468288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 1130534359494672422) (lf 3252619) (lf 3252619))) (node (node (lf 106113677910173) (lf 11543560236) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362575901) (lf 1116987273641672748) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 9150593983432754987092) (lf 6510338135) (lf 6510338135)) (node (lf 3211569) (lf 5903651732698609958920) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 891787497708175368) (lf 548883)) (node (lf 6644129827) (lf 117659958689846) (lf 6644129827) (lf 6644129827)) (node (lf 12953452704) (lf 8633895980591412068404) (lf 12953452704) (lf 12953452704)) (node (lf 12986944728738332016672) (lf 8855446079352376918102) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1155085) (lf 3416479) (lf 8191246162823429537812) (lf 1155085)) (node (lf 96768366002340) (lf 16643981414) (lf 96768366002340) (lf 96768366002340)) (node (lf 50033081294923) (lf 7084387493895012302902) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234301610) (lf 1130494775062216712) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422773267) (lf 918833285130780683) (lf 8781559997477323096102) (lf 3422773267)) (node (lf 1071953480082866342) (lf 1116978477548732444) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16040845519) (lf 8855301948771138011194) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 1130491477735243802) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15944730714125) (lf 131948912345099) (lf 15944730714125) (lf 15944730714125)) (node (lf 100617327796375) (lf 8855256905078282829868) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 1116998268758032448) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260687) (lf 138001997414462) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3391829) (lf 8191291192222633558024) (lf 1597603)) (node (lf 99517145063587) (lf 117660629778496) (lf 99517145063587) (lf 99517145063587)) (node (lf 15235342531) (lf 864790091213045812) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 6845923418) (lf 7181475939) (lf 7181475939))) (node (node (lf 385041) (lf 12214951990) (lf 7674728322658879438870) (lf 385041)) (node (lf 6862972516324592599178) (lf 810733701544968220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1053954476615417994) (lf 8633941017687197483062) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584211023) (lf 1130491476795719692) (lf 7584211023) (lf 7584211023))) (node (node (lf 99516339626131) (lf 1080963975456096310) (lf 1071964470836232254) (lf 99516339626131)) (node (lf 132503030833321) (lf 819747497198403624) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069898670284) (lf 1116994970223067194) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16712130743) (lf 1130496975696117792) (lf 16712130743) (lf 16712130743))) (node (node (lf 990879889489084564) (lf 10469802012) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8120705065) (lf 864785693166534700) (lf 8120705065) (lf 8120705065)) (node (lf 123709622509781) (lf 112157031874636) (lf 123709622509781) (lf 123709622509781)) (node (lf 3440925) (lf 1130517868967493702) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 8781316788803793485836) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 117661971955796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 954862083760619572) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 9150639026026098540640) (lf 843877) (lf 843877))) (node (node (lf 1433735) (lf 1138790) (lf 999887084515213344) (lf 1433735)) (node (lf 11068316686594672459788) (lf 837755298638151708) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793849485) (lf 9150539923744552026166) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210993) (lf 1103464382010146836) (lf 7584210993) (lf 7584210993))) (node (node (lf 10256777044239291965446) (lf 105562445135936) (lf 8781560015069509140550) (lf 10256777044239291965446)) (node (lf 3959840803) (lf 1053934678895706152) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 918839883140268096) (lf 48933972254741) (lf 48933972254741)) (node (lf 137455329968348) (lf 1130517866685792292) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10805829783) (lf 11275124776) (lf 10805829783) (lf 10805829783)) (node (lf 11584825526706189451290) (lf 8855392013067104190508) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1558297154224209946) (lf 8265105231896812109908) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326247) (lf 5682227753418909384712) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2751602697) (lf 3211631) (lf 7674737324360576057356) (lf 2751602697)) (node (lf 335911) (lf 819290) (lf 335911) (lf 335911)) (node (lf 663623) (lf 1116991671688183860) (lf 663623) (lf 663623)) (node (lf 13282196226605658701864) (lf 137999716098084) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 5436219409) (lf 1080956278874701864) (lf 7674737337554715590692) (lf 5436219409)) (node (lf 3288719403) (lf 8634031075386093895708) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 9150593966940080570422) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 1130525562193559572) (lf 811059) (lf 811059))) (node (node (lf 85231410240267290920763402) (lf 1008923970718318603) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33538661720085) (lf 7822230229749414133804) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 963875880085143616) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 1130511270018580522) (lf 3416479) (lf 3416479))) (node (node (lf 123705863938193) (lf 100067638165556) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356244535) (lf 8855446056262632734764) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 1117009263874310228) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424565) (lf 7231844327605877866504) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 999873890375680008) (lf 1204357)) (node (lf 12013854883) (lf 12214648886) (lf 12013854883) (lf 12013854883)) (node (lf 12953452704) (lf 7822257255745224917044) (lf 12953452704) (lf 12953452704)) (node (lf 123710025179297) (lf 1080981565830103126) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 693636810148102166) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 7084306414808068325404) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 837769592960401462) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726093) (lf 1130511267736879112) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013707411) (lf 1053941275965161483) (lf 972870983906476074) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 9150638988642703196188) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7583965261) (lf 8633995063081749282874) (lf 7583965261) (lf 7583965261)) (node (lf 958549) (lf 1130496975293464602) (lf 958549) (lf 958549))) (node (node (lf 10477894764999764770828) (lf 131950724382822) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 135252212596886) (lf 7822257251347178405932) (lf 135252212596886) (lf 135252212596886)) (node (lf 9076798001593970114710) (lf 8855491103254022799424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 138003205521470) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 5903624713299868942348) (lf 1409359877)) (node (lf 99517413499013) (lf 12885737536) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 9150449850652492824628) (lf 1613893) (lf 1613893)) (node (lf 6778806341) (lf 128649974825050) (lf 6778806341) (lf 6778806341))) (node (node (lf 647199) (lf 12886040640) (lf 720660606935629850) (lf 647199)) (node (lf 8633913991695749628042) (lf 9150395794262824747036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921869) (lf 918834385582129206) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960495) (lf 1130496974353940492) (lf 7449960495) (lf 7449960495))) (node (node (lf 117110136348821) (lf 918836583665713159) (lf 1071965570347876414) (lf 117110136348821)) (node (lf 132504104607913) (lf 8265006128515753967656) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898653840) (lf 102261427306554) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 991321) (lf 1130512368859136032) (lf 991321) (lf 991321))) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 9150449846254446313516) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570708) (lf 1008918473562914892) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178785) (lf 1130517869235929162) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221666949) (lf 3391845) (lf 693631312589963276) (lf 13221666949)) (node (lf 783718705347707014) (lf 14227914836) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821735768159698950) (lf 9150539922645040398388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 991335) (lf 1080992560946430052) (lf 991335) (lf 991335))) (node (node (lf 1695919) (lf 774704900767711243) (lf 8191237162221244547104) (lf 1695919)) (node (lf 95119232770189) (lf 8855274910680699322396) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 8634040096878999814198) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507191877809) (lf 1103473178103300116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 819742003734659206) (lf 1080969471201902599) (lf 8781650087062056714310) (lf 819742003734659206)) (node (lf 12148170915) (lf 9150593959243499175976) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486509076) (lf 8855355995265201438784) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7449862207) (lf 1130500274633703462) (lf 7449862207) (lf 7449862207))) (node (node (lf 14966579351) (lf 100067101294636) (lf 14966579351) (lf 14966579351)) (node (lf 137451504222362) (lf 8634040091381441675308) (lf 137451504222362) (lf 137451504222362)) (node (lf 15101305037) (lf 1008922871206723668) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 5682272789415183171592) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79174032212100) (lf 3482023) (lf 693635710636474388) (lf 79174032212100)) (node (lf 3288670245) (lf 16643981402) (lf 3288670245) (lf 3288670245)) (node (lf 581641) (lf 8855446060660679245876) (lf 581641) (lf 581641)) (node (lf 61030076604459) (lf 138001997799494) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940557) (lf 864785690750451723) (lf 8781650068370359042084) (lf 14026940557)) (node (lf 3154468903) (lf 1008892084881145884) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1116992771199893558) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 1130493676490096662) (lf 2056437) (lf 2056437))) (node (node (lf 87421711769747) (lf 9328967770) (lf 87421711769747) (lf 87421711769747)) (node (lf 134152566751380) (lf 810742497637990444) (lf 134152566751380) (lf 134152566751380)) (node (lf 103367511432038939215151174) (lf 105559827890240) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 1130522265135022122) (lf 3211529) (lf 3211529))) (node (node (lf 1008894837821505680) (lf 116560312827956) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4362592311) (lf 1080958476085919788) (lf 4362592311) (lf 4362592311)) (node (lf 123160269340830) (lf 8855491114249139077204) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227961) (lf 6272640657369000624136) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 7453232278088559411208) (lf 155653)) (node (lf 1335331) (lf 12080431156) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 8855491092258906521644) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 117654590013526) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 221195) (lf 3506547) (lf 7231862348601457147924) (lf 221195)) (node (lf 3288670217) (lf 136354475212896) (lf 3288670217) (lf 3288670217)) (node (lf 5973254153) (lf 1116991671688265780) (lf 5973254153) (lf 5973254153)) (node (lf 1630361895557480490) (lf 1103463281693196296) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14027071633) (lf 1008900880973791243) (lf 972868784883220518) (lf 14027071633)) (node (lf 7449600047) (lf 1116978477548650524) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 9150639002936354357302) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 1130511268676403222) (lf 2023635) (lf 2023635))) (node (node (lf 837756402579759242) (lf 136348502523994) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228309015) (lf 7084369473998944649260) (lf 4228309015) (lf 4228309015)) (node (lf 135804250415303) (lf 1008911876358930496) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 1130512369932877872) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335431) (lf 3375437) (lf 8191237149027105013768) (lf 1335431)) (node (lf 55528357437477) (lf 12482986042) (lf 55528357437477) (lf 55528357437477)) (node (lf 6644392003) (lf 8855274923874838855732) (lf 6644392003) (lf 6644392003)) (node (lf 123709622460577) (lf 9150639020528540401750) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112711552966797) (lf 3473791) (lf 7969741119849947774998) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 6862999529118679597084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 7527136373262611120182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080994218401956012) (lf 1130525561388253192) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12013756563) (lf 864791188308672523) (lf 972874282441359408) (lf 12013756563)) (node (lf 97318524526761) (lf 810740297943646248) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085573325) (lf 963872580879171642) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 1130514567479771162) (lf 2023543) (lf 2023543))) (node (node (lf 88521223397525) (lf 98966515908636) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120623157) (lf 8855274919476792344620) (lf 8120623157) (lf 8120623157)) (node (lf 6510288983) (lf 963882476483821644) (lf 6510288983) (lf 6510288983)) (node (lf 3195163) (lf 1130514570298343492) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 666609714825691148) (lf 4630618117)) (node (lf 810742502202318980) (lf 117661435084876) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747289283) (lf 918833286741590068) (lf 117111747289283) (lf 117111747289283)) (node (lf 6912794663) (lf 1117024657037197402) (lf 6912794663) (lf 6912794663))) (node (node (lf 1302673) (lf 15033171975) (lf 891797393312825370) (lf 1302673)) (node (lf 33538124898341) (lf 819740900933943324) (lf 33538124898341) (lf 33538124898341)) (node (lf 1495237412451287052) (lf 9150503894947532996662) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957436268718) (lf 1130511268005314572) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 954862087049461892) (lf 102263910334522) (lf 7674737355146901635140) (lf 954862087049461892)) (node (lf 8855301943827497320592) (lf 7822338313941447966760) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430150867) (lf 1080966172667330618) (lf 14430150867) (lf 14430150867)) (node (lf 2056427) (lf 1130494776941264932) (lf 2056427) (lf 2056427))) (node (node (lf 2080595991) (lf 105564391079976) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115755) (lf 918828888829296684) (lf 34638576115755) (lf 34638576115755)) (node (lf 136354476007636) (lf 1080976068271964236) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178789) (lf 1130525566220091472) (lf 3178789) (lf 3178789)))) (node (node (node (lf 581639) (lf 3342697) (lf 8191093036038052151308) (lf 581639)) (node (lf 2751782949) (lf 123159664394326) (lf 2751782949) (lf 2751782949)) (node (lf 117661570228358) (lf 8855401024664405458996) (lf 117661570228358) (lf 117661570228358)) (node (lf 991333) (lf 1117024657037197414) (lf 991333) (lf 991333))) (node (node (lf 3288473613) (lf 1116978478823964700) (lf 7231871364596804927524) (lf 3288473613)) (node (lf 130303739076749) (lf 864776897073512476) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1053942375477100598) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507124760752) (lf 137998641905684) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1269787) (lf 1053954470104891403) (lf 1269787) (lf 1269787)) (node (lf 12550824099) (lf 1080956277062680616) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 954868680830386240) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 1130517866820010022) (lf 3187075) (lf 3187075))) (node (node (lf 10625756950164884652048) (lf 11543461932) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4094124061) (lf 94564845830188) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 1008922871475208276) (lf 1826911) (lf 1826911)) (node (lf 3506477) (lf 7305586267904576503816) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 286731) (lf 3277119) (lf 7969759126551875895304) (lf 286731)) (node (lf 3422871587) (lf 102266795671606) (lf 3422871587) (lf 3422871587)) (node (lf 4362592289) (lf 7896026217641687826484) (lf 4362592289) (lf 4362592289)) (node (lf 1585320401457315920) (lf 1008923970986836054) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1269899) (lf 3219847) (lf 8191237155624174780436) (lf 1269899)) (node (lf 97318121824393) (lf 16643981412) (lf 97318121824393) (lf 97318121824393)) (node (lf 663561) (lf 8855491096656953032756) (lf 663561) (lf 663561)) (node (lf 131407411765419) (lf 1130491476527284232) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675923) (lf 1053936880133685292) (lf 7453376409769309945894) (lf 1543675923)) (node (lf 11745452199) (lf 9150593952646429409308) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 864793389747929146) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 1130522263792844822) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 1053965465221333003) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638307581975) (lf 819749696892747820) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 105559962189888) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162383) (lf 1130525564072607792) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3539277) (lf 8781541966586139164680) (lf 1597579)) (node (lf 55528894275589) (lf 136351925076026) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 7896071253637961613364) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976446263456) (lf 1053965465221333082) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7527046286980976582794) (lf 10469212171) (lf 972859988790198294) (lf 7527046286980976582794)) (node (lf 102816082665643) (lf 7896017197248293535772) (lf 102816082665643) (lf 102816082665643)) (node (lf 927853687049044106) (lf 8265006136212335362102) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856929871) (lf 1130485979237498892) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46732801122323) (lf 100064618643510) (lf 936856480001851454) (lf 46732801122323)) (node (lf 132504104607919) (lf 6863008542915004121128) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085556881) (lf 102261427224634) (lf 123709085556881) (lf 123709085556881)) (node (lf 974903) (lf 1130534358689366042) (lf 974903) (lf 974903))) (node (node (lf 88521223348365) (lf 117658213859356) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362510377) (lf 7896071249239915102252) (lf 4362510377) (lf 4362510377)) (node (lf 66526963769429) (lf 9150548943038434689100) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326235) (lf 1130525565414785092) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 7674512144379207122956) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 13691043916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112163408068740) (lf 7896161325630509187124) (lf 112163408068740) (lf 112163408068740)) (node (lf 61029808136231) (lf 1117015860944076896) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433739) (lf 1138788) (lf 8191291202118238208026) (lf 1433739)) (node (lf 33538124849165) (lf 7527109337371195686940) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323595) (lf 954863183272247350) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344681134) (lf 1130522263121756172) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10256632915856606773254) (lf 1053944576715079738) (lf 8191291225207982391364) (lf 10256632915856606773254)) (node (lf 3959857203) (lf 954855486690852904) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 9150666026733141884986) (lf 14430134419) (lf 14430134419)) (node (lf 2056429) (lf 137999715647524) (lf 2056429) (lf 2056429))) (node (node (lf 6375596055) (lf 11275026472) (lf 6375596055) (lf 6375596055)) (node (lf 11584834534455804051498) (lf 8265096202707324796972) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 50033349713947) (lf 9150639015030982262860) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227943) (lf 1130534363252768862) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3457387) (lf 999876089398935564) (lf 1630343)) (node (lf 26940786663433) (lf 131955757547606) (lf 26940786663433) (lf 26940786663433)) (node (lf 581701) (lf 98962892341300) (lf 581701) (lf 581701)) (node (lf 8121098281) (lf 137998776573974) (lf 8121098281) (lf 8121098281))) (node (node (lf 5435957257) (lf 963862688562855976) (lf 7674728330355460833316) (lf 5435957257)) (node (lf 1062944631225090188) (lf 954848888949997596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 1008906378935009334) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 1130514567077117972) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 1053958870097805396) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074917) (lf 6715425585324827770924) (lf 4094074917) (lf 4094074917)) (node (lf 9003002018649834291348) (lf 9150539929242110165056) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260675) (lf 1130500274902138922) (lf 3260675) (lf 3260675))) (node (node (lf 123705863954589) (lf 128654404042796) (lf 123705863954589) (lf 123705863954589)) (node (lf 4094074925) (lf 1008900881242652716) (lf 4094074925) (lf 4094074925)) (node (lf 6376087639) (lf 116555078467668) (lf 6376087639) (lf 6376087639)) (node (lf 3244337) (lf 6125012661583527231496) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 909801896486092808) (lf 548899)) (node (lf 11208532131) (lf 12214550582) (lf 11208532131) (lf 11208532131)) (node (lf 1581232) (lf 8855256909476329340980) (lf 1581232) (lf 1581232)) (node (lf 1585320401054597152) (lf 9150593984532266614870) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 24740152582149) (lf 3441021) (lf 8191291198819703324692) (lf 24740152582149)) (node (lf 92919873962120) (lf 131957099724906) (lf 92919873962120) (lf 92919873962120)) (node (lf 50032947060803) (lf 7527109351664846848054) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224435015574619766954) (lf 1130496974085505032) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 5570256915) (lf 954862086109429812) (lf 882798990016888874) (lf 5570256915)) (node (lf 1450033) (lf 1053928081826037788) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 9150449853951027707962) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 1130493676758532122) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025429) (lf 136347495727115) (lf 33537051025429) (lf 33537051025429)) (node (lf 135801968320663) (lf 9150404810258172526636) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 1053947873035337792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293455) (lf 138002265882686) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 8781623031379431981064) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 12885639232) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 864790091347263540) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 128649974808666) (lf 7181492323) (lf 7181492323))) (node (node (lf 647185) (lf 12483387450) (lf 7674737329858134196246) (lf 647185)) (node (lf 8633859947400709554314) (lf 810733701679185948) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053955576127045770) (lf 8855301946572114755638) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960551) (lf 738667312554737676) (lf 7449960551) (lf 7449960551))) (node (node (lf 117110136283283) (lf 864793387331960839) (lf 936857579513495614) (lf 117110136283283)) (node (lf 132504104607917) (lf 7084387486198430908456) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008921229322190992) (lf 1008908577824047162) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577650871) (lf 1130500274231050272) (lf 16577650871) (lf 16577650871))) (node (node (lf 990879889489084556) (lf 10469818396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1405158271735988264) (lf 864785693300752428) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 136903762043093) (lf 1053954470105006156) (lf 136903762043093) (lf 136903762043093)) (node (lf 3473693) (lf 1130522267014070342) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 5682272791614206427148) (lf 11074117765)) (node (lf 100616656707747) (lf 14227816532) (lf 100616656707747) (lf 100616656707747)) (node (lf 6912925767) (lf 954862083894837300) (lf 6912925767) (lf 6912925767)) (node (lf 6913040425) (lf 128649974825060) (lf 6913040425) (lf 6913040425))) (node (node (lf 1695879) (lf 15704342539) (lf 7305793446681575456800) (lf 1695879)) (node (lf 97318390292645) (lf 8264979100320919928860) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 963870381855916086) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856716849) (lf 1130485979774369812) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517546408279781031942) (lf 105562445234240) (lf 7969930297422576746566) (lf 84023517546408279781031942)) (node (lf 3959840787) (lf 1116985074618417192) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486623812) (lf 8265060184905422045248) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986864223) (lf 1130525563267301412) (lf 7986864223) (lf 7986864223))) (node (node (lf 14966595743) (lf 128654135607336) (lf 14966595743) (lf 14966595743)) (node (lf 102816351084699) (lf 9150539918246993887276) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558295504352788506) (lf 8634040113371674230868) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162411) (lf 6124949611188743929864) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 8191291194421656813580) (lf 9740061023700435124228)) (node (lf 2751782921) (lf 835674) (lf 2751782921) (lf 2751782921)) (node (lf 5436399625) (lf 1008905279289163828) (lf 5436399625) (lf 5436399625)) (node (lf 1925227) (lf 138000118751274) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 1116985075893731368) (lf 8191246171619522560036) (lf 9731940489)) (node (lf 3288719399) (lf 8855392004271011168284) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 100062404050998) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 1130534358286712852) (lf 679987) (lf 679987))) (node (node (lf 85232590831888008332066826) (lf 117654589980683) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93091568025196665124454420) (lf 7896017206044386557996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641470535) (lf 8634040102376557953088) (lf 52232641470535) (lf 52232641470535)) (node (lf 3482023) (lf 1130512369530224682) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454621) (lf 102266661453876) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356244527) (lf 9150593961442522431532) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025162959) (lf 1053958868151615572) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473717) (lf 7305631303900850290696) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1071931485487349768) (lf 1335429)) (node (lf 12013887651) (lf 128655075131446) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 837768492777685044) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 1053959967663243350) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 8191048005539336503318) (lf 81000833945388945089052676)) (node (lf 32438747504683) (lf 6862963500321660567580) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979607107) (lf 837769593094619190) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726061) (lf 1130512367248523272) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161191059) (lf 1080962874132037643) (lf 999892582073352234) (lf 14161191059)) (node (lf 91882494649641645491191848) (lf 9150666010240467468316) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62128917192781) (lf 9150503897146556252218) (lf 62128917192781) (lf 62128917192781)) (node (lf 958517) (lf 1130500273828397082) (lf 958517) (lf 958517))) (node (node (lf 10478020867438799962132) (lf 136348770959462) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 135252212498582) (lf 837764094731173932) (lf 135252212498582) (lf 135252212498582)) (node (lf 1777753) (lf 9150639008433912496192) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 122053643190334) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 6051198665889813790732) (lf 2483101701)) (node (lf 810742502202319010) (lf 128655746220096) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5704884293) (lf 7822338320538517733428) (lf 5704884293) (lf 5704884293)) (node (lf 6778560549) (lf 131948912361562) (lf 6778560549) (lf 6778560549))) (node (node (lf 647215) (lf 13691347020) (lf 6272640667264605274138) (lf 647215)) (node (lf 1417261) (lf 6863008536317934354460) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 8265060179407863906358) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 792710508083281932) (lf 7449927759) (lf 7449927759))) (node (node (lf 117110136283269) (lf 102260621656071) (lf 972891874627551294) (lf 117110136283269)) (node (lf 132503030800529) (lf 864783494143279144) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728595) (lf 1053944574500438074) (lf 1728595) (lf 1728595)) (node (lf 136905708437720) (lf 1130514567882424352) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214846491) (lf 94569274638376) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399019) (lf 7896125292435443646508) (lf 34638710399019) (lf 34638710399019)) (node (lf 123159866687700) (lf 8634085144969901506636) (lf 123159866687700) (lf 123159866687700)) (node (lf 3211553) (lf 1130522267282505802) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 7453178237092054122508) (lf 13221798021)) (node (lf 819750800968704134) (lf 128657088397396) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118211393151171) (lf 963869282344288308) (lf 118211393151171) (lf 118211393151171)) (node (lf 8121016361) (lf 1117021358502264932) (lf 8121016361) (lf 8121016361))) (node (node (lf 7600842271574581133446) (lf 864776894657298439) (lf 7674737335355692335136) (lf 7600842271574581133446)) (node (lf 130303739125925) (lf 9150422815860589019164) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 8855401025763917086774) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057660081) (lf 1130494775867523092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963857191810515078) (lf 1116998270033264704) (lf 8781650092559614853200) (lf 963857191810515078)) (node (lf 12148170899) (lf 92365822656552) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 9150503900445091135552) (lf 119311307530437) (lf 119311307530437)) (node (lf 210014640652382) (lf 137999849865254) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 999887088878043286) (lf 102266124582956) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1126002723126591642) (lf 8855401020266358947884) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101304989) (lf 116554944168020) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 5903633718300100444168) (lf 3309867) (lf 3309867)))) (node (node (node (lf 756683911430455428) (lf 3359091) (lf 6051252713483388846100) (lf 756683911430455428)) (node (lf 2751766537) (lf 15033204832) (lf 2751766537) (lf 2751766537)) (node (lf 5973352517) (lf 9150593965840568942644) (lf 5973352517) (lf 5973352517)) (node (lf 58830516477995) (lf 138002266234954) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10805715081) (lf 918828887084204043) (lf 7305676356389798494246) (lf 10805715081)) (node (lf 4228243499) (lf 85768618590236) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1053942375477198902) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 1130494776001740822) (lf 2007251) (lf 2007251))) (node (node (lf 102815008792731) (lf 128649974726663) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098977826827436180) (lf 810742497772208172) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151126) (lf 105559962107968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 1130525563669954602) (lf 3227913) (lf 3227913))) (node (node (lf 1008911880453079196) (lf 117659824472116) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341815) (lf 1116987273641754668) (lf 4228341815) (lf 4228341815)) (node (lf 123160269275294) (lf 9150639019429028773972) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277113) (lf 6494001586253917896712) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 7674593206973476683784) (lf 286725)) (node (lf 2617548835) (lf 128654940913716) (lf 2617548835) (lf 2617548835)) (node (lf 4362592317) (lf 9150638997438796218412) (lf 4362592317) (lf 4362592317)) (node (lf 53332690018337) (lf 1053959967663145046) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 352267) (lf 3252619) (lf 7305649324896429572116) (lf 352267)) (node (lf 335881) (lf 835684) (lf 335881) (lf 335881)) (node (lf 565257) (lf 1053941275965571124) (lf 565257) (lf 565257)) (node (lf 130307900137643) (lf 1130484879457419272) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14027202705) (lf 94564711235595) (lf 999890383050096678) (lf 14027202705)) (node (lf 11879702699) (lf 1008892085149630492) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 7527136375461634375738) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 1130512368188047382) (lf 2023603) (lf 2023603))) (node (node (lf 837755303000948874) (lf 136348770959450) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 3691307031) (lf 7822239236948668891180) (lf 3691307031) (lf 3691307031)) (node (lf 119311441649815) (lf 1008911876493148224) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 1130514568956166192) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3440973) (lf 7674737322161552801800) (lf 1597575)) (node (lf 55528894308389) (lf 12483067962) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 9150422829054728552500) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764496) (lf 9150666042126304673878) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 6346382602072256233604) (lf 3506559) (lf 8191102048734865047574) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 7084360458003596869660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813212455107) (lf 7822284278442500816950) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 1130534357481406472) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 864791193341919286) (lf 8781650074967428808752) (lf 14161240211)) (node (lf 132503030849709) (lf 8264952085320225423400) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595533) (lf 9150548933142830039098) (lf 132505178595533) (lf 132505178595533)) (node (lf 991351) (lf 1130517866014703642) (lf 991351) (lf 991351))) (node (node (lf 88521223397517) (lf 100066027552796) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362526761) (lf 9150422824656682041388) (lf 4362526761) (lf 4362526761)) (node (lf 66526963769431) (lf 8265105227498765598796) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 1130517868833275972) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 7231790286609372577804) (lf 2483200005)) (node (lf 1368103) (lf 13690945612) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 918833286875807796) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808365607) (lf 123152148234336) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433745) (lf 15033171979) (lf 972862187813453850) (lf 1433745)) (node (lf 24741897609229) (lf 8633895967397272535068) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920055308) (lf 7896161326730020814902) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1080995317913600174) (lf 1130512367516958732) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7822230220957683957892) (lf 102263910350906) (lf 7969885260326791331908) (lf 7822230220957683957892)) (node (lf 8855301943827497287824) (lf 918826689000734760) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14295916739) (lf 1116994970223165498) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 1130496975964553252) (lf 2056379) (lf 2056379))) (node (node (lf 4228112411) (lf 112161460944936) (lf 4228112411) (lf 4228112411)) (node (lf 34638576115739) (lf 8633995055385167888428) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905995) (lf 1117004865827799116) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195173) (lf 1130534362313244752) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122439) (lf 3359083) (lf 882782497342472204) (lf 1122439)) (node (lf 22542605918217) (lf 14362116182) (lf 22542605918217) (lf 22542605918217)) (node (lf 963883583311200390) (lf 9150548929844295155764) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8120999977) (lf 9150666053121420951658) (lf 8120999977) (lf 8120999977))) (node (node (lf 5435957261) (lf 819747500486737960) (lf 7231889378995314442276) (lf 5435957261)) (node (lf 792728653582860428) (lf 8633941003393546321948) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 1080963973643976758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506990543024) (lf 1103489670777962516) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 32437673631771) (lf 1080976068271767563) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 1116985074618515496) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 954868680964603968) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 1130522264866586662) (lf 3195139) (lf 3195139))) (node (node (lf 87046201075363972919820304) (lf 123156845821996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362575925) (lf 1053936877918961708) (lf 4362575925) (lf 4362575925)) (node (lf 53332690034775) (lf 8634085149367948017748) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 7453160220494521352200) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548875) (lf 3309887) (lf 7305703361494888349704) (lf 548875)) (node (lf 6644097059) (lf 105565330604086) (lf 6644097059) (lf 6644097059)) (node (lf 35738356162593) (lf 8264961099116549947444) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315872) (lf 1008923971121053782) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1400971) (lf 3375485) (lf 8781532965983954173972) (lf 1400971)) (node (lf 97318121808009) (lf 15704342630) (lf 97318121808009) (lf 97318121808009)) (node (lf 729097) (lf 9150639001836842729524) (lf 729097) (lf 729097)) (node (lf 9224444023324234498250) (lf 1130493675550572552) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1812111379) (lf 1080958476085461003) (lf 7674737338654227218470) (lf 1812111379)) (node (lf 16040452267) (lf 1053928081826021404) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 864793389882146874) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 1130525562327777302) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 1117015862219309152) (lf 18143888236557) (lf 18143888236557)) (node (lf 65425170161703) (lf 819749697026965548) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116066455) (lf 1053947873035321408) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211535) (lf 1130534360165761072) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3178833) (lf 7969903241739952013320) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 112163071557696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 864790090541957172) (lf 13624729795) (lf 13624729795)) (node (lf 1013430876934635680) (lf 1080987063388209242) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 7527046286980775231620) (lf 10470121500) (lf 999881586957074454) (lf 7527046286980775231620)) (node (lf 102815948431523) (lf 810733700873879580) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 864791190724673590) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856929839) (lf 1130488178260787212) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801187861) (lf 100064887095350) (lf 972885277557686334) (lf 46732801187861)) (node (lf 106114751766697) (lf 7084369471799921393704) (lf 106114751766697) (lf 106114751766697)) (node (lf 132505178579089) (lf 1053944574500356154) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986667575) (lf 1130493677161185312) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682645) (lf 10469720092) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120705077) (lf 864785692495446060) (lf 8120705077) (lf 8120705077)) (node (lf 8120901717) (lf 1008918473160212556) (lf 8120901717) (lf 8120901717)) (node (lf 3375389) (lf 1130534361507938372) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 7969660049559096819724) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 131955086458956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 116561454579844) (lf 954862083089530932) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584145509) (lf 1053965465221382240) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695883) (lf 1106022) (lf 7969786161343779700768) (lf 1695883)) (node (lf 11068316686594672508964) (lf 7822257242551085383708) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 114912724082829) (lf 954863183406465078) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 1130525561656688652) (lf 1974385) (lf 1974385))) (node (node (lf 10256777031044682629126) (lf 1116994971498381370) (lf 8781587035567761784900) (lf 10256777031044682629126)) (node (lf 3557187603) (lf 8634031081983163662376) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 7822338327135587500096) (lf 1744981) (lf 1744981)) (node (lf 2056413) (lf 1130512369127571492) (lf 2056413) (lf 2056413))) (node (node (lf 6375858207) (lf 123156577386536) (lf 6375858207) (lf 6375858207)) (node (lf 11584834534455804051482) (lf 954857685714108460) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1558297154224275530) (lf 9150666036628746534988) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260711) (lf 5460866824533992112136) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3506539) (lf 7305793435686459179020) (lf 1122313)) (node (lf 3288670247) (lf 136353804124246) (lf 3288670247) (lf 3288670247)) (node (lf 4765294601) (lf 1053941275965472820) (lf 4765294601) (lf 4765294601)) (node (lf 925737) (lf 137999045009434) (lf 925737) (lf 925737))) (node (node (lf 3288604689) (lf 92368305602600) (lf 8191237164420267802660) (lf 3288604689)) (node (lf 1062946280693858444) (lf 8265096193911231774748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 8634085132875273601078) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 1130517865612050452) (lf 974931) (lf 974931))) (node (node (lf 50031738740763) (lf 1053958868151468043) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074901) (lf 7084360466799689891884) (lf 4094074901) (lf 4094074901)) (node (lf 1761367) (lf 963875879414054976) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 93466340605994) (lf 3293443) (lf 3293443))) (node (node (lf 123708011454623) (lf 131952938975276) (lf 123708011454623) (lf 123708011454623)) (node (lf 4094074909) (lf 1008900881376870444) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 1053958868151599188) (lf 6376054863) (lf 6376054863)) (node (lf 3260721) (lf 693629113566707720) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 936823494652968968) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 123157516910646) (lf 11476967587) (lf 11476967587)) (node (lf 1581216) (lf 9150404814656219037748) (lf 1581216) (lf 1581216)) (node (lf 123710025212113) (lf 117654590095446) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 42334217707533) (lf 3473789) (lf 8781650059574266019860) (lf 42334217707533)) (node (lf 96768366002312) (lf 136355146301546) (lf 96768366002312) (lf 96768366002312)) (node (lf 58829040083011) (lf 7896044233139708969014) (lf 58829040083011) (lf 58829040083011)) (node (lf 9224444022773874507946) (lf 1130500272620437512) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10134659219) (lf 98962757812235) (lf 891806189405847594) (lf 10134659219)) (node (lf 35737416622121) (lf 1080949679992913948) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712209) (lf 918836584605384762) (lf 1712209) (lf 1712209)) (node (lf 991349) (lf 1130494776270176282) (lf 991349) (lf 991349))) (node (node (lf 33537051025421) (lf 136348770959460) (lf 33537051025421) (lf 33537051025421)) (node (lf 100617260679318) (lf 7084387488397454164012) (lf 100617260679318) (lf 100617260679318)) (node (lf 9076770979996205891734) (lf 1080969471202213952) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326223) (lf 138002668585022) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3473749) (lf 5534689831825006821388) (lf 1089541)) (node (lf 99517413531813) (lf 123158187999296) (lf 99517413531813) (lf 99517413531813)) (node (lf 15235375299) (lf 8633941016587685855284) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 131948912345178) (lf 15772442819) (lf 15772442819))) (node (node (lf 385035) (lf 12885426183) (lf 8191246163922941165590) (lf 385035)) (node (lf 8633913991695816810634) (lf 8633886960198017777692) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1679437) (lf 9150449851752004452406) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 1130493675819008012) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 99516339626117) (lf 864793387331960843) (lf 972886377069330494) (lf 99516339626117)) (node (lf 132503030833297) (lf 837761895707918376) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823360118928) (lf 8634085135074296856634) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136356019486902) (lf 137999447212064) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 990878240020267148) (lf 128653330300956) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1405189058732671016) (lf 8633941012189639344172) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 136904298930391) (lf 1117004865827717196) (lf 136904298930391) (lf 136904298930391)) (node (lf 3490077) (lf 1130525565549002822) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 6125012663782550487052) (lf 13221601413)) (node (lf 100617059377319) (lf 123159530176596) (lf 100617059377319) (lf 100617059377319)) (node (lf 56630687883331) (lf 8634031088580233429044) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121098343) (lf 131948912361572) (lf 8121098343) (lf 8121098343))) (node (node (lf 1433759) (lf 16107266160) (lf 7674728328156437577760) (lf 1433759)) (node (lf 97318390292621) (lf 837755299309240348) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 8265105215404137693238) (lf 130306155323589) (lf 130306155323589)) (node (lf 7583965233) (lf 1130488178797658132) (lf 7583965233) (lf 7583965233))) (node (node (lf 118209782145171) (lf 1053947873035026439) (lf 8191291226307494019142) (lf 118209782145171)) (node (lf 12282405043) (lf 1008898682219397160) (lf 12282405043) (lf 12282405043)) (node (lf 12544308436063486623764) (lf 918839883811356736) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986864191) (lf 1130534359360454692) (lf 7986864191) (lf 7986864191))) (node (node (lf 10671579287) (lf 136350717116456) (lf 10671579287) (lf 10671579287)) (node (lf 137451504287914) (lf 963864884297777196) (lf 137451504287914) (lf 137451504287914)) (node (lf 12765570287405265141786) (lf 8855401042256591503444) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195179) (lf 630578718783406088) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92918464454789) (lf 3408241) (lf 5682272796012252938260) (lf 92918464454789)) (node (lf 3288670245) (lf 15704342618) (lf 3288670245) (lf 3288670245)) (node (lf 729159) (lf 1008905279423381556) (lf 729159) (lf 729159)) (node (lf 61030076801099) (lf 138000521404464) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10805715085) (lf 837764092583575559) (lf 8191264186018032074788) (lf 10805715085)) (node (lf 4228259887) (lf 9150539909450900865052) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1053942375477182518) (lf 6375989323) (lf 6375989323)) (node (lf 13651122103079349665842) (lf 1130488178931875862) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 85232590957989897477251082) (lf 1053959969877868630) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 99517816152213) (lf 810742496966901804) (lf 99517816152213) (lf 99517816152213)) (node (lf 65427317907527) (lf 9150548936441364922432) (lf 65427317907527) (lf 65427317907527)) (node (lf 3383707) (lf 1130514568553513002) (lf 3383707) (lf 3383707))) (node (node (lf 123708011454609) (lf 105565196386356) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592315) (lf 94564845912108) (lf 4362592315) (lf 4362592315)) (node (lf 123160269340878) (lf 1080980466318491732) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522869) (lf 6125057697579801018376) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 7305793433487435923464) (lf 1597573)) (node (lf 15235113123) (lf 131953610063926) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 8264979113515059462196) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961617) (lf 1080981565830119510) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 8191075027137100775446) (lf 81000834017446539126980612)) (node (lf 58827026571307) (lf 7084324429206577840156) (lf 58827026571307) (lf 58827026571307)) (node (lf 99739700883462732043010058) (lf 8633913996089433210934) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 1130514566271811592) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403111059) (lf 1080962875944468532) (lf 1071950177185021994) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 774711500924616744) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 7584096337) (lf 954865382295502906) (lf 7584096337) (lf 7584096337)) (node (lf 2040053) (lf 137999044558874) (lf 2040053) (lf 2040053))) (node (node (lf 10478020867438799962124) (lf 1080992560946429963) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1107986125593821334) (lf 837764095402262572) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348821) (lf 9150666030031676768320) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 138003608223806) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 6124985642184786214924) (lf 4630585349)) (node (lf 774711505958748292) (lf 131954281152576) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6778626117) (lf 7896125296833490157620) (lf 6778626117) (lf 6778626117)) (node (lf 13134604253569890156580) (lf 136347495743578) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 81605370723245044590002182) (lf 14227767307) (lf 747682204699901978) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 7084369465202851627036) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 918834386253217846) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 1130500272888872972) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 810733704834072708) (lf 102263641817146) (lf 999913472794427454) (lf 810733704834072708)) (node (lf 132504104607889) (lf 864783494277496872) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839167571) (lf 1080966172667314234) (lf 5839167571) (lf 5839167571)) (node (lf 16712122612) (lf 1130517866417356832) (lf 16712122612) (lf 16712122612))) (node (node (lf 2214846487) (lf 98967321215016) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399003) (lf 918828888023990316) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570708) (lf 9150593979034708475980) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244321) (lf 999910175803162698) (lf 3244321) (lf 3244321)))) (node (node (node (lf 73735) (lf 3457381) (lf 720652910354235404) (lf 73735)) (node (lf 819750800901554310) (lf 131955623329876) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 963883583311200390) (lf 8265105214304626065460) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 843817) (lf 1117024657037197412) (lf 843817) (lf 843817))) (node (node (lf 1187857) (lf 954848888546885643) (lf 8191246169420499304480) (lf 1187857)) (node (lf 97318390243469) (lf 7822284264148849655836) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 9150548930943806783542) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507124990160) (lf 1130496974890811412) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 963870385950048390) (lf 112159514902604) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550856883) (lf 1053934678895788072) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530389) (lf 7896161332227578953792) (lf 119311307530389) (lf 119311307530389)) (node (lf 210014640652350) (lf 1130511269750145062) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1318945) (lf 105564659515436) (lf 1318945) (lf 1318945)) (node (lf 4362575931) (lf 9150548925446248644652) (lf 4362575931) (lf 4362575931)) (node (lf 14832804045) (lf 1053958868151517268) (lf 14832804045) (lf 14832804045)) (node (lf 3375405) (lf 6124994647185017716744) (lf 3375405) (lf 3375405)))) (node (node (node (lf 92368171745412) (lf 3391859) (lf 720657308400746516) (lf 92368171745412)) (node (lf 335909) (lf 15033221216) (lf 335909) (lf 335909)) (node (lf 663621) (lf 98962892423220) (lf 663621) (lf 663621)) (node (lf 1630363545429098570) (lf 138003608412254) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456905) (lf 954857684640038923) (lf 7453250308979743342630) (lf 11879456905)) (node (lf 7449468971) (lf 85768752807964) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1080963973644075062) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 1130496975025029142) (lf 2007219) (lf 2007219))) (node (node (lf 102814874558611) (lf 128651921014874) (lf 102814874558611) (lf 102814874558611)) (node (lf 134152566636692) (lf 8633886968994110799916) (lf 134152566636692) (lf 134152566636692)) (node (lf 119311441748167) (lf 1053947873035239488) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260681) (lf 1130534359763107882) (lf 3260681) (lf 3260681))) (node (node (lf 8265006124671624773776) (lf 12080332852) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4228341807) (lf 1053936877919060012) (lf 4228341807) (lf 4228341807)) (node (lf 1008928926440472734) (lf 9150666041026793046100) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309881) (lf 747672309095251976) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 8781397851398063046664) (lf 548869)) (node (lf 2885984291) (lf 131953475846196) (lf 2885984291) (lf 2885984291)) (node (lf 35738356260913) (lf 9150666019036560490540) (lf 35738356260913) (lf 35738356260913)) (node (lf 53332689952801) (lf 1080981565830021206) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 614411) (lf 3449251) (lf 8191093040436098662420) (lf 614411)) (node (lf 97318121824421) (lf 15704342628) (lf 97318121824421) (lf 97318121824421)) (node (lf 729169) (lf 1080962874132447284) (lf 729169) (lf 729169)) (node (lf 131407411962059) (lf 1130485978969063432) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7674638256168252833928) (lf 94567328956460) (lf 7305793449980110340134) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 8634085118581622439964) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 7822284280641524072506) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 1130514567211335702) (lf 2056403) (lf 2056403))) (node (node (lf 837756402512576650) (lf 123152013983755) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638307680295) (lf 819749696221659180) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631495) (lf 8634085138372831739968) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260685) (lf 1130517867491098672) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3457357) (lf 7969885227341442498568) (lf 1204363)) (node (lf 29140078338053) (lf 12483084346) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624713411) (lf 7527136372163099492404) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714764448) (lf 123152013983834) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7526974222789667537028) (lf 3539327) (lf 7453250300183650320406) (lf 7526974222789667537028)) (node (lf 90068884532267570048622602) (lf 7527082315773431414812) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206375243971) (lf 7896071254737473241142) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 1103463281961631756) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7748434236364146507923) (lf 918834388870463542) (lf 891820483057057854) (lf 7748434236364146507923)) (node (lf 106114751783081) (lf 810740298614734888) (lf 106114751783081) (lf 106114751783081)) (node (lf 132506252353743) (lf 1008908577555562554) (lf 132506252353743) (lf 132506252353743)) (node (lf 974951) (lf 1130522264061280282) (lf 974951) (lf 974951))) (node (node (lf 86322065875085) (lf 105563585773596) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120705079) (lf 7527136367765052981292) (lf 8120705079) (lf 8120705079)) (node (lf 8120901719) (lf 963882477154910284) (lf 8120901719) (lf 8120901719)) (node (lf 3277083) (lf 1103500669115629636) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 7305577262904345001996) (lf 4630814725)) (node (lf 30239321546787) (lf 123158993305676) (lf 30239321546787) (lf 30239321546787)) (node (lf 116561924366530) (lf 8633995059783214399540) (lf 116561924366530) (lf 116561924366530)) (node (lf 56631493189671) (lf 1053965465221365856) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695889) (lf 15033524320) (lf 999883785980330010) (lf 1695889)) (node (lf 33538124898317) (lf 8855256896282189807644) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724082885) (lf 954863182601158710) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317913600174) (lf 1130514566540247052) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 954862087519248516) (lf 1053944574500093959) (lf 8191246189211708604484) (lf 954862087519248516)) (node (lf 1466419) (lf 918826689671823400) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 8855491099955487916090) (lf 14295916691) (lf 14295916691)) (node (lf 958525) (lf 792723702222815268) (lf 958525) (lf 958525))) (node (node (lf 6375596059) (lf 116559507521576) (lf 6375596059) (lf 6375596059)) (node (lf 34638576050203) (lf 9150503889449974857772) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 1080976068271980620) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162407) (lf 1130534362850115672) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3391851) (lf 891789696731430924) (lf 1237127)) (node (lf 2751782949) (lf 14362132566) (lf 2751782949) (lf 2751782949)) (node (lf 5436399685) (lf 1008905279020679220) (lf 5436399685) (lf 5436399685)) (node (lf 827433) (lf 137997837049864) (lf 827433) (lf 827433))) (node (node (lf 2214731785) (lf 837761898996252712) (lf 999889283538468900) (lf 2214731785)) (node (lf 1062946280693907620) (lf 9150449837458353291292) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 1116992771199811638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974965) (lf 1103490770289606676) (lf 974965) (lf 974965))) (node (node (lf 32437539397651) (lf 1117004867103031372) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094074931) (lf 9150638995239772962856) (lf 4094074931) (lf 4094074931)) (node (lf 9003002018649834406036) (lf 8634031095177303195712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227907) (lf 1130525563401519142) (lf 3227907) (lf 3227907))) (node (node (lf 10625756967207516225552) (lf 11543543852) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362575917) (lf 1080958476085837868) (lf 4362575917) (lf 4362575917)) (node (lf 6510338139) (lf 8855446078252865290324) (lf 6510338139) (lf 6510338139)) (node (lf 3178801) (lf 7674521149379438624776) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 882780298319216648) (lf 286739)) (node (lf 3422904355) (lf 112162400469046) (lf 3422904355) (lf 3422904355)) (node (lf 4362477601) (lf 819754094939258932) (lf 4362477601) (lf 4362477601)) (node (lf 1585320401457250336) (lf 8634085150467459645526) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1663115) (lf 3391869) (lf 7674737328758622568468) (lf 1663115)) (node (lf 792726454291169416) (lf 16107044966) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1663051) (lf 9150666023434607001652) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498218) (lf 747672312786239496) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1812127763) (lf 1116987274916986924) (lf 8191246172719034187814) (lf 1812127763)) (node (lf 16040452263) (lf 1080949679992897564) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 8633941019886220738618) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 1130534358420930582) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477275) (lf 128649974808587) (lf 33537319477275) (lf 33537319477275)) (node (lf 65425170161687) (lf 8633895976193365557292) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076798002144061571270) (lf 1080969471202197568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244303) (lf 138001863180350) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3375445) (lf 7969930263337716285448) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 116561118134336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 8265006135112823734324) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 1117015860944044122) (lf 6913040483) (lf 6913040483))) (node (node (lf 253969) (lf 11543863340) (lf 7305793441184017317910) (lf 253969)) (node (lf 129205167055019) (lf 8264952078723155656732) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053955576194228362) (lf 864791190858891318) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7584211047) (lf 720652914045222924) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182836931262867980292) (lf 1053942377691824182) (lf 999906875724562494) (lf 10182836931262867980292)) (node (lf 97318390276241) (lf 7527091329569755938856) (lf 97318390276241) (lf 97318390276241)) (node (lf 132506252353681) (lf 1080966172667232314) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130775) (lf 1130494776672829472) (lf 16712130775) (lf 16712130775))) (node (node (lf 720662262378037388) (lf 123155772080156) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8120606761) (lf 8265006130714777223212) (lf 8120606761) (lf 8120606761)) (node (lf 8120967257) (lf 112156897656908) (lf 8120967257) (lf 8120967257)) (node (lf 3391773) (lf 1130514570432561222) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 8191020978444014092300) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 136353133035596) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 116561924366468) (lf 8265096207105371308084) (lf 116561924366468) (lf 116561924366468)) (node (lf 8121016421) (lf 1080987063388258400) (lf 8121016421) (lf 8121016421))) (node (node (lf 1302663) (lf 835595) (lf 972865486348337184) (lf 1302663)) (node (lf 11068316684945203691532) (lf 7896044218846057807900) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 112713566560397) (lf 8634031089679745056822) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211025) (lf 1130534357749841932) (lf 7584211025) (lf 7584211025))) (node (node (lf 10256777044238822162438) (lf 963875882702389312) (lf 8191327254005001420868) (lf 10256777044238822162438)) (node (lf 3959873587) (lf 92365822574632) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 7896125303430559924288) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 1130514568150859812) (lf 1941725) (lf 1941725))) (node (node (lf 10805829787) (lf 11275108392) (lf 10805829787) (lf 10805829787)) (node (lf 11584834534455803985946) (lf 8634031084182186917932) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1558297154224275482) (lf 963886874530332756) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309863) (lf 5534653800828964536328) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2751537157) (lf 3539307) (lf 7674728317161321299980) (lf 2751537157)) (node (lf 2751782921) (lf 15033172058) (lf 2751782921) (lf 2751782921)) (node (lf 5973352519) (lf 1080962874132348980) (lf 5973352519) (lf 5973352519)) (node (lf 991273) (lf 137999447662624) (lf 991273) (lf 991273))) (node (node (lf 5436088337) (lf 92368305700904) (lf 8781532974780047196196) (lf 5436088337)) (node (lf 1433647) (lf 954848889621086236) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 8855446061760190873654) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 1103503964429336596) (lf 811091) (lf 811091))) (node (node (lf 50031738707987) (lf 1117009264881107028) (lf 50031738707987) (lf 50031738707987)) (node (lf 3557072917) (lf 7527082324569524437036) (lf 3557072917) (lf 3557072917)) (node (lf 52232775720983) (lf 8265105220901695832128) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 138000118300714) (lf 3318163) (lf 3318163))) (node (node (lf 106113677893777) (lf 136350985551916) (lf 106113677893777) (lf 106113677893777)) (node (lf 4094009373) (lf 8634085127377715462188) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 1080980466318475348) (lf 6376054815) (lf 6376054815)) (node (lf 3309873) (lf 6125039683181291503624) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 972852292208803848) (lf 1138821)) (node (lf 11476983971) (lf 12214632502) (lf 11476983971) (lf 11476983971)) (node (lf 12953452704) (lf 7084387492795500675124) (lf 12953452704) (lf 12953452704)) (node (lf 123710025179345) (lf 1053959967663226966) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 42334217805837) (lf 3506557) (lf 5903651740395191353366) (lf 42334217805837)) (node (lf 96768365985928) (lf 136355548954736) (lf 96768365985928) (lf 96768365985928)) (node (lf 58829979623499) (lf 837769592289312822) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177963) (lf 137997836599304) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403094675) (lf 98965375467572) (lf 909820588183765034) (lf 10403094675)) (node (lf 62126769446957) (lf 8855491083462813499420) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510223437) (lf 918836585410691130) (lf 6510223437) (lf 6510223437)) (node (lf 958565) (lf 765696606900404250) (lf 958565) (lf 958565))) (node (node (lf 18143888187405) (lf 128652189450342) (lf 18143888187405) (lf 18143888187405)) (node (lf 135252212596902) (lf 7527109346167288709164) (lf 135252212596902) (lf 135252212596902)) (node (lf 9076798002144061472918) (lf 1116998268758048832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178773) (lf 118755108257854) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3490133) (lf 5682263784414951669772) (lf 872488965)) (node (lf 99517145063557) (lf 12885721152) (lf 99517145063557) (lf 99517145063557)) (node (lf 8338874188302428700867) (lf 8855301945472603127860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 136347495727194) (lf 15772442787) (lf 15772442787))) (node (node (lf 385055) (lf 12885426187) (lf 6125039693076896153626) (lf 385055)) (node (lf 8633913990596238000266) (lf 8855247889082935050268) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921925) (lf 7896125297933001785398) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960527) (lf 1130494775330652172) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108525670533) (lf 864793392365174842) (lf 999907975236206654) (lf 117108525670533)) (node (lf 106114751733905) (lf 864783493472190504) (lf 106114751733905) (lf 106114751733905)) (node (lf 1080987069898670224) (lf 9150593969139103825978) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2039929) (lf 1130511269347491872) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489035404) (lf 131951865233436) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1405189058732654632) (lf 8855301941074556616748) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 136904298930389) (lf 1008918473428697164) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522845) (lf 1130534361642156102) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3375461) (lf 6272586616372495335436) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 14227898452) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 56630687948871) (lf 8855392017465150701620) (lf 56630687948871) (lf 56630687948871)) (node (lf 925799) (lf 136347495743588) (lf 925799) (lf 925799))) (node (node (lf 1695903) (lf 16644137080) (lf 7969876233336327274528) (lf 1695903)) (node (lf 130304007577771) (lf 8633913981795782049820) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 963870382527004726) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792661942320) (lf 1130491477332590612) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 118209782210711) (lf 1053947873035026443) (lf 8191327255104513048646) (lf 118209782210711)) (node (lf 12550840499) (lf 1008898682353614888) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 8633995066380284166208) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986733119) (lf 1130496976098770982) (lf 7986733119) (lf 7986733119))) (node (node (lf 14966579355) (lf 98967589650476) (lf 14966579355) (lf 14966579355)) (node (lf 137451504287898) (lf 8265105209906579554348) (lf 137451504287898) (lf 137451504287898)) (node (lf 15101305045) (lf 9150548947436481200212) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 7231754255613330292744) (lf 3244331) (lf 3244331)))) (node (node (node (lf 756683911430455428) (lf 3457393) (lf 6125012668180596998164) (lf 756683911430455428)) (node (lf 26940786647049) (lf 16107044954) (lf 26940786647049) (lf 26940786647049)) (node (lf 5973270537) (lf 8634085131775761973300) (lf 5973270537) (lf 5973270537)) (node (lf 61030076801067) (lf 16845283390) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 11879456909) (lf 864785690750451719) (lf 8191291207615796346916) (lf 11879456909)) (node (lf 7449485359) (lf 9150548916650155622428) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1080963973644058678) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 1130491477466808342) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897410068490) (lf 9060532314) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 134152566751396) (lf 8264952087519248678956) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232641372183) (lf 1008911876090445888) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 1130517867088445482) (lf 3178761) (lf 3178761))) (node (node (lf 864779649745649808) (lf 112162266251316) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738356211759) (lf 1053936877919043628) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926440472734) (lf 1117009263874326612) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178809) (lf 8191093033839028895752) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 7674728314962298044424) (lf 1138823)) (node (lf 1351717) (lf 136351656640566) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 837768493448773684) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961569) (lf 1117010363385954390) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 112710479126669) (lf 3408255) (lf 7231862349700968775702) (lf 112710479126669)) (node (lf 58827831877675) (lf 8633850931400998748188) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 8855274924974350483510) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177901) (lf 1130517864806744072) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 837769590141796359) (lf 8781541985277836836906) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 8633850937998068514856) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510223377) (lf 8634031091878768312378) (lf 6510223377) (lf 6510223377)) (node (lf 2007253) (lf 1130511268944838682) (lf 2007253) (lf 2007253))) (node (node (lf 10478020865789331144716) (lf 1117021359777448042) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362526773) (lf 837764095536480300) (lf 4362526773) (lf 4362526773)) (node (lf 5973401685) (lf 8634031101774372962380) (lf 5973401685) (lf 5973401685)) (node (lf 3277079) (lf 138004682096702) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 6272559594774731063308) (lf 1409392645)) (node (lf 810740302977712260) (lf 136352327729216) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6778691653) (lf 918833286070501428) (lf 6778691653) (lf 6778691653)) (node (lf 7449927751) (lf 1080992560946430042) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187979) (lf 14362435670) (lf 8191102050933888303130) (lf 1187979)) (node (lf 33538393350187) (lf 7527091322972686172188) (lf 33538393350187) (lf 33538393350187)) (node (lf 1495239061920104516) (lf 918834386387435574) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192090799) (lf 76973666189324) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954848892909928580) (lf 102263910252602) (lf 999917870841004094) (lf 954848892909928580)) (node (lf 7084346957107568115856) (lf 8633941009990616088616) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6107603027) (lf 1116994970223149114) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437720) (lf 1130525562998865952) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 4228128799) (lf 100066832859176) (lf 4228128799) (lf 4228128799)) (node (lf 33539064487963) (lf 8265060173910305767468) (lf 33539064487963) (lf 33539064487963)) (node (lf 136354006221012) (lf 112157031956556) (lf 136354006221012) (lf 136354006221012)) (node (lf 3277089) (lf 1130525565817438282) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 3506533) (lf 7305631306099873546252) (lf 188423)) (node (lf 1384489) (lf 136353669906516) (lf 1384489) (lf 1384489)) (node (lf 113263053914246) (lf 963869283015376948) (lf 113263053914246) (lf 113263053914246)) (node (lf 8121098341) (lf 1080992560946430054) (lf 8121098341) (lf 8121098341))) (node (node (lf 1140957193) (lf 85768618082315) (lf 8191291205416773091360) (lf 1140957193)) (node (lf 130304007577765) (lf 864776896402423836) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 1008906378532306998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507124990128) (lf 1130500273425743892) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 963870386419851398) (lf 112156897542155) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12282388643) (lf 1080956277062664232) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237781) (lf 954868680159297600) (lf 121510599237781) (lf 121510599237781)) (node (lf 210014640521278) (lf 1130512369261789222) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 53330676293661) (lf 112161729380396) (lf 53330676293661) (lf 53330676293661)) (node (lf 4094124085) (lf 1008900880974168108) (lf 4094124085) (lf 4094124085)) (node (lf 14832803997) (lf 1080980466318393428) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 675614715057192968) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92368641532038) (lf 3424627) (lf 7674566191972782178324) (lf 92368641532038)) (node (lf 3288670217) (lf 128657893703776) (lf 3288670217) (lf 3288670217)) (node (lf 5436383241) (lf 1053941275965554740) (lf 5436383241) (lf 5436383241)) (node (lf 1630363545429098538) (lf 138004682154094) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940553) (lf 94564040146955) (lf 8781415882289246978086) (lf 14026940553)) (node (lf 4228243495) (lf 1053928081825939484) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1116992771199909942) (lf 14027448523) (lf 14027448523)) (node (lf 2056439) (lf 1130500273559961622) (lf 2056439) (lf 2056439))) (node (node (lf 6862900449933387776138) (lf 128649974726667) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1499191) (lf 9150395803058917769260) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 1080969471202115648) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293449) (lf 138000520953904) (lf 3293449) (lf 3293449))) (node (node (lf 1008911880453079184) (lf 123157382692916) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4228341791) (lf 1080958476085936172) (lf 4228341791) (lf 4228341791)) (node (lf 122609909481630) (lf 1008923970718351446) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359035) (lf 7231871349203642138632) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p43779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec2982c0ed01d23a2a981c7431b261abc9435301840a093297fc7d525fb4a4c18e52fb8ade381297cc2bd1d694bde368864119f934063a18d010d5e33ea97acf610c963eba94ad2950139485e90b831ca5e711cc7b152f1a5a246928b8c6f50e9245c443d52ef8ebe226e3a4917111354bb67d892dd1f854bae76292dd1d99224e4498748a5d303e4973c05301494b9696892d4a5c7012496b52e191161f5293fd27f0f954b7e03092bca5bb143495552db8376063405e809b25b31e2c4448780a5af03cc03c52d58112012405252d38e8a1d0c3548d40962b1d1471d8d4302d62c52968c067259f01e4966c74d0092012c0da52cb8d522ffa915c4ff24554b2627b84fb1f5d4b1e3c780bca58b221440a52c380c2018c7af52c18a1217fa95fc20305714af6104824ca5773e0c95cc64b083e1162915c0890e8648aa95bc24b256b043c93ad2750f994ace14f8d42a563107c2bb8458a55f00b415c52ada4c23cca955c5890bfd4aa63a184f709f64a9e7c291cb1f05486e045921aa54b00dc06f9214a547012c8d152a1a3963ed294fc4b914994a7602f927ca5373c848e58f228ed303ec94b476380be03a413f80bd0f161e3c3b187690eee1e7494cc0730006052a18fc31f01794a5e026807a8fdf1fbc2788e9ea52b1e0c949c88b0fd14a463ce814aa51f023c946c4ff01b52e463a28743193e2e4414f8d00a5174a0405e527da4fa02f2944c8850f394a1e3a18d990d663652942c0ed081e4862941c06900f54a063ce927f910a1e3a93ec79124eb46fc0a547ef85ee49d474f80bd0da60c7e3c9831f0edf1dbc3f7527b84fe3a2293cc6791e0d49de04180851e3149d607880e91d3d49ce04481ab241d0ece02f836f0766052c3fb927191121e6a937c05f0076039c90ac073017a48543bb526d8d6e02f23d3c8730f4d49ae3a28743042e0ae2023c207010a135c2668fad1f82011c20e8014a4d3100c0f051c5a38a0c62933c32d00f5499612f825706fe052a121d21324323f149068242a4c7070c0a55261834a48ea92fc03900e54976144807aa4b7103c18c525991121f1a92bc06500ed495644587a2a4a70bb4928c2150571493e3a191cb099e13347db8fad08ce3f12926c0bd24971e8c924c88b0f19491e3dc81e2a48b0214178840f01da490e0f09241817a48fe90a87b8a47b012403d523b8e8a48e60458182a42348440c680891d9d48de08a8158a46b092c919c79f10e61f32918c14b00e648be3cd88890eed48b60248078a457133425751b3811e46ca914c05f0295489e3d08209049648963b787cea447227c433c89110cd48863e780bd0ede1e4a90dc7452435090e8c18fca847708ec00d8242a43f022c90d521d8412092a90dc11d030d486618c9217817a1f9c90ac8890f15484e3a180f106321f9c3b1878b017a13ac276920aa42306240c5818d1de63b3c907c051014948363a184f909ea482e7db91cb1f8148261098256a40f019403e52058dfe1be439e48778ac2050a3b9c77310ed480e027807aa403013c8c251ff81e601ea8fec0fb00ed47ee3a291f98116061a8fbc7070dfe117c230850d0b2547d6212874d2312117c8f9c50d0c491cfe38f85b30e7d47c638f8750a3df1c943af51eb8e4247aa3bac775111b22343a451ed911e182a8f5c35506f147a606c85fca3cf1cc48ef51e58c1a223e42887718ee2223c3a451e18e3a150c2d991e0a3c71cac3af51e18272159a8dbc60b1062224442847f18e9246dc3f851df8e3a1cfa43fc87f0de91ec63d88833910e20ca8eec84710aa20128edc82f107f227441f51d98dea210c443887e8af315e4417883b913a20ea8ebc74507ae0f641b182b2a3ab221c3f851d3882e0cf419580daa3a3178404f81f1036514e618582b28a6314c40638538a39f1c642cf853d0aa5473600c802f0891161e2c48587024d464e2169192a397023c283842d0965472639083769b87370c8e4864d0cbe37228e4cdcd0c9e371a6e1cdc51b8619546df51c7a38e40bc2389026a38f121c23a9024a38b1f1c44487e687b71d141ed51c3818e035c0fc51c180d6117a40bc817237f21cc3cf51bd86ae0dda8ddc0cd01a600ca8dcc74910b646de44388928b231644035850708bd46d6035850708b946ce28484b2a36301940818078a35f03ec0e881f6a35b1b7437283090a22036a8d5c5d909c546a62758520a34f179c30751a581f607440fc51a381f646860328078a33f045409f42018bb2139a0fdc201018607ea8cec6a10ea11d0638e8740a337140c29b519980ca03f4146807aa32f04041a1519586121b228c9c08f0a0e12aa2cbc5970e061642310c6210ea1464630a8750a31f140c29b80c30bf5463674e85c91d45462e8c48590a2f7023c213917aa31314042fcc06b084a117a2fac5f901ae17d28c3c5010a6d461603280ff00f5460e0e9861b0a0617ea8c0c0650a02117a8bfc06522fb03fc03c517b898e13fc25551798a0211728bbc5e10ea145d624b85cd22e71d2441f9171913a22328b7c30d056945b610b82b090b3224442c516b8e921f8443c88948df71c1c37d86a122d317643a85167892e174a8b2c89d11350496092818097a335a41f38bd08d5b15142a380328d571aac35680bca2c70d3c1f883dd079545068a091370c9644128b0c217061609728afc5e50a8217328aec3170599) (q (ReplayFast.packedGroup 6 0x3e4c9bc830f1eb6082415286c10faa1b3497e53799efe3dbc178808526f23e7a9bdd21b1e0206f402f87430e8a1e5c15c80a301b20bbc18684af1f3e3e4c043937989ee4a123f4c90b26e64de490d8f0100be3dfc3a18745039e061c0c19261005a00bc08b81891d823b8c04080e3007e02643c1888b0f1a1fa49bd82b901b20bbc18684b3063a3e7c7c986d309ee3e5405e918303963e729bdc6f90e121bfc3a5874305d22ed41cc8379171e0e7c5be53799efe1d0c3a28403082e073c0c3818324c200b408b81891d823b8c04080e3007e02643c1888b0fd20c6417782f126eb0ae47b75373a4364dd49b993778e121bfc1cc53758e121bfc1cc88a788061d0c3a29363114d4dce20993678e861d149b353718da6351a9b7c7430e8a2e841fa8bb4a6db1d7c78d8f1d0df21bfc3a184130e7a10246c6936d1b254d9e9b18d0e92171d2c3a1808d01120ba44854b9180c21d0c3a2921d04964afc78c475f825e1d7c5c88f1d07ea2e449b3832d06460cc43a186c326063caa9b3cb911e3a1d7c3a183f5176a0ce46018bfd0c9a2fda9b1c3fb0e860fd46584b91a4361d0c5c8832d13d52e4638486ff07321d7c3a1936306622e3c5da83f517223c029b1c6ff0df21d0c9b18d990e7a366c32f8d8ca6c71d7c1fa87090dfe0e647808b910e86286a5c8c6f90e121bfc3a18385073e0e9c7ad828706ee4d9a3afc6f90e121bfc3a1874517420cb4687875f24360e6464e83f91e020e141cf8f5b18420a1c1bb475f8ebe3c72453c3f919391d7e37c87090dfe1d0c3a283f9193a0e5c14383770e7a30841d68d48825f04bc14d4351a43a0fe419082c98d9a1b0214dc7430e8a28a20a7c7290bd21d7a097c12f05923c7490d8f0100be0aec3cb8f6f05362e447ad921d0f9e21343d087430e121bfc1ce8ce3029e47ec0dc81d71f3a17ac0a8414f859204bc78e921b1e02017c15d87971ede0a6c5c88f5b243a1f3c42687a106a2201c40888a70212052c0a781cb0e521d7a5c8c2bb0f2e3dbc90d87090dfe1d0c1cc8b911efe104c1608cb11d82103c1e78f3497231be43848743050e3d2c1bb8c11045233d2097c2c91722486c780936f26c604ba9b7d21b070a3c023cccf9309ee3e7a3cbc08b0e861d143cb412fa4363c0402f808b05761be437f87430e8a3d6c9b78f4b0512084c1438e97056e1cf47bf93591ede03a416080731d821de49ab888b1dc61e64085812f073e0e8c6cd536f81160aec37c87090e861d1410f837726de47ec06a82b51ede0b1476093571dc60dbc502536f8e121be410f83770dfe1d0c08b8ee306de30d41d393678e7a32329b1c08b05761d0c3a28385082a104c7ad81cf064e0a1c93082b51e963b041628f6e97233c74164c3fb0591207e18284128f2f0adc15a802d01aa47ea164cb910e121bfc3a182c924361e5a164c2bb0e861d1478c82c9011a0d4e10182b686a30f841a98b9107a20d441a7834b05920fd490d808b0df21c2437f87430e8a0e646588c11082a0de40e78117030d0b2615d87430e8a3c6404682b7056a006c0188215042e031406c82ef060a0c342598f131e2a3c6c7958f2305920184125808709ee3ab43e780a9109a12d43c9881f093e107478f84d71e4a03c41ff80bc97234d8c1fd83f526ce0aec37c86ff0e862e442098d8d1b261cf49b6c64f1b352e4637c87090dfe1d0c14383970e7a32c468183391722197c67a53678df21c2437f87431e260b1475683770e7a4d9c9b5cc7f26d332143278c8ca6cf0aec3a1822906de363476a87ff08294d961c08f14a6c70fec90d87090dfe1d0c3cbc39914350f3e0e7926086a70f841e683cf06a60d3c1a5829b0f2d4d6e3ff84188f2f4d6c3cb5361857a3c4a9afc04901e646823cbc2bb1e3a3a5c9ae8ec124363c0407992d5034a3cd40de93571dc6017c0a5879b0f3e222443987970f9a04bc90e80451eb60a247a5535d858a0b047a5828d1efd4d6e78e935d1e6a073c9308ec101be4d6a9aec0e726b5486e0ea921aa6b74d6402e82bb00e61ddc3bc888911161f1c3cc921d1eb604bc76082c505823d2c1438f7e825f022c3a293571dc604bc0c48183030a030c00c80a4a6af022c3a29356a6b3022c3a2803700723b047719357822e069c0c25273869e0fec1e647ff81ea49ca3bac7750ffd4d5678c86791e45481e0269206a6a709a47b0535184d23c528c6d18d1d114d3e1348f66a69b1d2c3a191830a221b94363534b809a01e29a4c7430d954d1e28280daa68b0bc41798f56a6874b0c12f8f571ee6190c127534188e63dda99fc5110bf54cf620f8014a677012c903531589f213d498a533984ee3d0a99bc0f325a9483e06180c9241d4cd699a93371d52062c7565337832e063476a53359dae3c440c88eb0a6671d0c36186cb0d9a13a418f531d817a49243ea47d391121f4a97cd31d25f23ae2998c6170b294cbe3a18f7523963dca996c743095e4c1c25a932b806e026a994c2090c960942993c061243a093c3258f72a64b22143e5532382963bf2990c0e901c63a0298fc26104d63a3298ec2c905823d1298dc8850ef5497e030826b24bd4c6633c8f60a62f1d0c27b84fb262b3d848e58f5ea627017c05e928102a54c462b685770bfe3d9a987c0f101794c363548320a5ef1d2c36f92f6a61722743ff5309870a33ea983c743011e472c2578ec5099a) (ReplayFast.packedGroup 6 0x4a629f0c2730ef60bfc05a81cf0372035402e80e701be3ac49ab93c11dae3cc4085927524392cc6139877b05fe02d40dc80d701aa01743a18b3110e61e443e6824b001602f49efc6cb27ab13f49064b3184e61dec05a8b3127ae4f5293fd27f049d4f560e780d701aa1d0c3ac8f410d8e1b642458f3c96631efc3cf82730ef602d490d87090dfe09141ce81cf01ae03543a18b3127ba1d64654824706721b1c7a0477b816a073c0eb81b9019201743a293591e6a3e7407380730eee1dec44488850f361ef40a58151021217a49ea53dd8e8a0fd464b53db9e76472c79c53d78f7e1e7c0dc80c900ba1d140a58151021217949eac1850312078a9e8c7591ef94e0e439880aa47f3cc49d78f2c848f06e4064805d0e8a052c0f0810927a902d61238273016924d605e923f03cd091e0e7921b00ba1d1477b8f0101ce0bfc123841726e609ac206926907f624d2934d21b039e3bdc780840d03ae3c349e881b901aa02f43c588890fce0c843669382892b3c249c08f0e848f486c9348eab006e075c78693d11e020bfc0e78ef701ce06e402e80d527ae02f43c6888b0eca1e2c44487b90eee1e040b1927b018603243a2807304be091c24a81850312078404c840327b30aec19f4495a436073c77b80d701921d0c0178109022e12cc00a8ed31e0e12540cb809aa4d3486c0eb8f0d27a23c0417f81cf1dee039c0dc805d01aa4f5c05e878b11121ee43bb93571da600e4039825f04ca3be493492e6a7af02140408efd27823aaa9e8c74309ea13e478391cb1e0902d60e780d5019201743a1874507164d6479a80e700e61ddc3bc888911161e2c3cd878327a202d417982f91efe3dbc3cb93c105720aec760802d01324f560c48184a7a3073c79a80e703ae3e740dc805d0e864f44771810b029a15dc7c891cb1f26021c9e9c4f501794f460e78f3501ce075c7ce81b901ae032402e874526ae045c76081850102062405e84f509de13e49968f92a6e73dfc1c58efea4d306240e7921b03723be477b926926e54f3617c8209010a1d0c3c887cd017a094435a86cb27994f3e0de923b0e8a022c0c381170e9a07740db80f70212062417c8209010a052c3cd879f111221cc3dc87910f9a078c05e82510c021d140458187004213a435a80db0bf60c249e6d20d1f954f2e08781c3010a0f1c1c5817127564a243d253c9914e343a924c015017a49243b247db8f260a8c42687daa78f1d0c3a28f491ed6023492853c3a7863caa9d7c215275d4f1603381d90b02056a9e1c3c71ef91ea60e280830f51206e407881aa78302243a1874505aa0ad23d4c40102e2203442687a8a77f4b6405e53bd91164eee3c680bca4970f1c05e924b02e14ee618486dc879f039c06f8f2f079e3ada9dbc10d02163c5490d8efaa76b3dac9d9c3c71efd4ec6046938aa75f1d0c3a2808d05a60ada9d6c3c702e14eae087814aa7530f1c15153a78a8217942e753a580d248229d1c08505454bf697e80bc8307022c3a68745060e0cfc06180f7030647ec08b81b6a7371d2c3a1874505da0bac9c7c30505714e2e3a18745271520064488800a713017407381bd03c2052c9bbd2890f7949ee3f4921b26ee34d23f4c7e9271e3c6c93d93891daa1fa412f933aa71f4e2476a87e904be4e3c032804b01fa01ea9c7ce891a6a1c2437f83991a6a1c2437f939b00ce1fa412f93a304f64e3c78953a39a6a4e86384939f8dfe0e5a9cec4731e414e6e1838396a7331f6c9cbc84d0f114e56789939381ee0b7419f52e7811203dc16e92e6a72301943a681b5259a47fa9c5c21706160ae24daca5b025a26d29c4c12927121fa437c86ff0e864e2c1d7873d15294e3e1098258a71b11b478f538b8e8628129c4c6f90e120de29c3c7db002a4e16426876ca707486c3a180d703ae1b1c786937f8eb23c3a9bec30704ad4de600c8049036e0612920d24103c94bf643987909a6b34d497e874307f6286a69ad2fd114e4d9c3a187451a5a25249bc937f1dea4df408a815903a2076479487590bce3cac69a874d0e86105c31483090a0a4e0636c86c6a6ff4de43a1874512964bf4453936724364dfc56b8183030a035406180d703ae073c00c81171e1a105c77b8ed30eb2065c7878eab0d8e0ccc052537fa4364de43a187451a5a4bf445393670e9a4df408b81a323f6105c06a80d703ae3c343ac85e71e1e34d436386d90c514df63a287430df21c249be837918414df63a18745193a0e843f453798e861d1464e838325f948261839208a6e71d3406a80c3039e4de419f52fd8e86286c97e93730e8628ea9b9c6f90e121d1478e84150116073c9b98187022e0de29bcc2dd036d4dce3f48743074228129b6c89f1083224442052fd8fd21d0c1d28a1aa4d71e4c05e490b9e3a486c7804831912220c23f4c12f0e86274a097c7430e8a04bc3af890b26da486c9b98f7f1e02017c3f48f35037a4bf406a80d703ae3e749bc8f6f057249ac0188f5b09660bcc7c9808709ea4a129bcc74326f24dee3658f9ea6f313f49be52fda4364dcc78087e91e6a06f402f8f7f12161d343a18745030e060c016802f022e06dc9bd8f6f25fa4de47cf937d09d213dc2598f92a6fb0bc40429284a6f33cd4780874d0dfe1d0c38393490a0a14442878f951f3a18a47c885990c0e15dc70752fd9efe3dbc178808501da242c3a180d90966))) (q (ReplayFast.packedGroup 6 0x35c06186010bea1eec7cc857f1f2211b42398f8f1f2a135c29947bb8c02035c06186091f2a120c29984d71f1d0f3e3d287a3110a222c3ce87bb029a0c560f1856d0c0217d214ec0b504f70e0c7ad40b58806039c00181b900ba02d414e8f1501064eac3cd879f111221cc3c087770f220f3c05e83151e8600ec13d8072862b039c06180c900ba0c540398035006e3adc97380a51eb20b649a2431580063c54041840301ce030c06a825f062a3d64973833f1d6e0aec3bdc0370ef50f3e06b80d50e864c5c9fa429d81ce000c0dc8971053a3c6c1e78f13275e3c6417c83f384e648c21e7c0e7000606e406b80d50e86099491883010d963caa14ec1b912e20a74073805d01064eac3cd879f111221cc3bb8791079e3af41f9803704ca01ca4b8c0e704d60bcc91843cf80ba06e49d5879b11121ddc07380d701aa1d0c1e78273246201cc180803b0d960fda3bdc18d01310fde7be93af1ea90f3e02e81b927561e7c43987d90f9a1e4404180e701ae030c06a874304120be405e923104a2097c19f86cb05760a9415186b5078e3e7a14ec1b900ba0a749d5879b11121ddc13983ce87e706e406b80d50e864f1c17c80bd25521b2c7c640b588060774001874d036602d414e80830e9a077400181b300ba06e414e93ab0f3622243bb83cf04ca09ac12f879d110a1e94087818901aa05c41f993b3278d0fce06a93c127263d149e58f4a879f039c0dc80d701aa01743a1923100e60bcc17c830100764f1c9e0877a853b039c00181b901aa0a7491882f305f23c6c9e08f18853b000c06a825f04d609949ca8f1a816b1d340ee8003036606240738149037201743a18f150106043c9d5879f0f3a21cc44287910f4a05c40b980b51ec2472c91592f31ebd02d604181b90e121bfc1ce8f5b114e0fcc24c80bc800706e406b80d501921c2437f87430e8a486c0eb81cf016a3c0c1fb8003073a0f3c7ad8f671e5e4fcc9f88f570f2e0ae415d802d0062061425981891ec2021c14e840d27ba3d649eb93c110e63adc3c38098853b4fcc1e781e127121efc9db88731db61e1c9ab80991d6d000e78181cf03ae486c06b80d50e864ec49ff824727be000a123c74d0dfe1d0c38380850102021c7988eb91eea4cbc8e5922b0aee16643148f770c0e25c2001d3b107ee3c0c0e781b900ba0a747b78f3101ce4a2c05e878f048e22140019290a5174ec406b80d50e860c0c3bdc6cb1ef9091e78181cf27623cc40738f6f27fe0fdc0dc80c301aa032402e87450f161e3c44488850f021ddc3dc879d00e6052c123825f0212100c20681851ed6062419f94070576026214ec77b07ee3c0c0dc805d053a000c9ac814b05f64a2a14ec77b07ee3c0c0dc80d5019e032402e8745053a0614016810902961e6c444877700e6097c12c477b839e01b4073930501be4fac799429d839e01b414e877b053a4dec0c493ff07ee3c0c0e781b900ba02f43c5878f280e222444294010f721e741608151280a3cca9bdc2fb05e23dfa14ec18927fe06e406b80d500ba1d0c14e93eb280e02f417d82fd26f5501e1fb8f03039e06e402e878b0f1e222444287b90f3a052c0a8810b280650162f481e2a8073ac49ab8ed6a7d7058c93d81cf01ae03543a180e701d63cf4758922b27d63cea14ec18902c649ec0e781b900ba037ca0082bb053a02f43c588890eee01cc12f84150305500606f93ff07ee3c0c0dc80d7019e017404c87850f062214445879d0f1a054405e856d0aee0bec2318f90a7ff4ec41fb8f03039e075c0dc805d1f3a3cfc7bd80e7010a0bec9ff80bd0f161e3c44488850f721e742058246a7ff075c06b80c90e864fe49fecfbf23964fee2598fb5084e11b47d543f79e06075c1fb83831f394fe606b80d50e8613dc9fbc6cb1f9549be33c8fbe87ef02d40e781b901ae0354064805d0e861d1493783cf1eb63cbc98a93f327e23d5c3cb82b9057600b40188215030a12cc7a181891ec2021c1fb888b0f06026475b93c11eb2103417a827724310fde3c687bb017a0fdc0f053f1816a058c93d80d701aa1d0c9f88f610cf24fd63658f68a7e700dc01c8eb726ae3b6a9f8c0b501ae03243a191cb09663d7c21393ef88da3d7298ac743262949be06b80d50e864f7c93753ed86063df29f5c67927023d029f4c40d06414f9e1c18f92a4df0dfc781926f07064f8e06b80d5019e03243a18f93096600c412e526fa7623c0c0b1927b24de19e49e6c3831edd49be1bf93cd24de4f8a9f2c3831f3d4f8e06b80d5019e1d0c12e86cb04263d52937c08727623c0c0e781b901ae03543a186cb1f3e3d047be82fb24dd4f3606a80cf04be096a781c0b502c649ec90d8efb27623bf47818f070cf24dfc7874f0381ae03243a191cb09663c14213846d1e054dfe06b80d5269102d60eb921b01ae03543a180b51e023c34365937e9663035406487430e8a487412592bf1df902d60e7806d166202d43bdc0e7260a3cca05acb31016a486c38486ff048a0e740b1927b039e075c0dc80d701aa01743bd826b04ca3dfc7c58f33278e4f34439879f0f7e4f5c9ee82468ef702d40dc877b05fe48c29f0c0d501921d0c3a2921d04964afc798523180ba4a6442687cf0496003c0029230966302d40eb81b901aa032402e87430e8a09cc3bd82ff27c22cc494c884d0f9e487412592bf1ef54a6602e877f0f42) (q (ReplayFast.packedGroup 6 0x3243a192b5239612bc25984b5262a109c28a922b27e23b0c0378ec5031a4cb2761c0831eba3adc01e818d013501be041805d0c964af4037846d25b63b0a9f8cf3927b711b479b53158e8613f40dc805d010602f43c6888b103a4ad48e587591f2a4ade2398f90a56b020c27e87430e8a1d6473b8f930b9248fe33c8d2d244f128c910c3c1079212563a9849496630e341c3c38722e11eee3a187450f763cd2597c6791a591f1e05a81d104e6000c06a87430e8a039c07480df01d63c4479a8f3f1e823ccc7588f3d278248ac79887bb9e760f1c33c85c91a591e26910824c816b02d406b80d50e862cbc05a82731e1a1d6478044958842108c8b84273816a076477d8273016a076478081d31dee102c24a46ab89d602f224ac0b503b23bec35580031dea020c78082ff03a63bdc07387090dfe0e740dc80d701aa01743a18495049a1e243658eff1e1e192c78291cb1e0e13dc05e878b0f1a222444587810faa1eec77e83c70cf20aa23c4c6ab00063bd40418f0103720c4c20b936726fe3c3c35a93de8d57035406487430e8a080c10482b91df9125602e80b503b23c040018ef51df6074c77b80e7092a020c17f87090dfe0e740dc80d701aa1d0c3e787c7109a22243c987e70f124dcc20b832126ce1b3435586c71e1d1e260ec80b503a63bdc07380031dea020c77d8f0105fe06e402e87cf109a1e4c05e87cb110a1f5c3c480d701aa1d0c3dd8efd04120f1c15486b7165f1b2c78747bb8006076477a808303a63bdc07380d501921d0c3a282b527820aec3bd8eaa892b020c17f81b901ae035406487430e8a2cc43e787c70f96213444488850f261f9c40480bd08020f1c77e82b9056a00c415d84b306323c1c77f84f709d6125205ac1b901aa017438486ff029202d43dd92b7165e0bfc1c5839d04de4fc495a93db01be489c0e9923f27c23ac43e593c1110a3cc440492f2a44f0e2c17f8149000606e406a805d03b64c547c58ecd27824eac9138f7aa62b043c1c582ff01ae0354064805d0e861d1498a83c727ee092c10186cb05724f429fbc1b90f9e21343d081530bd217ac99581ed19bd4f6e1c5826f05fe06e491853cb8e8613dc27d93daa56b02d43dd92b7165e0e2c0a487090dfe0e7413793f100ba0c4c074937f256a48fc9e58fcaa47f0e2c13793f103a6105c91f53cb81060bfc3a1874527ee3dec1e393cb19394fde0dc80d701aa03243a1874505720ad401882bb0966486427b8fbea56b017417f838b04de03a49bf93f10106000c0dc80d501924ad498a87590e861d1412193c327eb0aec15a53f185fe000c06b80d501921d0c9ca8b910f8e22243f387591e561b1c36693f11e3603a419053f181ae1d0c06a86c700061b642458f24965f1eec13780031e3a1eec0a48b2ea7d719e47b753df8602017407480bd0f161e3c44488850fce1f2c190824d0d9a1a9c981537585723cc295bc00326ea4adc78e53dd83a63cd295bc7bb04de05249ba87bb165f1c2437f839d070a2cba43ec89110fa1bd2597d28b0372017495b80d701aa03243a6874b0e861d1417982f906023dfc7b78f9f05720ad49e086c700623b0436c833109663e542718f9309722cba95ac05d03724ad49f053758f76052438486ff073a4dd29ebc0e924614f2e0dc80d701aa4f2c12787cf109a1e4c05e86b726923f2a9e5c0d701aa1d0c35993f6a72f02649cb87cea76f1d14595c3f5165548fe041838b05fe06e406180d500ba074c9d5879f10e61f343ec93e104be09ac1328f33247e0cfc10483c727670aec15153959e52074c788537587160fd498ac74514151eee05a81490006035c06a80c90e121bfc3a187450e0e3c5479781d3073a3d6c7b387bb252217247b091cb09663d7c2cc80310aee0ae47ab83c707f23252948c3f927b91eee05a8f2f03a63d9c98a80d502923d6c38486ff073a000c78a80830372035c064805d0e861d143dd8f690d8e1b349488f5705720ad401882bb09663d842e4932b06663d6407482f5063d4cae3a28ca907f63422948c0031e2a05247ad83c70e121bfc1ce87450706282a3ddc0b51e5e074c7b383f38eb23d6a13dc05d04ca00ec03940b5816a000c13d83f31e3a043c9c481891e050fce0dc827b0f76039c17f83f28f7709ec0ee81490006076c05a80e70372035402e8f151eb6043c9d587bb27121e7475b81890316221476d8809241e4a447ab82fb25e70f1c200427b870a09ea948c2bb00ba4f0416c8f591e860bd413b803b063201cc98d87ea8f77000c78a8083016a039c0dc80d5019201743a18745031a078414e87bf078e21cc7ab8787056a0aec01b8098853b043c04183cf02e102d605a829d07161eec781528b81aa03243a18745040608249ba4f0383ba052400181db25163e547818f8f08da120c7c88f990afe185c2fa528b88e612249488f910afe3e62781c0031e3a043c04181dd0292076c07381b901ae030c02e8f03029a1e6c44487810f724a2c0f186010a6612d426b932b1d814a2e06180c9031606347718ec100a2135c0534f0381ae033c2b685f50c2e3e642b88f031f211eee001838b1e3a043c0ee814903b6039c0dc80d7019e01740c487bb03c61ef4442879d029a15b42fa92911f2a185c7cc857109064a2a948c0d7019e11cc23f928b9f223e3c781c42508b91eee3a681dd000606cc1c5814903b6) (ReplayFast.packedGroup 6 0x510e4538f02a8830dfc73f8f9f2416229c33d838ea8473b4c75592e728454ece0c48f39031606347748ec525ce483c9d98f4ca79b000c03793b124ee06e402e80bd0f1e22143ce8efd279a4eaaa1fc06f08f24fe49d89439000649dc0dc805d0e8650f41e382fb017a51043c6888b0f461f549bf8171001e0aa4a1f8fb51f96472c937543f88f250fa9fcc0d701aa1d0c9a493d51f6a4fe42115441831201bc9d88479287250f417d83c7000649dc0dc805d0e8602f43c6888b0faa4dfca208fb51f963cfc8e5818b031a3efc7788ecd0cf2483c15d82a6a88350f4a1fc5c90eb2482e3a1920aa87b1d0c7c88f9d239650ee2e48f92a8734cbc2e48f7aa86f19e47c95435821e3bf2a19cf6f05fa3e7a18ad407062a5082a18c46d084e3e3aa17c577029950b6a068f7ca8570a1c1cc9208a85312d425754279e62062c76e5425a7624d02a11cefd1d563be490793b3840e4ecaa10c05d0299507e12d833f06fe100c200541d8422083c8b8541b80de4ec40019419a4f64d5479554179d8e3b3c2e494158cf2128aa09c3c5077a45c2a08c00300de4ec478c81b900ba076477e93ab053a0fc40f0540f83a650363ac8f7aa7db0bec9f6540b88da3dc2a04c56d27b7043c0a6539589663dd2909d3dd1f3910862108f7f0842035c06a921325524d247c6530387de45c2913c2fb078e0044009817709360aa2909c00300de4ec493b84211ed60bec0dc805d017a1e3c442879d0006108478d81b900ba4dfc7c687591f16076477f810f0706052a906c7591f15108606b80d50e861b2c909800300de4ec493b81b900ba4fdc21093dd1e6a3c7473b8f9f1ede3e740e893e31e0202f4087878d2606222c33c85c90f46207491381768843108403793b127ee484c00187430e8a48349f193951e223cc420b83c71a1e19e49ed53e389ee4f8a9cac1d303a2484c03793b127ee1084906800324ee06e402e80bd0f2221cc4058759272a3dec78683c707061002906c00300de4ec493b81b900ba3d049e181d103a63c3c7e5920d017a1e44439880b27ca10029fec2bd0631108602e800300de484c9d893f7081210829edc0d701921d0c3ac93fd03a63cec8e584b31e72109c9ed53fd81ae03243a193fca7c71d0c9e584fd27c50e3e1c7838922e14f8e27d81d30ef5108e8e58fbe88434ec493b81b927ba3cd478e8e771f3e3dbc7ce81d10aea3c0405e810f0f1a222c3d1881d260619e42e484a3084205cc0bb842307d21d4c1e49170a60706e42ba87431f264f8c8e5837f1f2249162bb9312a427103ca04806f01ae1d0c06a86c703ba105ca05924527624fdc0019277037201743a58745281a4c0c7958f7d27864ffc6848d0f05d209fc90c921309323f149158fc0a607000c03793b124ee06e402e9302a81b000c03793b124ee06e402e8f9f26071ac413f9218a48b035c3a180d50d8e49143688f9ea48b0c5c06b874301aa1b1c03793b100061d149228d0f26064f0a922c3170576035c3a180d50d8e01bc9d880030372030c02e8745281a34243548f2b1efa48441608ecf0daa3f14922922b09323f02a06c0d70e860354363800300de4ec436893c2a817077403780d70e860354a0486c7082e4ec400187452816103c6bf8d111b320a7c7be8f191ede1d640b7816b07f63dec0ec93891df9502e03793b101ae1d0c06a94090d8e4fdc0ee8417000606e402e840f24ee1d0c3a2831f1a22366435b93c31f3d50263a5937f0dbd4b269648fb709e63f02a03cf9d03b23c02a02c78b017950069158f92a7ff10341e38b94a7ef4dec17a8f6ea7e302f490b878b11121f9c9f48f6f057a3d2a037c0d701aa1d0c365806ea5371d0c27a84f925354f7e07480eb1e661b6479e537581aa03243a18745040608249ba47c7878e349a2bac74309ea13e47c98273a3963e42037c06f016b02d418083031eb502d67b482ff1f3d01be3e380b503a209cc00181b901aa032402e87430e8a01bc7b48f2b1e823e7c7e5920d010602f43c588890eee15d47be82b9042a09ec7aa52a18672105a2bac0031e56020c0dc805d241a02f43c6888b0faa1e8c06b80c301921d0c1e3820905460aec90881750b923f048e584b31f6e109c1f9c46d1f5901be3e3827300061d0c0378f671f3a3ca41f98f7b078e15d427b84fb0ef74a847df457587e63dec10480031e52020c0dc80d7019201743a180bd0f1a222c3ea82a90cf24ff21f9c0031e52020c0dc80d701aa033c064805d0e861d1415c8031040608542598f531f7e099427b87890c96117c7da406f8f8e15d4037877b07e603549f893df04d609949e353f18eb24a2a9efc4fd0372017404180bd0f1622243f387890eb2035406487430e8a3dbc7bf82b505761abc18e477b80061d6478e406f816a07442ba841709fa000c0dc808500de3c5478e8f111e360824135840d27bd15d627e87c70006035c06487430aea49ec78a877b26aa472c2598f21262b109c9c6477b800606e406b80d5019e032402e87430e8a0ae49e093af0062080c7568f13010209943c4864b08be3c822bac0b503a215d43ac8f348aeb13f43e381b900ba020c05e806f0f1622243c087590106035406487430e8a3dbc15a93c105761dec76045738aea15cc8b852b58eb23dba037c4fd0f8e06e402e8083017a1e3c44287cb0f1a222c40e878b11121e0405a81d101ae)))) (q (q (ReplayFast.packedGroup 6 0xae2023c4731f71000e3a180d501ae000c02380e901be03ac0378f1b1d5a3c949159381283501be02380eb01be035c06a87430e8a063c0e981e9260e28a49a4938700de3e747df8fcb078e2cba037d3871452011c06f80eb01ae07a498387430e8a4bec696806f0eb250da037ca290e8a4bec06a80d7008e03ac9a4818f03a23c3c7e2806f1a4615bc2f48fc70c46349a037c1b9000601bc9d892771452063c0e8938701aa035c9a4829d0f4a22143ce8f0f021e01749d9c56d02994bee9c380d501ae011c07581e9269228a406f9307031e074c0e886ff0e861c1c1e38f011f3e3e4c33c93b30b264bec7cc53b3831e035c02380eb270e0f1c06f8ec11f2a030c311853309ae4e4e2428f8ea70f035406b806f26924ec47be818f281e3dba514c04701be03ac06b81e9260e063c0e980d5287a4d243b3941d03d2063c0e980d501ae01bc9a48767276250e4a1e83c70e861d1433c8a2883d3063c0e981d1008e03ac06f806f27621bfc3a187450e0e11442cc937f03d2508c9c983c71a5a348c9d58679270e10829d5cfcb0aee3c3a9c9c7070dfe11442cc87431f3a3c047cf8f951d8215dc91594371c0907a69bf818f03a6011c07580df01d2483c9c384210b9207a47c553879e6e1d64766922b1f853cde767922b1f891086a0e8fc083d301bc9d8804701be03ac0c781d30f76483c1e381d11e6e043c9bf80b1000649dc06a841f0b923f2c766867908423d4c14392e703d24e4a907cf9d1f2a3b042e494009e6f4f8c755922b1e111eee7bd8eb91eee17249158f74892b3dac36c8f76831f011c07380df1d6203ac79e922b1e7601bc9d88f31031e3d0433c87430e8a3cd424a83c7083a34b479b849309ae346224ac04701ce037c75880eb1e7a48ac79d806f27623cc40c78f410cf203a479980b1000649dc06787090dfe3cd43dd83c71e7e076477b810f084250ac796442180ba00ec10393870551063e02380e701ae03543a193df0d8d011e00180d701aa1d0c23c80471e42472c9a4941a808f11e4001806f276249dc0dc80d701aa0174023818f03a2074c93c93f9017a1e3444587a30faa20749a4842102e64eaca1a44218e8610848e59423053a510c087817707c60f1c1e48e771f3a3e4c24a9414853b3c3c14e8f9e88433c147b98f91053b043c1e38176831f011c001806f276249dc0dc80d701aa01743a18745287e076493c937f0842063c8e5920f27561e8c445878d017a0f3c3cc83c71a5a0a7435b8f40a75705cc0ba810f078e3c02907c0d501ae01bc23c927900064ec493b81b900ba19dc90780bc88434dfca1f81d9008e11e4001806f276249dc0dc80d700ba1d0c3a293cd08423c0c8e583cf0f32043c1e38d2d02ee1adc3d288850f3a4f949d54f039f6e3ce496484f1031a4c1a210c189279a4dfc06a80d700de11e4a1f927903b2011c2108003276249dc0dc80c300ba1d0c05e878d11161e8c3ea881d28664ecc8e59443021e05dc1e38f031e69510e7808f072883489ca0a53b39f220f1c9d953cda6fe035406b806f08f250fc93c81d9276219dc9e6543f80de035c06a927926fe01bc210847927f2011c00193b124ee06e402e80bd0f1a222c40e87d50f4649dc0dc8743287e05d40b9801128460f1c7c88f9f239650547c9543f8372030c06487430312508ca19943f1f223cd48e5818b031a3e4c7718ec10cf2014425084b5014d50fe3a18745078e4ecc69691cb24df1d6493754339e823e7c90883c7057605dc00782a2a84750b47b747958f2a02f2023c479000601bc9d892770372035c06a805d0e86011c0e881d3287a49e4a1c93f9078e02f43c6888b0f461f549bf831523961d9c9f19423021e05c2a11d411283b1d647df5411878e19e42e485cb054e0aa473e875507de50729f1cf0d0b923c1a3b3cfcb0b92482a18acfb70eb23ed2023c47900de06e406b80d50e8650fc0ec804724f20c549d6818f23964d243cc83c7079e0a743b343cf9e1e13dc783429d80ba0a720c7c1d908f2000c03793b124ee06e402e8f391e0a063c08783cea75b4ec49a48676a4f349e417d82fd26923e7a93cd3b11ede4d249f64315808e50fc0ec8479000601bc9d892770372035c06a805d0e8602f43c6888b0f461f540c791cb2692483c18a8171001e043c15492791e1d0c56a1f8047241e1e3c442879d0f1622243dc85e3037205bc1e383151e69483e3c788850f3a1e2c44487b900de4ec47b794111e61063e7828f731f22043c9d64047a87e07640c7937f008e1d9e9f18f40808f01bc9d884790cee02ec0b4816b0312108400192770372035c06180cf00ba062c0c6804709e213dc9838f071dd63b1c7d792e7241e3d3c15d803b040e0a8c3eb88850ece1e7400a9421083612462b6845c808f063405d816902d61d0c3a2920b24223b3c275849909220aec16e8fc51a320a9c7aa80470fae4f7644287668cef4cbc27b8f7c831f01bc9d8937f031e0e3e9f69432831f50fc0ec937f02d6062423c8421000601bc9d892770372030c064805d0e8602f43c5878d0f1e222444588850f721e8c3ea881d0f3a4f349d991cb031e3d049ee8f3b244e19e424f82a7096a025c15d80ab1d61063e0b4816b0312076423c8421000601bc9d89277037201740c7818b031a508ca1093ab0ada15041bf85f50c02079ca2094430cee19e47c98e7b071d) (q (ReplayFast.packedGroup 6 0x222c3d187d5070e4ec47bd8679078e5044154800f02e10e1e023838d1f9613dc04181c500ba0c0c05e878d11161f547b383871ef619e41e3820905510e1e1c68f67008e3f2c27b8083038a017418180bd0b962c547c5826b070e1b343698fc30c8a031406c8535096a2cc2761c67522e12cc627b80bd0f1a222c40e86a90d5e127c00987888c930c0c1fd86af049d19167c5826b011a000c02e87430e8a0ae499e82030a021e243258fb4870f023418180bd0f1e22143e5878b11121f9c73e87430e8a0c8490b840705760adc1018789049619243228386962b02343c6888b0eca1e2c4448781071a020c02e87430e8a0c149e082b505723b3415d8203006e124e92780990926133e0b48014871b011c598838d099e2c54a00838d008e2cc42678b151f3e0bf404793d5038e020c02e8743017a1e2c44487811d863dfca1e84731f2a502c9074f3785823e8a761c047071a2cc42678b1500060c1c9fd4b15838e020c58a8307286a2c541838f36962b3b0c58a8f378eb24f5417d805d017a1e2c44487810e86472c7db8f8d08e6023c3a18f371f8a502e16084ff1f4750a49274b158eb23e8a267c0471662133ca05808f0e862c529f7c64b27dd502e047874301b212cc21391cb28153b0e06f80eb0eb23cda267c4cf1d86500606f80eb241d3b0e1c68047099e3e7c17e87431662472c04793d5038e020c001805d017a1e2c3c78889110a1e04a128f9108e63e54915917b09fe12bc25984b5004a036ca0081030c963b0c7975425899e2cc400193fb8a423e543a191cb256d148604787430a41133e0238b31071a071c04183c70eb2133a9fcc42701ee139a267c4cf01be03ac79b44cf9ed2082417d87432396023c9ea805d017a1e3444587d505463e8c7c683f30582109c76784cf09613e8e3a191cb1f6e023c00184731f8a148627f810527f212ca1c6c38d0a424ec47b74521871a2cc404787430a422c5606c84b3286250f2290d425008e0e347cf8b3127f602d43a1808f0e8a0ae401884b1096a12cc27f82b50576472c9ea81c7010601743a580bd0f1622243c0882d249e3e8c9e080a30dc2179ca1b8b150a423d8c3258fb0a86f1d0c35486af25a605ac58954259ede0e361c680d9284950d607480eb281e48ac7c35425808e1d0c59891cb011e12cc213940b8eb20fce1f98fb6871b2cc49fd838d276250e4a12917b28154fee04780030e861d1406e80e901be03ac3dd82b90046036c27f8f8727823b221c6c047016a2cc49ea81c70106017405e878b11121e043ac838ca49f00dc04e4fa39d9211cc762438d811e020c3a187451efa0ad415c82bb006208542588f55096a493c01d809d1d9d083605e878f110a1f2c3c4824f041a0e348b84b31808e17247e087591f250afe324864522e105be3ac8fc080df0e047b040478e86011c037808f2396142c9fd406f808e020c02e8fbf00de05bc1778309061e0c347c58f671f3a3dec074820904d6071415f8fb5231212147d542bf89e6190c3c4416fa7ca01be0238fbf0b9639f40b7808300ba1d0c7e180eb09d601bc06c82ef06120c3c1868f8b1ece3e747bd826b0412071405e878d0f1e1b0444588850d9a1f543e592170552487415f867b166101be9a480471f86143c2398fb4808f011c03780d9019617243a18fa3239612bc2638479090a3e82a07c0e901be3af2a00c05d0f9611b47ae8f81041209ac1264fa388f23ebc8c484851f454f7e15f91708b8f1d0c3604047a7be01bc187830905de036406585c70b92071c0b780830e86011ca0791cb0966109ca008473285711fc7d05401a8023ec2a0dc26b0f11503e02e87431cf63ee47c28f6101d613bc104826b017a1e243c5878d0f1e222444588850d821f9c3ea87cb0d9a0c74154824b057e18cc598404780de0c3406885c9008d50062368fa480df01bc9f2c50526914cf63a18745011a0ae4011933ca79b3b1c174938785824ffa99ec74b0e861d1404682b50572036c10a938680df1d0c03784958a161b2a037c7430d9617247dc850f08e63eba023d32f008e01ba0b7c16d02de125499e80d127994cf699e8f9ca72b1b34190533d8e861d141e3933d1ef6008c00f82b8892b05ac0b6808300ba12549f28515272a0bbc184830d241e3dbc2ba8f7f01be00dc16093bf01314e569f2850500061d0c3639395011e12bc259852d27f3009406d53e5892a4f7e96d943ca72b50ec24ac5c90e861d141e384950046007c01280d101a60ae49ca53cd9f3a4cf604180030e961d0c3a283c71ef602349c5830d056a4bec15c8f671f7e080c10a82ff1ea600ec99e8fc30a0a4f3299ec05d0e8603ac27580bd0f1a1b2c445850f0eca4cf47da52db88e63e5224ac5c9078e1254a1c830d25f64b6a9e6c6c701b61b649c3c0f905d94bee3a2808d0e860c3415c80310a1612ca96dc7431f5e28a628786ca892b0f1c2e4816b02da020c001805d0e8613e403780470a2a040c282856f1eea1eec04784af01be00dc06d84b501360bbc9df40478b92000c3a6874b0e86011c047850b095e12cc21384e701ea11cc06d830d1eed01be27c85c9010601743a1806f0a2a14142b78f751e621eec04784af01ce00dc25a92db05de0bd424a86c68adf14140f4c743031f0c34365406f8b921d343a587430e8a011c047850b095e12cc018842709ce024423987bb061a) (ReplayFast.packedGroup 6 0x82c1e381c5008e020c001805d041a13a42ff85fb0ada180439d829b1f5e01ac96e8f07021e05343cd879f0f3a222443988850f721f643d281711f4639c47e084f11f72460c79d81e7031a10347638f8501120c1c75a4fa39e0e13a417d8f6104120e2c15492310d6e09ac7e0838d1f090a6e105820d078e126414d4f65881a343a39dc00309d217ec2798210841b082c17d81c5008e020c001805d017a1e343c7888b110a1e8c3ea881d0f3a11e439d820f1f5e4b74286820d1e0d1cee23c820b05f6020c0e2805d017a1e3c442879d008e000c24f85ff0ada1f0c738822d0e760e1c7d792dd1e0d39c63a194108f87000c24f85ff0ada01749ed87c29a370c1c9a4473b808e000c24f85fb0c0217fc2b6820b05f6020c0e2805d017a1e3c442879d0f1a222c3ea878b111220b41e385e30df21bfc3a18745045a08241548497070e1f0c36086cd235239ac30b85290e76345c32c8d1a9cd74bb478447c39f6e4b747874387838a020c1c3449f8a1a14447db421188ee11cc7dd86171f71083e1e382fb038a020c3a187450b96489c33c849f0552252c15384b5001e081c108820f05761d540b8818907de025c8b88e691ce2014c05644938c2e11dc7e342bf8a0614447e2420b838a011c04187430e8a082c247808f2396142425784b3096a00c42138493080e4e2c97d82b9056e0c1415d87c324163d7c7c18fa109e209ac01e9307252a0afa3e1c743239613ec1f94493800614242ff856d011e1d0c25984270836009401891cb00ba1d14203938b25f60ae405a8305017a1e3c442881507e6124c3e18f5e892701749f78458880f14242478493265d082e0e2804700063eaca18820b09f64b2427884f70cee01ac96e8fb9011a4e2c1e79183262e0e2c79d89711f0a0c1475a420ba8620c0c0e280470106000c02e80bd0f1e22143ce820b2762101c7b992dd0a1a083477e4407a762101c249c0030bf611dc2398fa2880f140c9a0420ba8620c0c04181c500ba02f43c788850f3a011c001943909263d94116820b1f5e4b7428694351e0d082e02381c50606020c02e80bd0f1e22143ce822d0b96082a116c00300ba3d7c96e850d1df60836a0485fe84170234181805d017a1e3c44287cb0f3a1e2c44487e700061c2437f87430e8a08b406880d90bfe15b43e192dd0afe0e74a1f826b23ee0adc15d8319063a101c45386a70f12093c105838b1cd608328fbc03123ed50fe02e937302a23bfa3e1c08d0f1e22143e5878b11121f9c181800300ba1d0c3a28f8304d60afc15d82b7005a080c125837f0716056478242bf86060c6418e840d0da63ce48c18fb0845b0234001874d0e961d0c3a282b505720aec0118203042a0bb4116850d0bfe17ec06d933d0afe03d4316422d8f1e22143e5878b11121f9c3e1830300ba39e47c18f4d04d600ec116824d0632092c1a483e5057d3d9604683030106071402e80bd0f1e22143e5881500061d0c3a284511eca3d8497a8f8504d60934127820300260dfc1c582b908b23c1c068856d02bd3d96041805d017a000c20f84cf1eb221dc06c85fb08ee11cc7aecf650c2e3d8a43bc08d0f1a222c3b2878b11121f0c041805d0e861d1415a82b90576006c0168203042a3d0c01d8277002a08b4086836508ee11b476d8f6510ee3d72267c41f011a017405e878f110a205400187430e8a192c23984590ada17fc06c850305723e1c101941a89270234041805d017a011c00187430e8a0c149d78645056a0ae415d80230406133c75a84931f5d3ad63a6850d0bfe17ec06d857f020a040431644938f1a222c3b2878b11121e04041805d1e9a3b1401d8492899f020c02e80bd0f1a222c3b2878b11121e0475a803b28763d8475b841f099d50ee02e864b04ca1e2275ac78d11161d943c588890f02020c02e8f4f1d6a107c01b84cf899e0262a1cc3030106071402e80bd0f1e221440a80031eea3d5ca1c8f7325ba1434a1a8efca873000c02e841f0c961164239856d1eee140c2ff5431808e3eac00187090dfe1d0c3a28f7d1f8202349c58f6928624b24275849925ba3f141ce8f0f2306229c087838b1e8232740b59388a8633df4046938b1ed202d40e28083000650c47db92dd0a1a3c3ca1ac5ff021e0e2c2b69312a863000c23b84731f8e3f14a14c5030c2e17eaa12c78f110a1f2c7be808d27163da405a800300ba1d0c3a283f7060a099410282b90496008c016837f071605647874fab8e8614447d59411861e1b2a7d5c0030a2207144a4924f1f564fec96e81e91eae3dac77e940b84d650061c59230a7f74f047d78f7309d615bc7d853c189e613b47ba856f1f71493e17a82ff1eb13eae00185110e863eac907818f1ee5483e28885ff0ada071404192dd03d23d5c1c38efc9f57000c28885fb0e8611dc23986cb061a3e8e7bb86171ef12526288838d8e860c243654387821e0e2c9894047871a011c058c74323963ed423684731f5645ec7e14047808e0e347e5808300061d0c3a28fbf070e037407480df01d63e2c7668fc301123e743228f7b0cf20f1c4a480b1060e036c2808fb50faf18fc6a040b181d23e2c06f8ecd0c8a3dec0588fcb1ece082415487d7110a1f2c32080b100ba01c495e4b319ece3f2c3a187451f6a2c563258d408c8b0c149e04387871a3efc7ce8047071a3f2c27b808300ba071418180bd0f1a))) (q (ReplayFast.packedGroup 6 0x2f43c6888b103a0c947c8806b23963e4c4bc80db060a48fc7b749798e8602349f58980864b3e7c7ad87430e8a192c4bb89791c7234ac06d86a9060a38ec7b78325053e2f8a249c74306124e02211c48b079e3e5428084791f210f3e245804700061c2437f8743038a124c27484230bf60e343008f4d1f42472c96e839d079e4a447d4931707161adc6714fa99f8a1f0c8c1879b1e822224a284fa189d2000c2fd92c91f6245ec30b8fa109063eca7a6c4e9000617ec22884fb25923f14323d17b1f51108e3a1864727aa3f2c27d84f708460c52323c4e90719124e0e2848b0106017432392bf071a02d405e878f110a20543ce8493083608b4323848b257e0714041805d0006011c1c680b5017a1e3c44288150f3a124c20d878b11121ee43bb85fb0c0217fc2b685e30e121bfc1c38e6b23063d3496e839d1dee4a440f34f4d9e72078c13d8189031a3d349738ec48927000c2fd8fc509261f0a95fc0470e861d1406680d90a06142415f932d1ec63ee43258e391a5619e41fa86a9287235ec71d8e7f86660ad2323d2bf071a51340e2808300ba122c95f838d016a02f402387430e8a191c22891cb1cfe519c1e3926f1a59519e035800328b71d647e18f7b284b0414a314e7f838a020c02e80bd0f1a222c40e87d50f46011c3a28fc5284a482c08283c70412489c24e893f02ea0a8c25a809703120aec0558ece8c8f02d402380030e861d1418a86470c9625dc71c8d2b078e1d643548f7b28b638ea323c78d11161f543d181c5008e020c3a28fcb1cfe50941e3820902ea05dc1518d2b0eae044c08883ef0c8e45c295fc48b28ce02d495f83150a0251b67e187591f894afea2681c50106017405e878f110a1f2c06c80cd008e1d0c3a2946d0c9634ac1e383fb0eb23dec95f8250a8db0714041805d017a1e3444587d50f46011c3a187451f9639fc7e2942509fe05bc1e3946b841234b40ba8177054651a633d875702260444981546781a6071424580830006017438486ff0a1614142878fb91f863d8c7d8841f05fe02f43c78885102a190c95884591e124d062b69340a8cb222c40e5463811a0c1406d5461811e12baa2fc74309de13ac3bd545d87020942a2dc30528b31d0c3a2808d056a0cd406d5457820207e2a2ad415093a3dbc25c86451d81514e2b68460a8931e3444587d50f460714041920b284a489ca24544d9ece1d647b454498f1a222c40e87a3038a13a406380cd008e020c9059425093a0f1c25a84b7097205d47d68ecf0312015405354479eae191475b47c78a2a1d3431480470e8a3f2c7a094250c0e1f1aa13cec10c8a3dba9a2c7090dfe4d061cb815e82d3034c38486ff02d20e5c0b04169838a036406680830e861d140168109022a0ae40bb8173078e509a023c04702d24d0407380eb286d4d06a2493452762511c9a081690e863e447bf91cb1ce24fdc3cc944ca8934d14a249447008e000c9a085fb0bfe05a40b1874d0e8a3d74a29810525f6022445981b302d622b2a29c74d1f6215fc31654518f72079aa27c10f28414d169a286a5288e05a43a18f91289e472c3cc534582d23e7c02381692682000c2ff85fb28920e34a2386010ada020c3a18f5b1f223dfca1b91cb25ba07a49a281bb1f263c047b7944d0932043c10494210f361e7c44488730f721f640f1816b0551513e05a944da88e011c00193410bfe15b40b4808300ba3e4496e8f01021e070ca25c0bd25020532a24d447008e000c9a085ff02d23e442bf84891f31511e239804700064d042fd816908ee3e5430b8f98a88b06ec79a54379e6a3d768c18f948837000c2fd8f5d0836107c10894358e8650c604784b29ebb13ec00185ff0ada17ec02e845908ee192c7ae54118d9a1abc68c534182d2011c2868f9102d2011c28192daa52b34643578d469a331d149698d429a2f1d343a580910972138c3a187451a321acc68b4169808e000c38486ff0e861d140b480dd01ce03a406f80eb23ee3eec1e39295011211e499692fb260e4d048c18f3b1e723cbc96e838d073a3bdc7a0940987164fbe33c8c9ca6834cb42f187090dfe1d0c3a28fb925da39ac7b1839d07160e3464e86791f894cb6281850d1f614bee034830701b54a5676491831d61082e7dc8fc50cf2082a8fbcf3323063e1a7ddcad923063cc43228eb095b33b243228f76841f3df43228ece841b1e8c3ea881d041d082e3a18745162a3d8a0b4c20b078e08340b48fbb15b13c0e3a184f12822482a56cc08f0e86011c28484b3084e472c7d080030bf60a640b1874d0e961d1456c838d1f0611fc9838fb101220b048c182e91e7206cc0c68a9a95b31d0c0478509095e472c24781630e9a1d1490584f1260e3ec404891830a523c0c0d9943715b13eee0b48047041a13b414dc08f0e861424259842700060a6c2fd4fa98c2e3e8e23b846d1f5105a60238003041a14242fd808f0e8612cc21384af096a472c10582fb038a020c02e80bd0f161e3c44488850f021e747d18fa1007a05a41168fa51f0611fc98382c101393e9604787430966109c01284af0e960c1c29080db01ee08020b4c20d011e1d0c02385090966109c8e580030bf6106c2ff856d04160bec04181c500ba02f43c588891f463e8401e878d11161d943c08209070e005478281690b024cb42448fb29f4711cc14dc47708da3ea430b8fa4841b) (q (ReplayFast.packedGroup 6 0x39c468d82731f0e14147bf81c51cea011c041805d0e861d149278f59017a1e343c7888b110a1e8c3ea879d1e063e0c69781e9287e3dac9da946b1f153c0e1398f7f038a346c7c38047010615bc9da817702ea11dc2368109021a06247c48f811dbe01642b0813e9a37011c00187090dfe1d0c3a28d1b09d213b427884eb28be482c78192ab23964b747c98f61254e3eaa955c4ed09d613a43a18faf011e12cc213942aa54f0e747838e79878e0e2c64b4d2f8e864a9a68dc51504e61d2c73c86e108e6011c041800300ba1d149bb944d25564ec41c793ad038a02f43c788850f3a4f7c36987591a5e2cbc1e38d1b0bfd4f7e73c92ab27620e3c041805d008e11cc28a82730e961b849bb93ad038a02f43c6888b103a1f543d181630e8a519a955d44d26ee1454139874b1cf21b84239804700064f7ca2881c503864aac7d454519cf24ddc28a82730e961b84023947128a23e7a1a9c2bb06a551c673c80b50106017405e878f110a1e743c588890fce4ddc28a82730e961b8423980470e8a51c436987591a5e0fd4190826b045a3d9aa38ce79016a011c239851504e61d2c370937727be01aca268f69091211fc7e38fad084a1174a37c56d0b0a0e1c787544da6ee1454139874b1cf21b842398047289a4ec41c793ad038a51ba9d6c7431f3e3e447b786d323964eb2a37c08300ba02f43c6888b103a1f543d193b10a2a09cc3a58e790dc211cc02381630e8a51c4286946ea8e31d147db8f730da60f1c697544da6ee1454139874b1cf21b84239804727be14347d48743008e11cc73c851504e61d2c370937727be472c05a80d9019a020c02e8745289a3e7c7ad8f930da609ac71f92170cf20aec15a8f6ea89b011c2398e790a2a09cc3a586e127be143406c80cd0e861d14a3882b9056a080c15d9473289951d63ac8f66a8e7020c02e80bd0f1e22143e5804704d64864125837f252151c6041805d017a1e34445881d0faa1e8c28a82730e9639e43708473008e058c3a2946f965e1d64a33d20b1efa4f0c9138d2f0a3212729efd4511f6d4dde28a82730e9639e43708473008e020c02e8f7f1f063e349bb81c5060602349c580bd1eb21e3c442879d27be4836906943f800617fc2c4856d287d4f7e139850d241939e6239851504e6011c041805d0e861d14a33946f276239c49fb85110a16143c7d48e791f5e3ed47c88f73017a0f1c3c68d2d111619ec3ab87a30faa05dc007811302224f7c15152aba5563c02a37c51504e61d2c372851508e6519c2e38047010601743a18745019a0364288850f1f523d7c7c882ff04d602f43c5878f111222143f387cb0d861b3490b832105764a4415a837f243a3dcaa33c2730e961d0c7c1850f0dca1b02a2ac6a91c71514636987c6a88b3dfc9068f8ca75b3e4c33c8e3ea6ef1d0c3a293b51f1a34b493cc6a91a5d3e967c585771dfd1f1e3a18e3f0d6638ea3e1cf7f0eb23e32139c04700061d0c139806927620c1c3e184e90f8e49e49d6934927aa4ddc7cf84f71f4a041406d86b713014dde9ea804700061d1459783c71f4224fc75a52798f8e13a4183845109e613e47d2852109264b227d2cfc31f723e942fd47c789d213b427884eb1ce2482a3e1c7c70f863d760e294451eba3ea23e1c4790f8e09cc18393b100d2011c041800300ba4cb49a49279017a1e3c442879d24421f0c9bb9450a4433e547cf81050a42488406d53778e8a4ddaa28d2b51ef94cb6996938127d65124a27c759165d51267ca85011f214fae9c08fc50a023eda9edcf770a023dca9c0c5050a1e3ec29bbc3c7127e1d6406d81051f893ece28885051f851f1e0018fb30f8e07140e18fa91e0217fc2c492b68f8f3ecc139830700d2011c041800300ba1d0c2399279017a1e3c442879d0f8e39c43e18f9f1f3a3e448e58eb5244325e47c947c3860e4ec4034804700061d0c3a28b2f0bfe17ec3e18fa51a360f1c696893f0cf23ad47d74d1b8ada01747b9858927b63bf2597c7430e8a3ed47bd8fcb23960f1c5978fbe8f8f020c02e8fb304e60c1c2399279017a1e34445881d2762011c3a187451a361f1c73b8f6f1f3e3e448e592211f25346e7d98d1b04e502c602380831f963dec05893031f7d1f1e7d98273060e4ec4034804702c6000c3a287c70202036c49f875927851f1e2f187590f8d257625c895ca62f4ddc0f35303883e505295fc7451a4e17a46914fb388e63ecc0e28fa90a1a3e427d9c47304e64ec47d9838f008e020c02e87430e8a02f43c6888b103a4afc73b8f6f1f223e7c8e5850d1f263e74910c67928aa488469652bf84e64ec47d9838f0106017405e8473008e1d0c3a294490eb248fc93fc3c71a5a1acc695523f9ef614347b94fb384e64ec4023808300ba1d0c3a285110a16143c7d484731f2239e47b98fb51f5e0f1c17d8d2d017a19ec3ab878d11161e8c3ea817502ee003c089811126060a8a7d4c1c5038e3e72150c5150e9a0774303862905413d3679a82fb1e610a863a187451a4e38ac15083fd1edd108e93f80bc879f0be490e4273808e000c3a1848b079e3e54082842309d2124c3cc832504e5108e24583cf1f2a04140238083000601742118f9d286e140c0dd84930bfe02d4192856d017a3e443c792dd110a3c043ce944e8847122c1e78f95020a39dc0238083000601743a18745038e108c24980b51f3e) (ReplayFast.packedGroup 6 0x1d147ca8e71078e3d8c3e18fb123963ee427a8e6b25da0e2c1ce8c968f87004468d84f309f23ee414d8fc28cef00442748e7104e63dfc68d8f870022011c00187090dfe19dc7c18d2f09ea3e2c8c192dd082e0e743bdd291265519de0088d1b04e613cc27c8f8505363e2a116c0111a3609cc02380030e121bfc3a1822d27aa0fcc203841b09f613dc33b808d271610748c18fa1082e4f2c8e592dd073a3e4c250c40d265510763a1877a88371c2437f8f9f1efa3f2c046938b2306105c7a0840d072e4caa203c01127aa346c3a18fc51f8613ec27b8fa123963ee21f9d2a91f1908b600880d11ede08b4997848f09ea3eac7bd422d89f24f042038f7a81a313a40f440b19f0e3dac186933c80231f0c68d8273008e020c001805d0e863d7406893b127ee02f43c6888b0f461f5440e822d07e602c420d8f951f3e3e448e58f9312f219e4a0a84a10022004c25a8173054a062415d82c11d8203e4055441ba65a4fdc7ae80830e861d141e38d2d127e05dc0ba841b001e0434087818905460aec16082bd260e3c0ca2187590cf22cbc96e8fae81630fcc1168d1b1eba020c02e87c304e603449d893f7017a1e34445881d0f1622243c080470e8602c47ca8f9f26063e4c047922b09fe3cdc76040b187e608b468d8f5d010601743e1827301a24ec49fb80bd0f1e221440a878d111620743ea87a3008e000c3a18745078e34b449f817702ea0044007810d03120a8c15d82c1057a106c20e8f030eb21acc05884590ada17fa781cef31d9e3d5402b8f80883b1d1402383c7127e020c063850309fe02c4a0b8759014a3bcc02b8f5488371d143a18d2d0e961b8493c8fc487e708b468d8f5d010601743e1827301a24ec49fb80bd0f1622243f380471efa3dbc9fb87430826102413f930d1af908b668d8f5d010601743e1827301a24ec49fb80bd0f1a222c3ea87a30e860c3c1f9841b045a3e5220dc30f1a36011c04187430e8a0f1c49f817702ea003c086818905460aec16082bd045a3bb47648f511ce2015c06380a487e70c3c9d887431eee08b628286ca81a3346c7ae87c3008e020c02e8743241a02d405e878b0f1a1e3c444888b110a1f9c3d187d5103a1f2c1f980d1045a3e547c88f9f23963e4ca0a841d053b46247c7422d808e346c14c932d016a3d7404187430e8a0f1c6968177001e0a8c1609307045a4c647b4422d9a363d740418047078e05dc0848745127a000c02e826b243a4af41bf92e902b20a72068c3f31a363d74041805d241a02d405e879110e6212c3c6888b103a09cc02380030e8603447ca8f9128923dbc03591cb267a3e4c06291891f1e107424e8483096a118c7cc85330ada15fc30085f11f3903461f98d1b1eba020c02e920d016a02f43c788850f3a03447b4822d28e903461f98d1b1eba020c02e920d016a02f43c588890fce1f0c139804704d64a9c955841b1e06034406c8fad25d31d0c3a286b30d5e34b41fa83209f5b3edc8c48fad0906118ca378fc6a5570fcc90680471efa4cbc2479439289d4a9e3a58f770dc23f1478186af0f8d3c0e04680bd0f1622243f387430e8a108c3c4837f04064a4415b82bb0631106e04687c30e861d1478143f39a363d74041805d241a02d405e878f110a1f2c3c6888b0faa1e8c3e18273008e1144953841b07e60f1c7ad8f9f04d6192c95e43f3808e020c3a187451a5a24fc0bb81751a56003c08681890d660a8c77983f305760b0402c8ecf1f0303e4052441ba41a02d468d8f5d0f86011c041805d0e861d1420d8f5b1ede3e7c135808d0c9638e43c482030d5221de15b82bb242d106e02382731a3648349538f5d0106017405a80bd0f1e221440a87c31f023da47ab8877083651d243bc0d909fe21dc20f8f609f03011c1398d1b241a4a9c7ae808300ba02d405e878f110a1f2c3c588890fce1f0c00187430e8a09ac95592e9011a4cf40628f810d9a485c19082bb25220adc1bf820304953e0602387431f02192ca2a87c69f03011c1398d1b254e1144041805d017a1e34445881d07e645ec7e0841f1f014ba622887451efa4c9c32583fb1a554aae02382731a3648349538f5d0106017405a80bd0f1a222c40e87c30e861d1406680d90a064aac781c2b91e060ad2955cf7d256a02c2953c74b0e863d8c3708fc50c96515471d520d9a363d741398479254e4dec955920d1f2246249c9520d8106017405e878d11161f543d18d1b27021f0c0238745078e24fc0bb8175001e062415182bb05820af4906835180ba02f43c788850f961e2c44487e70e8609ac1a852ab9a363d74041805d04e64a9c9bd80bd0f1e22143e5878b11121f9c23c93810f86011c3a18f631f2a09ac90e837f0d824a449ca52a79a3611e49c092a703d23dba953cd1b1eba11e49c087c3008e020c02e87090dfe0bd405e878b11121f9c0f48f5704d64a9c3668321072e4a42953cd1b2702171a906ceb725d23d0a7c4c64325793e0624e84b50a693c0e10182bb28e51f0e68d82731f0e011c041805d1efe07147818f8d060602f43c6878f111622143d187d5103a1e743e18f831a5e3e049d894411ed53e062808f7f1f1a07149068f588f8709cc7bf81c5010601747818f8d060602f43c78885102a1e34445881d1a363e1c0018f8127621f0c23b80b128523e227c0cf8d1f0e5114281841a9e0709cc68d8f870a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x814132884d0f9e09327d6c4070022000c3a18fad241b023c259802f084e47ec9c64fad862a114405a8407002249ec00192c91f5a25dc182942d010a49bc7ddc7450116000c0c38109243600440388f0f27563da41c5931312bb039c06f895c9f5b00447958fab8eb23ca24bbc74d0e8a25da79bc0112831101e2038f3701b2034c18a93b10a42486c3a280cd00063eaa7d0c08526251486008927b00063c94795852126a93cde0088407057e01c406c80cd062a49ec00187430e8a02d479b93eb1f42486c0c3802d02120ae49ed86791f5a472c2908fb09f5b3e0433b85011f5d3e8679285011e410afe06c80cd002249ec00187430e8a140c15f85091e4a3ee40c38679005a0ae47bb4f37862a101c06c80031e6e1484a364f37802201c418a80b501b2033493d80030e861d1479b921b030e00b408482b91f02039c06f942d12ba19e479d92611d8d3cde27480d9019a004493d87430e8a3cac78a8f2326aa021c9d7864505723c4c756820301be50ea203c0d901a6033418a801100061d14239840700e23e849d893ed1e6e486c7d5c187005a346a20ec75908393e860088473080e01c418a80b51f41101e06c80d3019a004493d8003093e3ad428484070cf23eba7d0c0eb09d20364066800300ba1d0c3a28f372436061c016810905723e0424791cb265e3d7c7828085071649f27c0c4e9002249ec02e829d010a02f43c788850f3a3d7433c8f6112fa3c1a7aec05d1e1e25f47b4429d89d20364066805d053a3d5c77e8087071602f494093229e6f03ac27480d9019a004493d805d0e861d147908f2b23964d5479193af0c8a0ad40438f131d5a0aec05e803b09724b6404e4f0387324df2694c1c91e1e3c1c691c6791df925f61c5814a92bb3d049308ece927b3df43258f56862b0044001874d0e8a0c24249893d0e860c2418a86ca87fb1d343a5808b0112023c75684e312ba3c8a18ac315092619dc00880030dfe1d1438380cd09d2142c288850f00e225f42398f251f663ee490d8187010e3c242cc81090aee348c1fe8d2892fb004428880710a1e13a406980cd092619dc184800300ba1d142038f21010a0bec90d8187017a3c14084878b0f1e222444287770f3a052c4be838b1ebd34a61fd93129a371c2437f839904b92b6617f8f56862b124c184801100061d343a28315127b3c747ca808b2476061c0108117127a143c95b4977811648ec0c38021022e24f649e80da862b1d0c18484930cee0c5436546778022000c07380df01d63cf476492611e490c56008851100e2143c27480d3019a0c5417d80850926000c02e8745017a1e2c3c78889110a1ddc3ce867712fa11cc7928fb32436061c4bb8f0892fb0044001805d0e8a3c8490d81871e0a00b408481171dd200e4039814b04be0dfc9be4977821250ba33bc315010a0bec008851100e213a402e80bd0f1a222c3b2850f0a160334249897708e63d8c33b8fb892ef0214008927b000601743a28f211ebe3ebc0c382090936042408b801500723ba23e1c38b24890c5624983090022000c3a68745062a4ec47bb8f19011648ec0c381170f864bec49ec0f7020206da3e1c0111e32022c2878473080d124e28284928163004400187430e8a3c747b7808b01610c561c687c306120044066850b0a22143c18a8407053a01c417f86768f87037c0758ad88cef021c274801100ba02f43c78885102a11cc7928fb30c86486c9588f08880f004400187430e8a3c840588f72862b004400187430e8a3c540588f56853b004400187430e8a3c8c7ba80b1a55e061a038c1c9039a3c3490d8f28808f3dd49d78f4e8023004407580e901ce02c420383150006011c00880e901be03ac058829d0e8601c403483070a4219dc7cf92211f26512433c863f1c7119de18a83c7008e09ce3a286f90dfe1cf46948d2b0c9e34c2038c3150006011c00880e901be03ac058829d01ba1d0c1398ec11f3e02249158f930cf225f4323850101b601c45a883291c7e1abc71c46479eb63e7c3a18f910c9638e2139c047062a0f1c05887450e8634b438486ff1a561acc1398f68862b004407480eb0162039c18a8407a3ee511218ac01101be03ac05880e7041e3eeca1383152762503218ac01101be511c07380eb1f7602c41078003008e101c323831500d6516a323c64b12ee516a203c047002203a406f80eb01620a74280847906290a763a187451f0e3e547e2927f15b102c614e85050926004407480471efe191c001829d0a0a124c00880eb01d202c47bf83c70e8a011c06e940f011224f406d830f27410a7600880eb01be03a402387451f0e3e5456c83c7144501c6038801085373e5438486ff0e8a3d8c139c3970702325a116cf8509ea3e2a008c01104e6011c3a18745045a0a6c9ea83f3080e0a741e38d2d0d6e3f2c8c184171e8215d62068d08853b004414d93d51a361d0c3cc8f9f1f3a472c27d8fa085371f0c14d830f27c90a6e3e18677002202e4274800300ba0a6c78185751eb63e747c8826b0bfe16242b68f01021e50843cd88890eee01cc01e829c9e07011c139873ba742191e209877a85371f0c33b822d002213a400184f309f20a6c7ce8f930c8e17ea14dc01109f213cc68d8273008e0f1c781829b0e753c0e14c874b0e8a3efc91582e91d9a0b045cd47c3845a00442748d1b008e000c38486ff0e86) (q (ReplayFast.packedGroup 6 0x22143ce806900ba3edca29814c845b08440f482650022000c3a6874b016a08b490d827b039206fc0388eff1e1e3c1c77b918324c21b8478484e31d561b4c94f427b84ca07a410880b5045a19dc90d827b1f5a34ba13dc1e9016a0994108822d0116486c33b87450006061c0168109080e1c2437f839d002249ec13d8299053a0fcc27a84f7093213ac20d8fc4853b1e5c15d80870e8a022c0018187021248ec0c486772436017405e878b0f1e222444287810eee1e747ae829d057e4fcc04c8eb700e60b6499c42bf810e017405e878f110a1f2c3c588890fce1e0415d801124f609ac18e92190d4e4a443c4824f092e0014102838b013a3be416c8eaa853b017477f897d1eb109ee3a2808b0006061c0178021241a4882116c01100063cac79b8f1b1e463c8478a808709ee08b40e4807125ba3bd2116c26b01d20234008927b00ba1d0c3a280bd0f161e3c44488850eee1f2c1168ef50716108c12586a7040621da116c26b01d20044116811524be3b52116c06b011a004402e827b00e63c4c01a803d042a00cc2128f1e842307a4132801124f60a749d88f37243619dc6948f3700064fb422892c9099e08b42398211057e17ea116c7450116000c0c3810924364fb4008927b00ba021c29080bd0f1e22143ce822d276617fa267cf370e8a022c00181870212486c22892c9002249ec02e84cf010e02f43c788850f3a14844ae8679275605324aec05d285e3dea290cd231e1d133e02e8f751e0e3efc0428577289512467c28f6b0cf23e3214ec45103d2099400880b5053a486c2488071045a3bb2248c26503d202d414e87450116000c0c38109005a1bfc90d867708a24b243838407092217fc2fd85950c2e11cc1088fc51ec6021c267920c892307a405a8265053a022c90d86770e8a000c0c3802d0212101c22892c900ba25cc05e878f110a1e744bb81e904ca02d414e921b12e61d140458003030e042433b8451259212442908797057625724b9c7070dfe11442cc80871f823c1c7df92f50aee25ca4aec26b00ba3eec90c92170c964b4c1f884228a433e149b98eff1f4a021c9894491853a022c90d86770e8a000c0c3802d0212101c22892c900ba1484a16895d1f0a021410492f52835101e3a1874501b20ae47c0429d88a24b24008874b1e563c8c78a864b053a06fc0388f1123061b841ff8d18853b192c04380111e3609ac074805d0702108a116c473057d07a614e8e7108f20a741328011000607a490d822d039207340df80711dda3bdc2ff857f23063c2c2448e6a845b099414e847903d2022c90d80030cee1d140c3811726920c34084924f00ba08b42ff856d09223d5c77d8f61010a05343cd879f111221cc3bb8791080e02f2248c29d0006099423c81e90116486c33b8745030e0084017924f0922117c7c144078e121bfc1ce8265002249ec2758499080e1dec8c18416845b099414e847903d2022c0018745030e0084017822d08be3d7a116c265053a11e40f4808b2436000c33b8745030e0084084802f249e08b4248c26b08be5004782422d84ca3e147c193731dfe08b4043849126250d46a058f0483d3493c00880031e363c8c7908f1501d209ac0f485ff0b123bd40e4940083d300440f48f19010e3c6c07480711e524a6c1a8522b8b8a45c27d6cf6128163c1a776c01100061bfc38381c9037e01c477b85ff0bf63ba630c85948cef000c07380e9255a503a290c41f09e6021c92787450116000c0c381092436017405e878b0f1a1e3c444888b110a1ddc3b2879d0f96148433b89779df64c440a646778e8a022c0018187022e042490d805d0412005401c8edf1da609ac1c5921c8a431d140458003030e045c7b58edd24be3d5a18ac4731e490a761328011000601743a18745019a034c06c84e90a0a1444287867700e20c5490d8187005a042408b82b9095e0a747c18faf1e0a3ba40438039017a1e2c3c78889110a1ddc3ce925f00e6052c7af825f06fe095a14ec74501b203340018315030e00b490d80d31a360a72257d37b27ee3daa14ec74501b21d0c066800304ca0c540c3802d0572045c084921b0022144403885050cee13a402e924f053a021405e878b11121ddc23984078cee3d8c776925f1f0d0c5600885050a1e4e747924265802249ec00187430e8a0c541328f1d1f3e022c0c3802f080e19e47c991cb09663e4427f92da880f099405883051edd099618a80030e9a1d2c3a1840704ca4ec418389770a423cdc28a808f095e12cc9fc92fa84cb101c00880030e861d141328fad011e472c2598f21005e061a7d6c265062a02d4203801124f6000c3a28fad0116061c4bb8021005e0c14910922b0cf2117c7d7522ba4363dd477e81c92419488622f8fb6a41b1d140458003030e042490d801124f6017404384f70cf23d5c77e838b02961e7c4398791017a039c06f8f3124c23ae24aec01100e21d140458003030e042490d805d1efa3f2c7ae808527aa1e7c439879112ba02f27d6c01100063c847958f3700d602341828fab9d6a3eaa132c4070022000c3a1920d080e000c7d685ff0ada17ec2288315016a004493d86ff0e0e099490d89770b2a0c1430b86190cee488423982110cf23dda910c0032436004493d805d1e1e3df47b48f4107164f3a132c4512592004402e8f2b1e2a3c8c79b864b083e4ebc22c8f131032) (ReplayFast.packedGroup 6 0x5c4084845d872e05621a8c21108a214041a8874d0c5213a4058845d1f3a3d9c7e58f3f1f862cbc03080ef277a083222ec7430b924cb420d8f351f3e181c33c8e2a88371d141e387591a4e181c7a042118a261454108835188423e4a108c2111f3a3f2c1e38679166108462e4932d0226191c33c8f9e82271d141e387591a56190c7b4403980061d0c3a28e911d2e3a7475283c70cf234b48c692dd162a3a6a008c38d00220404184806700061c2437f874300723a2418a839702b2006410891fc8073143c288801103d202c438486ff0e8a044c01c8f9d1ece0f1c1cb83811415044e961810100ce000c38486ff1d3a3e4c7b0831502260e5c037880902b2221400c87cb23fa097c90e4315a5a246ba089c40300de4bca01cc50f258613a4008810103d202c493b85c90072222c3c68849017a044c14d856d06a217c214dc0672689044e2e484e90926019c00187090dfe3a7c28f93410be100e62e4850f0a2213a4249881d062a00e47ca8f91083e127425c8ec1022301248d1403989d2144418a881d0faa1e8c2e4810109261d0c3a283c7244e0a6c01c8d2d02ee05d424e82bb0eae19ec089811103120fbc25c92d51cd245c218ac7d50f4617240018e911d2e399c10483c7055200e40bb946902e9004624980b1062a3c9478880ef00220e3218ac38d092607a40588511002209ec20383151e7e03bc7d944079f7203bc79d4315878e1d142e48a2284f73e540778f3484cb000c74580ef1d3d07a603380b124ee000c7498f751eae01840f48f7d09ee099418a827b017a508c96e91830bfe3dcc7bb856d083e24f407284591d72206402491ff109a466412f87cf26023d1213dc27b1ee90d4630092f0862b3df47ab8f6f0e121bfc3a594230bc6460c91f8f77127a0e5c36e8381057f1b3c67e42659eea07a47be84f71eae01840018e9301fa019c05892771e62099413d80bd01c23ae404480db053b012407e806725a201ec19192d484f73df427b8f5700c21e3c442881528464b742ff8f730ada107c49e845884cb3df495a8f7b247e140c2388f7683d3000c74980fd00ce0c240f480db002e01e20f4cf7509263ddc27583091eae018478c8f6f00063a4c05892770e121bfc3a180cd0a22143c7bd85c903d202f40728eb9009247fc1cb877b04230ce436141e99eea3dcc20f8f191ef6172427580031d2603f493b878d0f1e222c442881d0f96127425a84b709723dc475c804f015247fc1968211268502c605882fb05f23d6a058cad91edd004628792c30a2213a42499277017a004420a80b103d24d9478e41e989d2143c96180bd0f1e22143e5851103d2097c1088f5b1f123e42108c37f0ef601bc2e483811ecd07a6274850f258602f43c6888b0faa1e8c28880c709260c2419f82bb00720f1c0b4cf9508e23e42058c4e90a1e4b0c05e878f110a1f2c0b48f1501623c820b4c4e90a1e4b0c05e878f110a1f2c3c6888b0faa1e8c28887090dfe0e5c0b4825f243a3d6c7b08f670b921dea0b4c50f258614440638309067e0aec01c83c71eb63e44058c2090c86094201cc2a3001e08240bb8f610b923d9a008c79110e6212c3c6888b0f4613a47b78f751e323ddc7bd8f310b92181c2f8856d02d1000e008800300ba1d0c3a2826500723c74485808b2436061c33b802d005e04240f48f93239612cc7c880d909d2142c27f850901620ae41c78f9d010a072c15f80bc83d3004401c890b1e3a1d140458003030e0424010802d04ca19dc9ac927b010e07a47ad93b11ede12bc33c8f9f061e08b410881cb1f3a091e2888e708423017410880bc845b13a4738421180ba1e2c3c78889110a1ddc3ce926500e507a604380110072242c78e87450116000c0c381171dc648ec0c482650cee4d647bf925f0ef2222c3c181e9039606f47ce8f35286e498476084b9013507a613280391efe00444858f1d0e8a022c0018187022e3b8c33b925f0eee22243cd878b05e6021c084805d017a053427484f50ada17fc7ce403984ca004400187430072472c0f493b1095e0a7413d87432396023c247801100061d14108920b1e42061c01784b30a121072108c743011e000c02e8745042208b40c38677005e042425984e909fe142415f80bd010a020477e8f7b1d72498412342bf80ba1e3c442879d08e63c24a178fc28423004490d8210853b142c73841e98e8600e48e58011000607a413dc0710a1217fca1a8eed084e486c2c08fa31e4107a6132924f0e8600e48e5848f002207a46978f211ebe03a490d835083d300e40f48743011e000c3a2822d030e00bc259847309fe1424a36422d8022084610893152869084600884ff062907a63a191cb0022000c2859435005e109c8fd8f1f08da3c8201cc01124f607a411693b11e6e486c69481e9045a4ec479b87450116000c0c38117021200bc01682650cee486c008927b27da084402e827b24163ebc7838eeb1eea00e4042926d00d201743c5878f111222143bb879d00e605340a5825f0ada0dfc14e427b83d208b49d88f370e8a022c0018187022e0424017802d04ca19dc90d801124f612449f6821100ba021c13d80bd09ea13dc24c84eb1f963f148c184171e821034519427b802249ec9d8852100d201743c5878f111222143bb879d04f619e47b98edd264600e41bf8073029a097c2b6829d84ae036422e427b8f1e))) (q (ReplayFast.packedGroup 6 0xff428785110e961d34322849309c61d143a1808d060a0ae414c86ff0e0e00e47c98f95284e3e747c883250972172478085990aee368a1fec7450e86023418282b9004651643634039810600e42498743002202341828745056a0aec15c8645275e0a64961894927f60ff4192879f1ec23c1c7d78fb91d8e3efc17f838b021e15dc07293128f3f252437f8709073a0e3406392c30106191424987450e86023418282b90406008c00d82b505764ebc22e810f0f3e17243ecd2670ef51e7e7e18fb51ea63b3404ec41f008212e4072809d002a1e169ee878488bb1d2c3a684e30e8a4f8c7848eab097234541fd8cb887fb000c0b68e9c864b00b401187090dfe11720b6c0031d223a7c7468e8105fe010425c80e501274efc04e40118e861d140088039283207140e18fa91f263d6c7b78f9f1e024b7433c8f910c8e192c0b68d40807300e478e894900e100e64a48fa8802302c493b80030e121bfc008839d0072506419283fd01263a5c7c98f5b1f3e3c0407e8679070a1e7a3e1c0031d2e11440358743287a01ec0258049259a4cd457f479f821e01840018e9708a201ac3a18745193a338c0b5943d158a14342ff92cd0ada054c3cf88730f9a487412f807a81271c2437f839d01621d0c3a283c701263d847838fc100c20824087838b193a1d643598fbf04a214342ff87cf0ada21343d0815281271c2437f839d016211441e3835101fa024c3d2c3810ced1dae24f8b2f0eb212ca24fc5c927c60e2c7b34093878e1d0c3a2891f1242325c64e84990b92148433c849b021e3da47e5849f041217fc2b6838702a61e7c3ce8873110a1dac3ec87a5002a0a8c0b8803501260aec0c480a51d9d0ff619280390e121bfc008839d0e860ff47c98f5b1f223e7c780864b0cf24c221fec6ff00720c94a0c870900220e743a283c707fa3d847838fc125ea0e2c64d43fd864a00e4a0c87090dfe00441ce83fc8ef32aec1fc8ac887fb0f1c1fe84cf0cef0e0c77d44cf8e861d141c58f051e1e148458a43fd8e861d1464e8c9b0cf23da43218fb686a3000c3a187451d223a1ca048ea4864b00e4a0c87090dfe00441ce80b100063a4c7b78f751eae3bf47be806501fa0184087838b09ee0a74a06850d0bfe15b41c381530f3e21cc3e6832523063cc40708eb9009201ec8cc825f1e8a081412543258a1a17fc2bf85fb00063a4c032874d0e963ddc31680e51d72022475a832523ea1372192c049011203f405480a7064606ac9c8429d9efa39cc3a187451ee624f464d8ce119f609ce1e283bd0b9607a63aa8ec280731c2437f8011073a000c3a6874b0612124c01c87e91e3a3c8c7448f151e323bd4792806501fa0e2c139850f01b602240f483fc84e73c5477a838b0fd219ec73686ff0e8a1c1c4a48f210b323ca42bb8c9519a608463ab83bb078648aa01cc30900221d0c01c8a290e121bfc1ce80b124ee1c1c4a48599042209cc7c98f5b1f223e7478085770b920e1466942738e0e1bfc4a48599071a124c3a283c7053a09cc9f183251ec23ebc7df838b0aee3252192c74d0e961d0c3a293e30b923d9c1c58c9d092e324c08884e2853b1c1c37f859909d24b0c3a68629064a4f8c14e810f1ec23ebc7df84070f850c963a28c97257e3d9c1c58f0c853b13a42e493e31ece3cfc7d9810f071603bc93e42118e121bfc1ce80030e8a3a447438e97231a39e201cc49306121c2437f839d00061d343a587431d263dbc7ba8f571dfa019407e838b0072143c06d8089125e24a40f4c4e3092e249a01ccefd0dfe1c1c4a48f730b323dec2bb85c919a500460f48011283200e410880fd06a207a4008941904220c9496e8451007203f403380b10e86133c7c98f35287a3e7c4bc867901b64b4414e8aff031a3b0228fcf9d1e6a1d343a186291f2a181c71544cfa5ba1144a0c9277099e10741e392dd01fa019c3a1874509ee19e44a38d2d1296172410680db1e7e222c3c680bd01c20a7476644cf878e4b7422880fd00ce1d147a08767127e036c968829d15a20634767429b9f961d3414d4351862a03f403387090dfe0e5c0ac80270032036c19391fc864b00e407e87430e8a0d447c98f5b1f223e7c192864b0cf2133a1a8c0fd00ce1d141e383511ec23ebc7e0864b1a32251406d832900fd0d461e387430e8a044c2ff858106a219e46a08641083718fc7af43519f6e11d47e34113878e044c33c87591661044e7db8fcb0b92044a14dc62908363f12108c0c7002207a43a6803906a20a6c108850d0a02161431292f0842300e414d80c700ce02c438486ff0e8a08448c185f3234a07fc0c492cd080647f41cb833902b2042428f8f931ec23f0403783c70c82326a28fc7430a3e3d6c7ca8f9f0c8219e43678e5e8a3f1d0c3a283c70f5212cc33c929489670e047b4435183d2004427480b124ee0d4496e8503258612cc7c98f611f5e101c7e080bd0f1e22143e5806f265112ce008927703d200e41a892dd0a06178c06380b10e861d142598f5b1f223e7c32586790c8e133e6a0816b25a22c4a259d2c309d2031c0a487430e8a0f1c26784b31a5a19e47a080ef017a1e3444587a30faa50cc0ba44cf841639aa259c3c7258613a43a18745096619e41068d4111161e3405e80ef1e5e192c79c44b389d2031c03387090dfe3da47a0820901de02f43c6888b0f461f5415182bb2422) (q (ReplayFast.packedGroup 6 0x13ac1e38209017a1e343c8888b10e61e8c3ea880b05460aec16082bd1d023a34044805300721ffc07a8e85014a04340c4817080730f1c0e280030e9a3a2c14e840d0a2217ec2ff92f30c5a0e2c2c08e868023000c3a187450022032406a80c301ae06e401c8f1d1e463a2478a808700c20bfc9bf94191e564ebc32282b5057213dc7898ead0576006c0208113012603940708f2523623c42089c0031d1212d425c8f25230a0cc429a4039802206e406a80c900061d0c3a28083022600e474b8f5b00c24a2c1fb80b51f3e1e641a88f6f284e4ebc15c8f4b0062460432082671f2a03943c4435180720fdc7cf80111eb63e4c08987090dfe1d0c33c8351073a3c043209308883b3e547c9874d0e961d0c76084e3036612e40c68ae886a33e7c7ad84510e860764a1e86411c710afe00d807a808f480c7c740398226004406a80c900061c2437f87430e8a0fdc01c8e9d1ec23f041a8839d1e0e0e2c20e8f75057200c48c08641008e0afc7dc441d9f821d0c3a283c7193a1acc64d435187ee00e47e08351002100e63a2801101aa1d0c0648039057200c4089841b81ae033c22f420f8e961b747e28ecf0972370a01cc011041e074c38486ff083a0e741fb80c3019e00e4916841a88bb19e49e4441b8e121bfc1ce874d0e861d140d9841b078e117433c88a7082a343a22ec7451ed23d047678f0f0716063455d441b8e861d147be8e731eae3ae477e8f31071606345608abb04e62b12107c7090dfe10741ce83f70226114400880d501921d0c3a2841b0532191415c8031041e46043cf420f88a2083a20dd42d078e1dac3a18745193a325c33c8766853717243ac829a87ef4dfc00840478e861d147ba8047056a099c1998331276e2cb2192c74d0e961d1427181b307ee0f1c0a4841b07163d8c79783251d6d106e3a28ef71e120c9475543f79eee3cc47ab8eb91dfa12e40c6838b157d0e363a28ecd1e7e3f0c192c18d09722b2a14ec74d0c52000c3a2918d1d463a7c74586071a4d05263a18745193a325c24b8c928227020c00881b901ae4b0c1c692c9016a044c7c98f5b1f3e3e44945841f0c960524780810f053a19e47b79427275e3d2c02080150eca222c3c68813017a4ac40709212853b052478087090dfe0e747ad80d7071a3e7c7c8864b0e864c220a4cf5b01ae0e347cf8f910c961d340a481d1280e3cd42e486470cf23dbca138645031a06cc57e41138dfe004406b838d01aa032438487430e8a0fdc00880d7071a02d437f92c92586020c0dc80d501921d3438487430e8a10741ce811303a6117414e8299275e191415a82b903660aec101832508363d7c77d8f2f288e3d0c20f810f031a010407080150f0a026220dc38b1e0a3bdc77c8eab0c9603841338788864b0c9420d8641064b1d1464d8ce102d62b0a14ec7430e8a0a741928f5f1eae0f1c33c87d688bb1d343a28f691e1e3edc1c58643193633849e1816b0c8a06cc56141138e121bfc20e839d0022035c1c680c301aa033c06487430e8a044c3cf9423056a1f6415c441d8dfe004406b838d0e1207440ec8397082a1dec2e48f670702247a1fbcf611f824bd41a8839d1e0e0e2c64d8cfb078e0fd43548f75195e39fc67e435183b25072192c38b099e0f1c77e429d8e861d1414e809d878e4fba01cc0031d260f1c1a840118e861d14008808d060a0ae40118039013a3c747958fab002202343a28743060a0ae40118003013a3a2407e80db00723cac78a8f231e3a19143a687090dfe1d2c790864b064a0e7477a838b07ee138c3ac85031e51027601c874500221d0c04683050572008c001874b013a3a5c7cf80fd01b610742288eb502da50f4a2486dd0d9e1f1a20ec01105320274a1393af1e9601047ad806100721e647cf8f93010602d43a28743011a0c1415c82031f22107c32583251e02043c0e180150eca222c3c68813017a4ac407280e1286e3e7204ec0390e8a00443a1808d060a0ae4011864505321c2437f809d08a23ad40b68325073a083c20e8fc0841f1d2c36e874d09c611741078929093e0e2c3e386cf1ec524a61fb89278d663402107cf6907163f141078767097232e20b6c1050a02036a04ec039016a1d140088743011a0c1415c80230c8a1d3438486ff0e964b24192839d02da178c43b84e3013a39ec7b08f071f824bd47dc8ec70716338467d8c9b197e03941de83870cef15048ba409d8e961d3432284e3011a0c143a18745056a0aec15c92c304060a6404e89270cee0e2c7848eab07f6345a493c64505321d0c1fb8929288e249c7b143f78e860fdc67049298e86192c7d88ec5124f12e43598cc087ef33ec24b8cbe813b020c7878fc5041e0fdc7db810f013905b601c84210e8a00443a1808d060a0ae401193af0c8a0ad415d8039010607140b680fd0dfe0c94384839d0fb3006c493849f0fb1249e4938f691ebe3d9c2e4863f19c1249e38386ff0b32247c6708cd30c824eac7db491f8e861d142e485cb1f9639f43208cfb193619d43aac3c5077a1d548b8416da5924b0c0018e9d02da1e7c43bc1051093140c06d43258e8a00443a1808d060a0c9415c479f80063a941fec7591d4500e63a280110e86023418282b90c8a1d3438486ff0e961c1c24984e307fa144428780391e523c8478e8f231e2a3c94756832509720e7477a8599071615dc65b40398022) (ReplayFast.packedGroup 6 0x3bfc96e92ba80df02343a587430e8a494c15a40398022105c011924f038a020c3a58311007201bc0ba806503d2022407980db09d2140c28686e125860a6c1e3820b0ece1e3444587a30faa0c94007820902ee08347b443258e8a0aa433c8f41081a1b54688429b9efa3cc47bb840d0da64a1a0f4c0110046105c01c874d0e961d1417481b303d215d40378011082e493c14d85030bf618043ec429b8022008c20b80390e9a06cc0f483c70e960ba43c2806f0e121bfc192820900c20f1c92781c5010613a4286829b11161e34228820b84163ec214dc3c701061f5410682a305823b3a0f4c74b05d21d0c3a28f7d1ce63cc475c840d031a2b7c54e8ac915ca172c1f083c503d105d600187430e8a3a947498e8b0cf20f1c7b2406f8022008c20b806f071a0fdc089924f02ea0a6c7b34039a49e1c2437f87430e8a12447ac8f6b276a0fcc7c689471a5a343c3ac83f9041a229c7c5888b073a1f2496e93291f05008e008924f038a020c3a587430e8a00e4046830d056a0ae415d8023042a0bb41a880f50eca034406d89290a0a143c7b08f851e9e3ee49618261123d1d963a18039061a1d92494c74b00221d0c01c808d061a1d1415a82b9042a0bb41a880f500460aec92781c50106034406d85110a1e4b0c3dd873b0b923ecc9a7891f81e2102490c435180721d141868743011a0ae410a82b50576004492781c501060d447b08f851e9e3cec0308261081a03b4068921886a300443a18039061a1d941a8449f8046006c00180791d290d463a58743011a0c343a282b50572085417680230576493c0e28083000603441a8851101b603cc4948e9486a3105c92781c501061d3448f892901e6036c282850f0c524b0c24f8f631e5e0d447b3449f81060714927849f0f1622243f387430d861b343228f3f1ea603b413093e89253000c7488e8b260a4c7c030840d2431247e001874d0e8a3a547998f8b01e6172406d85050c523e1c3038d7707ea349a01cc743007203543b2c0d70d9515d679793871d6d0e362ba876480df004420b8f570aea0e3201cc0110e121bfc3a280391f0a3dd41e38397082601bc3edc4091921191e07884ef0179133e00191a11d3907967ba8f850e961d149e64039802200e40f29183099e247c32387db11eb01248d847dba3060044001918d0e75191e1e38011249e0714041874b0e861d1417486470582038c5cd88f51742172424c8f67017a08243ed491fa3061eea267d183099d079601c85050022493c0e2808300061d0c3a28417123e3a447ab8f591e5e019407f83c7081a03b44998d0f1a1212642e480bd1ece1e2c2fd88890c021ee40f2818b031a3b6c75b805100f1247e00884170072141492780610aea17ec30087d9123e0f1c4a4873b081224a24a4c011007201842ba924f082e14142fd86010fb2247c1e38f330e76102c494c5050e861d1468784971a0a14a4360491f8a0a17ec30b8601082e493c3a187451ed63cc47bc840d01da1cec48f8d0f092e1264682920f09ae3dcc2348f70923f071404187090dfe05ac0f287bf10e61e4405e849927f64d8c96e839c8fb301840e280830e9a1d2c3a1874505d206cc3ec83c70412247c3c289291d620b040718ba10546126498e492992521d149ff92f9127b01348bf492980061d1474593871d01247e1e387451e663af40c6840b15911f660e280830e863dac75c8f31031a038c20687d783ca2b9456f87bf09324bf23b5c791017915d60308011082e493c0e280830e861d141fb8575078e1eec39d85c91e7e10340768d0f093202f43c8887310161daa3ddc6451f1515d604885150f761cea1fbc74d0e961d1417481b307ee0f1c2ba87850b923cfc9c38ecc8f0b1d146848b9b081a0b0475845758e8a3ccc75e8f8b031a172456843f79ed63ae47988f7b031a10342e48ade8227000c3a28e931d2a3a2c8c683c70ae900e6008803907ee3d5c1e3811302223d647ab8f630e9a1d2c3a282e909c63adc25c82c1172d1d963228f6687ef004401c811307ee04443b2476b87024bca3b3c4eb261d1d9628885ff0ada17ec30c85e3249e1d343a587430e8a0ba42718765078e1d9c7c38ec905822e845cd8497172d1d9e27587671d7a3b2c07883871d5611bc9754767878e03ec032874509722e5c16082c526963d223b2d24f1ed63ae47bb8f7901c613ac907846f1ee50fde030924f038a0fdc26783c7041219147e184eb01f6020c7c580f1017a1e3444587a30faa0a8c15d92d50ffe0624778810d821a05c2267c6451ef50fde3a6874b0e8a0ba427183f7078e191c2678f871f860b042e48b9a8c8f3b34322c5c90e75133e3a284b9172e345416085c91f150fde38486ff0e8a3ae47bd8f770b9212e468a83fb072e32e2089c01100720194971811282eb03cc03081c501060e341e38209093e1e3444587a30faa0a8c15d92d507ee06240ba8171021e4f8a24fc4511f0e3cf47e180ed27a5114627580bd01e203bc79943f781e64b921c6c74d0c523dac7988f7b1eee0d4620685c90c0e35da089c011082e1d3438486ff0e96138c0d981130a220c962fd85ff0c5a16041ce832482271d2c174874d0e8a18a408983c7071a17245688d151a4e34245cd809703be3ac2089c74d0c523dac75c8f311ef63ddc25c840d0c0e354a01cd24f038a020c0018e911d3e3a4c74a806101e2)))) (q (q (ReplayFast.packedGroup 6 0xe5c2098352813b3c6c8c18f2503a63c5403080871e3a493c28885fb0c323c9c209809d0ece072477a92dd08de3c8204ec78f110a1f2c04e40718072008c791808700223c7479480710eb23caa038cf2900063a2407d8f1b1e2a3c7438486ff0e0e01c420983970e7610241c085eb0bce329c6558623062a164a038cf291e3a01c478a8061249e3c6c79286470f1e22143e58413013b3c540308f1d0e121bfc1cb935108120e044928b91243a0c3478c403980463c540308f23010e004478e924f1e361fa43a18745082e3c440df840d01da00e404e94191e56023427b80bd0f1622243f3826d24324fa415d86a7056e080c3c4410d83b24b7204ecf1d1e2a1fa438486ff013a13cc24c8f2109420e749bf92dc813b021c04e80ed037e018405e879110e6202c3c588890fce10343a1874527d20c7c15d810d1e3202348b7410d8fd21d1414f84010492343201cc01100463c6c78880ed1e3a10340df84171e2a01847918087249e1c2437f87430e8a3ca494d80bd0f161e3c44488850fce1f2c1cb935107024fa4648892517221b3432480d90d823caa011c0110006008c74b8f9303c600e40e982a280730b2401c841303a6000c0868e9680733dfc7ad8fa91f3a172420983f7007215bc7b740399eb6000c74b8039063a038c47a8ec0863b09a42e484f505e6018404186f90e121bfc05e831d242e1e3c15d82c1110a3b043e587ff243a1cf41bc839f074e31c201cc50500710fde1348f9d1f52000c74b80fb05e601840418f950c8e1e343c7888b110a1e8c3e583f71e02043c1c281730496062494581f687ef03ec18a438d809e45fa0f1c0231eb600447bf82f300c23e4c0418f35037603b40f18f9f0f3202f43c588890f721f9c1c6840f04d20c8436686d31f2a463c1f9c60103cd0f163959170871b3e4c164cf9d0b923e7c7bf874b0dbe1b443e341e39efe3cd407681bb082e3d6c17980610106103c134831d1f3a0f141c680bd09e63e440018e971f2a03fc28882f300c24dfc16486cd03c50e3607682f307190f167bf8f3501da11441c6c78b11121f9c04e8320863b020c3a1874509ea172490c89511a1235f415d829f22de3dba0f1c0ed0376000c74b85fb0bfe4b74300856d1e02043c0a6879b11121ee43f381e3063a06240c682bb25aa3b02164c5110b8d027628880398e860b22011c011000600e404e81d300463a74151c413021b03ec03292cf03ed008e01180110e9600e404e91830dc21c2437f8413021a0a8c1cb835388120d4c3a28d1107f632ca1a9c6a926cd0a8e209874b23061b8438486ff0e8a3d6473a839707020e3445383f5078905261fa814884871d0c3a283c708b9043692781c501061d0c3a28f8d1ed23f1403084eb01e202f43c6878f111622143d187d50f96043404684b3081209a41218353049504360018ea501f607140418f7d2786082415182bb05823b3c96a87ff031204347794325924e33f216cc5cb22e10a6e00187430e8a3a4c74f83c70cf24dc204ec0230842027401180110e121bfc19287bb0c8a3d9c73e839708120e041c6426180060ff204ec011082500e60118011249e071404187090dfe1d0c3a284170072032406a809d1ec23e147e08f3b00c21034076816f1f7e07641ce8f0726ce0e2c64883c70d6e1aa47ba93f5063d027601c80c301aa0324008841700461c2437f87430e8a0a6c0ec839d013a0ad415c806f05b209847978e6f1e663d0477b838b08120e321e2c6a9193d098615d87090dfe0e743bd924f038a020c24f840d01da4d9c24c826107e63bec02f83c487e74d9c03083c58d520c7a130cf691eaa01841309218871b1dec2e5874507e64d9a04ec7090dfe0e7420b924f0e861d141a8838d1e5e3cc47a08ef7071602721c6c77b0b9607140418745081a03b49b384990a42017c05e879110e6202c1c686790cea39cc7ab838b070e32443949412871b07147b48f7d07164bca1a8c7430e8a12449da93c88537004414d87ba83d31d0c3a28d091a1e172433c8fca8073004420b8023249e071400180391d3a3d847c28fc11e76018420681e902de3efc9af8f851e7603b4041874d0e863b1c0d9806f031a036457285fb0d6e180492041e99e76000c74e841703cb079402480f3099d00e60088417004600e40f4829b06a20e342048f411cde3cbc38486ff0e8a0f1496e839d1dee1dec9b3838b0b960fce33a875519210f167a08e6f1e5e1d0c3a28f390c9635ec68682731b250e369278003071a4d7c748438d871a4d7c0e2808301da018427b80bd0f1e221440a840d00060f142ff856d070e3a1c96e92b91d350f1604680030e861d1406c8503056a0aec3f7438d80064d7c75243518bc6493c0e280830e9a06cc03780d90bf617fc300856d06a23cbc7a093cb1d62018407180bd070e1e3c77b888525ba205495c8f3886a30714041840d01da0e3475b818d11b60d421c6c1c5010601841a8818d1d9e13dc1c380bd1d561e3c9758885083e192c40a845886a31d0c3eb429b8022008c14d935f0f3d0c963228fca8537105c3a681b30536191479f429b8e861d14206829b0c8a39f47668311831a2b7c564827315c90a6e7e58ecf0b92063456f41e9a49e000c74a8f591e660fcc7c686451f164d7c0f4420b80c251720f4c061038a020c75e80e1017a1e3c442881500de03642ff856d070e) (q (ReplayFast.packedGroup 6 0xc00893b11d2603ec034923d00224ec40118f6b000a10242098f750e9a1d2c75c816f1efa1d647bd91830dc23ddc27186d3097235620b7c023002201a49d880050826000c74987090dfe0c3c0b7801b259a095c8d7839882df000c9d88e9301f64a0a011c011000a079401181e3078e000c3a587430e8a3a7475282610cf2460c36e9294804700140808011276201a40018e93051648f400893b11d72000c7498f75000a1d3437c87090e9605bc7a283770046012c966804f1dba3dc4272819106de12ec55341e58022001402381e385160c1c0348023003609620bac1d101b505be145810d80d21da203ec7451a1234c41d68c1a808f00e40018e9b092611c474f402385160404941400580224ec493b806900061d2c3a1800500463a5c7c98f7f1ede011c7cf867900fa03fc04e807b0096013402492cd05ce4be499a8a9e813b3e7c9d88f6f1efe000c74b874b0e860a2436f8f4b05ce1b4415e8c0280fb008c7c9801127623dbc93b8005008e3e7c33c8f351efe105c3a587430dc23e54369840f1b31011e7bf8f3501da06ec0018e97276212bc3a1830f007208b47c88063008e141436386cd08d63e3c027918504be0a249f84047845a3cd40dd8f7f01da4ec425780391f22018c05e879110e6212c7b78e770e9a1d147ca8e710a2218a47ce85c90c0e147c69385f10cf60f041e485728047001420b80112762000c0118e9d03ca3cea011c011000a105c011804700fa02741e3810d01fe01a403c4113842608f204ec0ff038a105c9d884af24ee01a43a58f6b1efa3cc427b80ed081a0274024807b04be0a2436f86d112b24fc204ecf311ce61d343a1874503660c4475c407d808e0044002841700464ec4034809d078e043408992d700f9044e27584f71f8901f600893b1000a105c023809d078e1d343a587430e8a138c03e893b128e125c49c407d80224ec40028417004601f414486f90dfe1cf412f8047013a0f1c0e284af24ee1d2c3a684e3041e5044089407d8022001420b80232762011c04e83c7021a01a403e409d8e961b843a187451ed63df47398f311eee10343698d991afe09cc68840478022001420b8023038a4ec4257927700d21d0c1878039008e141407f86c70d9a02741e3810d22f9044e08981691e66038c758416981da038475e4113817a1e2c444878102263ccc7a48ebd031a0104162809882274be490b410d8e9a1d2c3a1874500960124966804f266a13945688ad7092e2b2a04ecf6b1e624fec7b980ed00c602f43c588890fce4fa412f8279252e3d12023c011061e00143a587430dca1b0a011d3b100063a54089824702e90016008806900060c1c0118e97051602740118f9300224ec47b780051f3e19e40018e9701fa0a2c79a8069247a1072011c011060e01a400180471d3a0a2c011809d84b2006c8c240238046011c08680031d3a004414580051f824ec47ba81c5071e0c1c93b809d1f72101c27880bd02de05a2086c05f00c63c1c0868fae82d303f414583070f1a1e4444588730faa202c9d4816927b105be034816e808f00449d892770046001402380fd05160c1c03482bf04b105be101825882d30f1c07e828b038a0c1c0348333283d027607e828b060e10541a24047838a4ec41c7830700d2000c3a187451d4a3a4c27b8679078e252c6968947041a222c3c6881310e202f4132887703b23a1c0238e9b1a3646241098e991d1a18ec69d404789ee107c02386cd0c7e1af2023c7450e86251c0018d470d5e11642b8918f0c2e3a82002c011092600e40b480110072124c0028fb908e23eba002c011060e1d0c01185110d8e00e424993b124ee011c14580fd082a0cfc0f483c7053a001404e82a31e79027624980fd051601a491e81e2800b0f1c17d82bb02de071405e878d11161e8c3ea82a72752003c002820702ee125c04982a1013a0a8e2388f3885433d4416e8ec8853b00e4288874500be018c4548f0503b24bea04ec3c705f605bc0e286cd013a02f43c5878d1112222c41687a30faa0a9c9d4800f02ee05c424b81df235107a69d882a31eed078e07780e11d9105be27984eb1f61027617d80fd0516071403480bd0f2221cc40592f306fe0afc9be404780063a7c2388e9a804700449d8927700d2000c3a18fa900463a5c7c98f6f1e6a3e7414580fd09ea17240238f9f071e19e44bd87c31f224c0c40e888b0f1a02f4070923d1d81011e7ce84f500063a5c07e828b1e6a4ec4034849300723e5413d8f910542018c20f80bd0f1a222c40e849d096e011a011c0112762008c7df8f75078e05bc0018e9d01fa0a2c7df8f3b00d21d343a284930c523ee4303807700960124966933515a5008e00893b10046105404e8f3f1ef60f1c20581e8813b4f441e3875903d2102c7a04071a63a0aa2011cfa900220c1c9d892770df21bfc3a28493004603f401c8071013a078c1458415067e0aec39e82c9053a03bc7988f3f078e17246988d0907622cd2164c7451e7a3f0c7bb85c9078e102c684429d817a1e3444587d50f460a742388fb4853b172414e82a388e23dca14ec3c72752003c0bb41e385f63d347bd8f770b920a8204ec30709d24d22038c74d0c521d140318f731f6a3ec479c83c70c0e250201cc50f1ce1008e0018e93078e0a72008c7090dfe1d2c00880231e3a3c8c78d803900e2460c04e8f2b0dc2) (ReplayFast.packedGroup 6 0x28c1204077800a0044022800503ca019403b80c300f502c63a6874b230a138a03bc00503ca0194045874d0e8a48ec0c3811723fe06da022c7090dfe486c1cc84130116000c74b8e951d0e044417a8409070602c4596938b04d23a4200ac4172436008c38486ff073a0444043825f02c604bc927877b0932126c24b814b0392005406a80c3008a3ccc7978f2d07164dd49f087cf109a1e4c3b680bd01c6500c0858076808b0724927921b004601049ab814d01da103405e92190f160aec44492d50f7206240f0404182d201bc020840d25f24862020cebd1e923dac16280410125005690d8023249e052c0458745030e042408b81831e5e3cb476b838b040a01141258015270a1f3a0c1c7450116061c08b923b03120724927921b00460534076840d248505360118f591dbe3d249b98205246a011a0a5d21b1dee3bfc77c81bf01da103490c82bb057a1e5c77e4111810e097c0b1812f2436022c00187090dfe3a5c74a8e87021a0bd402f81c9082e4c1474580b1081a1e5c9c582bb073a486424c84a0821b021c0e7923b03460624930921b00063a5474393211d023a1417a805f039200fc08680990f06222c3c68767017a3a7c27a91831d45043600182bb05821e5c7494039a7621d0c03189551e0a00e429040b1810e486c0018e95260a3a1c745805f039210340588e85021604340eb8ea309ea02f43c5878f111222143dc879d03ce052c0a6837f0bca1dea086c00324363a1c02f8087247606240f087bd0f7e2214439879d0f22053405e856d09d213d42ff8ea28163000c7498e951cce1d2c3a29357022e3a0417491fb05824dbc5d681d7172a19ec1088ea2808f042c0a54011800a058c00880b104be1d7c14580468163004403480052436022c38486ff0e8a02c40e78187005a3c0a058c011276201a4002921b02c61c2437f874b082a0e640c18d3524124df41758047003603dc03d404780224ec40018e9d1d26011c33c8ea480f3022c0eb887680ef011400a4011800a486c0b1808b00061be438486ff0e8a0e7400881cf24c248ec0c381a3005a043403b807912163a5c7ad8ec11dc63dbc146935d06f23d2c9cd8385022101e690d81631a6a073c930808b0e8a061c016810d01620064010810100f104461b78b6a821b1d0c3a2938e80ef1d14002808b0022073c0c380190042040490d87090dfe0e74001810d00ee3a5a086c7450116073c0c380190042040493081631a6a486c03d80b0816b04443bd40b180061d343a58e911d3a3a1c749838b0cf23a945098493092e138c5074011800a486c01181630e121bfc1ce8d35000600444858e971f263d6c79a81bd010e083412f828d1e960e1410280b105321e5c18294270662038408680b51f3e1e6432087888163021c7ad80b11ede487433c87cf1f3e213424987931f2a09ec355420d8006083474b407d80fa1dea008c00524361c2437f839d002203f40f291a0841b07940f4c0fd24ad0796025808b0e9a1d149bc4149881605220b7c40b07650526648829f170504363a186c280fb125c03e83830219044624b810d8292328a04ec04d233101f677d8ef708160e04651402380be018477d401182c634d490d808b00061d0c3a28e911d3a3a2c74382ff037e0e2c0088ea50cf23a4c18282b9005a47ec0eb83fc8023021c03080030e861d1418484931d3e099427580bd0f1e22143e5801104a2080c10482b91d25004618480030e861b2c28786431d35001600186f90e121bfc3a5874500224ec400287e91cda3c747918e891e32506433d830f00723c8427980231e3601f404e8289269a1cf42098f1305ce0ddc7948409057a04445b687570b8a2e541a583df22e1027678d80031d123c7403487090dfe104c10784091dea0e641c18257165a084c13a8f1280fb3c6c01c8f2100c63c749d88f1905f6000c74492771e2206fc076840d00fa097c1449361243101f69d88f1d1e2206fc78c82fb1e3603b420680031d12481c78d80391e42018c18793b11e3249dc78982bd2665008e00280112762506401c8f21092611c4792400580224ec400186f90e121bfc3a5800500463a5c7c98f6f00fa3dfc08682890e7a104c7a582e706ee0af408885c91f3a08347cf8679013904465ba8be9075a2eb2086c0230022001403e8f7f27623dbc7c980031d2e01a438486ff0e961d0c209820f073204447cf8679021a3d2c17382bd04ea2c7a086c003021a3a5a088c0031d2e03ec034830f057e095a03ec00303c63a5a011c00503ba00449d886f90dfe1d2c0118111078e07940b782890e7a104c17381e900fa460c372820d04861d142048a2084871d0c3a284911f1a47dc3678d46841b0c3c9a641e98e8a3e141068f4e80fb1c2437c8377078e07a403e87451ea6083620482bd172907a67c5807d8b9201f20f2c111078e008c0028011276201a438486ff0e8a05bc0f2820f073208341a88247048607a478342478e8a3c3c20483831921083e8d792cd23f9083618780690e121bfc1cc825a83d34f9c3ed41e58046104a0b7c111078e008c00280112762000c3a28e9502de104c0f284091a1107960018247231905be0018e951d3a1d2c752826123061b8414d411180224ec401184af038a001493b80030e963a4c7b58f7502de097c144841305ce10240888eb925f2038c9b78bad11ee126490c416f800a))) (q (q (ReplayFast.packedGroup 6 0x25c2039c05d00e515ae38b863c82e3020c0b8424b80c2092a152c085054905ce041817282ef020c0bb40998102026222cc06308b109460308250849b0184126424f80c2093a0a9c05f02a5054602f8150893b021c24e409b8102026a1b9c71b06e5156638c85588aaf1c642ab45558e321552154c0850551128e04384a28aa71c642a9456987ce45722b3c88710fd1596443885a8a7322443ef452191221eba28fc8850ff1133e44494048967204440344b190221fd2257c8110fc912b640887b68957215442944a190aa211a24fc855106d126e42a8828893321543da449390f221aa248c879104d119643c885c87b322741ec4463913a2192230c80f10c5117e42687fc88bb21cc3fd445190e61efa210c88b0f89107644c8748880f225c3a443ff912a1d221fec8830de90fde44086f487b321ec37a43d7878e071417d8400879f01841e743d5821e017c93143c981e6012492b43c380d24df21e0c5df23c10eee397873e8767023429c439d80d645e21c7c0ff230d0df604784aa815b022405640a9811202a21bdc72106f5095e034825686f3023c2564377811e12c21a9c7430d1d0976034825c84b301a412c425b80d2096a15cc08d05710ac604682b08567023415942b5811a0ad21a8c08d22d90ade04682b6864b1d141eb431f8e3e159a18ec7430d250566033815882bf019c0af416180ce058203fc06500fd029e04480a6814b022405240ab811202aa0aec06702b9056e033815a862b1c7c2b543118e3e159216ec71f0ad10b263a18690857f1d0c34a42a78e861a32151c72106f10a86390837c853b1c7439e429b8e8a0f6213dc74507a9049604581248303022c0c0417f811605fa0c2c08b030909e6035846084eb01ac2314273891e0012132c7212379098621691b4848f013c8d1424380d24582001c0031d4508b60018ea08423000c74f420f80063a72106c0031d3507960018e9883c3000c745418780063a020c1c0031d1105be0018e9682d307440a6c067246d052e31a803282931a643a8412f90f21f82088c06703a20562086c2f501da103418c40238702008a068d2930fa902f602691a2816b00c412040b1804200bc22f407d83a618640fc407b8c3207ea03bc06b08c901be0e985fe808f09ac9eb4045a5122022020c1030a6900fe426880c80470bfc03081c525e6008c90e4039870a48c2011c7cb110a202200ac5e917a900464078820800b000c38486ff0e961d1400281632436004420983991a6a005474e8f931f0a3c1c9f380650812324401193b11eea0a7c02382e905ce0124079925c80471c2437f800524360e6400884130e8a005478393e71f0a3e4c2048c9100be0bd40b18d351ec24d4c01c8f3b039e498476380e300463dd4037830d25ee3f0201cc01500223e149a98f6108261c2437f800524360e6478393e71f2610243a28c911246072402f82f502c634d407680231eea1e5c15d92850d6e03447e04023a43a0a7c8e24015800a058c38486ff24360e6469a808b0e8a00540e78187005a0084011803927623dbc33c8f9f061e097201cc005002a073c93080231d8248ec0d18ee3007e058c485805f00223dfc3a2808b030e00b40c480870e121bfc90d83990e961d0c7ad838504d200e47b782b9061a3e7c36f86d1064900e617980e3243a0b049cb4023802a00140e7923b034649840b187090dfe486c1cc8d350022104c3a5810d0ef6126424b8023276212bc17480390082011414492f90706011e3a28b8307ea2e02022c005243600442098015039e498491d81a302c61c2437f83991a6a1dec24c849700464ec42578039021a1d140458187003202c41c180b48083001490d8011082600540e792612476068c0b187090dfe0e6469a877b0932125c01193b1095e00e408680fb0e8a022c0c380210e9a1d2c2488383061e02d406d850509c500e63a593b105d2021c3a28eff1da63aac77e8409007e038c1608039172a0ffc0494023800a058c38486ff24360e6469a80110826005408681cf24c21d343a587a5029a02d200ac087000a058c38486ff24360e6469a80110826011403b825f002a242c79a8f7f00be06f40118f5b27620a242578f6f1e9619e415e8f9f045a4a12011c40f02c6242c0de805f010e34d43a2838505e632a46488499250a0aec14f87971edd005603b825f000a0044022808702c61c2437f921b073234d4209874b0ef6126424b801527620a2425782e7004601ec8fd80d500fa01047968f3108120e0c15e8b828083072402f84af02c61c2437f921b073234d4209804126ae011a03ec7451e663dac1c1814880f7072425781630e121bfc90d83991a6a104c084811700f6011c7968ed708120e0c1d940478392017c1c1804680f707247998f491dbe0e0c0b74023810e486c77b8eff0296103401c4015800a058c38486ff24360e6469a801108261dec24c807704be0114043808b0e861d1401187a5249e01f400a821f00f603540dc81d7022204bc0b480bd24a2011a05ec1b91e5e3b5c9f0810b24e9011e3a280ed081a486405e8c910f1e0a7c4428edd0f3a011a0b4c0050e9a1d2c9ab814d89c60e34272412f8ef61d1473a8f33278e3e2c205867b0b8a32441dd83c30eae45c2088d21b1dee3bfc076926880f7486c0b18d3500fa0794045874d0df21c243a2923b030e00b408b81b706f2) (ReplayFast.packedGroup 6 0x39a44b3829f0bd625d24b3c08d011642ec1c090c09177022c0448d35012e009c00b85b7027e2e0c30f86231176023c044802b002e3662487c0cd0196023c04687011a51238e2f28d091162349c68a890f11c6259c4c2890f07c23424471834f02d6346c65f899e9a37176434c91f11a35259e64880890116259c04b898502d6414c1c190588bcb349c2f288d69a831c641a78d408bcb39b42f288be9cdb1cbc14e45e58bca22c42b68e671922033406485fd07f639ae85683852209179646085e5118d39a684d8385217d399e065802904b9370e28d91ec9b33113426f4d93868210626acc5170876452a443c5b5110d345e2ec8d169a37023c044802b002e1a6468d4d4787f624ea6a0c3fb194534d6829838520a934c62208d2f87fa127c2a94d2b86721b92693c8b111960ea46934d29863a0afc34b86c89a4f197c327899911de348e19c84129a2f1a7468b4d1b889a13923f9c4650fe532ce044808d066632ca684c0890116342268cc129036933862eb85b110d5067e20e84ad033d2e0e044808b19c22e0a65fc29f197d345e04780890a52138a68ac08f000934262ed81f30365341614f8497222e429c1c590fc9a0318c414f84970d0520e625888388f3f0224013801701161e7c0d74ce199c20e2c83a9097032e414a01bc03700e53386044808b216e41dc0cb9054997f023404583d11e2e1dd2659c69f05d1329e14f83d10cfe200e249880299470f845974c9f87fe1dcc36b4b838112022c0c5c18b1705327629f8c9b8bce45d20c5c18b20fa064482e4b83970642e264bc09d083132562f385ce99274314867818d20d1324601380c902b1300e2b388a0973714fc5cbc82911252e464448552970741e40cb90588317062c0c6904297030c2c10b825896db0c1c109828704b12d0e02a80a8966b2d2c21e8b4296631acc3b8889f15d12cbe14f876c8437086c10e8710963f457c2d285e5108221443064b158c3217f257ecafd0c06182486c4afda29e181c86b4ae98e4e1d7256fc1d301b52b6628782749597085415847e18bb616c42a187e0958b18c42b54ac3a6da173a560c2bf0d320df255fc10301ea412a514c0570285042e085810f206d288e09191f892fb017ca25497b840e0b149d1497985e20c6406893a292ef006c92b46d38da60c822bfc57f12e7143413a48998a0e22624b8c30705160d024aec67f12b30a6413d49498942229442284930d5219f44a3c6eb0eb5250617080f7015124ee14f86a9223906b620a81ad0ea124e61ae827a9267178405181b6925314448ca4927a2ca1d6a491c3832145247e29e859d0aa9242e25588a491eb1c1415148db8bae1d42454c5d70621051e08b817e8283051c00c81408a43148442848a78926215244ec6970ea1226621691c0912f1c0c8ef4895843e4722227c6a1088f111c00e844e912321bc2578568911703e40544889893e101a443c72f23bd221624884c091070d5c1ed45d58bd61752440c35706f5205e051881690ff0d5c151487b8d4a1d6a340c88d08c61a0243cc733073121ce1ff887189261a0a435c543063d21961aa837a90c7118c3ee485d8e421d4242dc59b0c492156354868090a70c9437e8750909b07cc20a484b90a2182a424c5e70ba1211e3ef88378a7e20b6421882990661552413c4ad0839208611a8798903b118c44648198b5615542a981290872205e0db84e703ba145430948158dee1d42409c1f103d6036a408c13906f5203e25782ce901b0ccc20b480b911a0d2c98583d090130d5c13d480786661b823fec34b07a11fee10a82b28fdf021c04087ee8ff3021c04287e48feb04e415047f1865a104a3f7c51b09811fa6281852f01b51f9631886828fc304e418f47df8a7e174a3d9c083010e02040cc84c109221eca3edc06110324b1491292c7001609323ecd4612862109c10047d78fb2070c3eb47d98fb242640e590c68fb307240e281cd213507f608181fc8faf071c0e290ac8fab074c08188488ae7017c2bb8573102e054a3e7c2f5081a10023e5c2f5081a49ac01f84008f8f176c0db4111823a04423e2c6a109c91f0e1c192288f7f0a4c19f47bb82460d5c0bf46f5847608f41ac82a2854b0af410382a48c6f016437a414b8c6e052a3dbc5dd23e11ed6218842f0e211ebe04282fb249501c604282fb078e01c23d2c5d909b91e8e28091c08f3f050c2ef81b28f3b210c2e6479b8a1e47023ccc35523911e5e3f883728f2707640ac47918d320c723c7c01723411e3612f9256879f0e041e7417580ce05d23c5c6db0ea107f630d81fc8f1317743a84171878e07140b84785827e051c08c91c88f0703f48d047818ada056a3bdc69108991db63ba83ca8ed3143403b4767870a0f523b2c34b07951d7e2c480768eab140429947498062112a39ec71d0ea11cee2bb81528df3133c9234099a732026237ac56108991af60168240854b0bc497f82a48d6f00b408f82a30481135e07c84d701511aae212844c8d2b013492b4693820607e2348c42b08521c42171c2e30ea11a3e039922f07a91a3608185328cf7126c2034649809a4682323c15b07371ccc1cb4395872a1c141cd46458e720ed205ac01d0169024e04080928c7b01843c4442380c2108a2f8c04b2341172e04293a88b8f0bd49f4438785fe0e1a2bac063265115ce27a92b082db01ac0b6456f837a)) (q (ReplayFast.packedGroup 6 0xf4634186f10c620f4460f4903983e0f8c55848ff8b56167463248fd87d20f7455148fb98420f8c55a48f995720f8c612481d903a2152470c5512126181483f48df8b56282246ec5db1cdd23663a28e7e8f5f07143d74071838a01c235bc1150d6d00e6137803891a70bd474046d387c2329a078c0f10da5233e076925a8ae7072c2b9404785e6011a45ec0ff0be122ae1858e94910b11e4755482b88f23ada412c6a9129105de0e3817690471c7c65f480f83a62c523e1c1c90f8517562a085d48b970bec2e545c781da171a2bac2fd0ae91fe60eb8eec8fdf178474e47e381fa25c23d9c30f04b919ee1fc91e283fb074c0fe45d18e8a061401787432472035ca18800486a30c2c1a8419d8d3e1a5c34e819d018e02a400e8376833b1a5c34e9460824b067434b8125132224443fc8081010e021434d8919121915360298240895b109c16e41ed8c661a0a0cec12512221fe40438081010a07b4256819d11f6263a256c911024a07b425644c18c82233a256c71b010e021446784998c6621ca0f6c3eb033a1fe4043808103da3c3448241ed8ff2021c040869f1e1a26420cec99d0d3e2422092c9110932049448881ed0d36178c041808707d60674411883f0ba223fa0cec80f104a1a6c3fc80870102130c0ce844111f907b6488871b0cf624443fc81250102021c261819d03da22f20cec08701021fe42608515098610e440787ef12061a6c3a78083010a257c31683151152074c3ff8ef320b61a1482b4125922204940ce4499901e234a0cec7f90e36021c040819d0d3612b41ff8499110912b61f283eb11f1126628c87f883db1104464419d901e067448187f90e361d3c0418087010225fc4ab83e507fe101c24884a109821f7c28a896d12be18920cec80f0ff21fbc4118491107e07b434d819c83db1c6c4ab83e507fd0496488880f024a240c40787f90fde1244411883f0106021c0ce869b109225fa0cec1ed07d606720f6c083010e212447f419d8e360ffa0ccc70504f50496488880f0ff21d3c041808701021f8c31286270a2a077408181ed03e6130441584ad0a9a126409288e107da0672092c08701021fe428a84c1105612bc25684b50e9e020c042869b01560494094819911be23641f58229059d0496041808701020c7c18a812522f6416a2a6c4b5122215340a087b30d3602ac46e812d115523760438081010a40fc34290488f6723844da87b28fc7203c4af84990fc62322412c91b12091f8e2cd87f90e36021c0408441098620942488565106615642a9854f06e20ffa24cc7f90e9e020c0438081010a25b434d88fd12d20fac11482cf0fc6126424d84c10a2a18a40ee81f3033a23724afc5b70cc219a44c9491b8d36263a481c7f9010e0204042898b0d36240c4c3891987d623ee11482cf1e161f8a407c80f0ff2021c040886d09361464260486f83e62e0a3fcc7f90e36257c350869d0d3224144c8898f07d62074407c087010a21523fcc081010a198448c88fb0d3a1a644ce890d0ff208a41f5880f10dd23ee48c8081010a259447d869704520fac4b182cf10c61fe248cc69f0d42259248ac35d072d244604380811e12246c34b869d1232244448a8f0d8ff221b4785c49b087a130a784c9150c9a233a560cac106a53c1e1ab83249e0b0a1c9d2426381f202aa086c2bd0219092e1028263049539ce1048e729e0711045624f018bae0c7a77fca4d0882297277ec6610cae19a472b4eada38e11e47564efb9bee11046e44ef9840a0bfc1254ef7842a08f21d9c21707653bd617f838108453bce0d181249de303ec03f4eed8a1217ea775c6990c6a129c153433f867e1a7c1a24101820207dc0ff833f068a09ce2ed82728d87084c12e46c18d8203643614ee380aa029276fc04f23413b761f28edb869245c2745c64b1d153b5e2f081b69dab177416e4ed388ce40c2767c53f0aa5223e44786129d9b185c2fb4ecb8c3a1d42764c1bd01da25f2763c4850916450a435c5df10d53b162e185c10bba150c16e4ec388ce3f9a755c4711d5515be1c5856e9d830a7c8b14ebd8d5e0fe45744eb988ea120480e4eb7890a12348a24eb5841218f2758c2f925bd09ce34f8750841f09cc1074ead891612348a94eab88d6407a752c72122ed3a8e17f94009d4349c49144e9f8e4a1d6a74ec6a10146139a74dc53d0aa53a66128923302a53a5e398829c9d2b085c5c0833105651f3e0df87ce9d270ae4748c35d06493a361028e8b86020932744d1bb23813a1e06380c50d953a160df840b24853a062048281064139fe0529177015105de2e481769cfb070c08781529cf703d40d280a49cf3152473bc4350e2139d608c801b06b204f2739c2f904a139c60fa852b0c5139be0d987c7022e47e2734c50b0d0e10d41bc4e6790262e0a6ccc3ff092619f269ac8050942173a693c4931089346e50089b1025a295a68ac9d9012e2692684c7450ea132fe2a187330e212e0e2ed86289293179c4a486ef0dda19f44cfd2230eb525262f3894911e1153e377854f0ad526661f784c492eb126c42f44c5812e0ffc24884c492cf1ccc2c748f18bce1732477c6a101460ba2471c5e51966238c478865d1331238e336865711dd22ee044808d065a22be11a82e48bcb22cc45885e511c622bc68488ad1cce221c6848c91019a032404588c102d622ec8ef890f0bfe) (ReplayFast.packedGroup 6 0x2b947408837114f315c62c865f18a120de37d88a7106e2ae432f8ab0906f1bec41b88ab10aa21b42508aaf904e1f7a455c65f18d120de638853f10aa21a4436883309421f7c2e681930bd6155441b8c64914f31bc55b8c810a7e18c4341886910da20cc25087df0b9a064c2f5855518c620de2cd858e86cf2bb438d8eef155e1c6c41b88a707da2c2c5828b0915f2215439286310a7e21a41b38566906f20dc4558f17104a2bea78ec8691e3720cc1b6855495f7197c57d4f17904a2c0a455c71b07da04b47688873112616ac414c6ef105120de41b88ab161d20de38d83ed025a3b4448485ab106e38d2777ceef1bf237ec32f8dec9ddf29fc7778f1716323c6632f8b0c9e2f1c6c1f6812d1e2216ac5cd8f158cbe38ca788cdf51c813bbe71f8ae31cca20b6427853f0b5620b2576cae515da27fc7778f110cbe20946344f138fbe064c2aa4f11904a31c2777cc6f1902322e777884e95cb323463f865f191523864708ae4904f058c19241a1904e0682786d1db0aad3c2e2d48837906e213a784c43f025a14fc44485569beb45cc427499f955237d46ef872703da179c4cf4ef3868e0c9258ac5eb162932fe39386af0eb52bb66268c57104a313a557ceb707da2abc57648ab8e3618c4484868307da21b44558b0096ab166c8f34aeb95d637e259fc3e918592c7e38e87450ea217645664b1787ca3ada58ac45322b12bae3578df295c72c5c0968df886e31c6c68d837112112b3614e87410e5e16ea557caeb104a2bca554c6a90d6637d24cec433005e1c743a2872f0b3239e41ae815893271aa43598c868087010c292896d8a161b72482c3ab16c122ae250884f8a7e23c21e9c5eb07a5211e2a587108b7314fc2dc87de8f5b31b463b8c8d0a7e16ac47885b9a3b6154a2a8c5eb1c190b561d68e40831f016c2264043808615440c79431084e0b543a284e71dda1e2a2a8c0431e1a214a290c39f199d0f4e1fc9140833717ac7354043a86200bc00e8145084e184c3a291cb0532123c25a82bb02c60f4c0c080c303aa073c29082d505a60cc478789930b721c6c0cd84c90f16495c4558043136a346c4848ae107ca213c4b6419b8e360a643d6819b12da2b320cdc7ad0e3600bc00e8145053215441f2890903362d541d78e4a83370f940cd89048aa32b842a8884713391eb6017801d028a1eb457e47b1875a359a3d6c98f0f5a23840cd8cb08f5b2b946c38d8d1afa2cfc2f3812d044a421a0cdc551025a077c3d8819b20f618ec3d645b9884e10d421991cb091e16e49b549938e7a063e264818f0db9180e6b389091ac514860b186130e8a3c2455485210e363c3c14c848f0c222abc1f289090c06145458a89931c4e392c58287df0a7e16b4096882c93270f942d48992955f184438d8f0f0532123c570884f1ac625b4484484f8b52211c573866315c5211e38d83ed025a24244238d788c231cf426486e48a432aa40b186130e8a3c3ca18802f003a0514213848f0c061454264873d155e14846ee8af11bca37ec0ef85e7109216bc308883f109d14865578cb1131e16a429088e0955f2b946c38d8d1ace35f409685e7087e422a554cf0f286200bc0c081cf03aa0f4c0b18427086a10cc309874523960a642478f0b0c06132439e85b9997e3bcc2dc871115522ae43318ab095530fa458f89090e6631a46398c0f0bce077c1fc90d08b7332fc37b85990b722c7c5578ab1155216a421f8fa6963f0fa44848c6918e6320c62f81df163d2c961d88b249de73bcc6144f0b9e1e50c4213848f18aa31b455a8c3518ee1f7c42088511e153c3e29487d89e17077c7858f0d8992180a785c4e70a2a469a784c4cd0c051eb63d6883f0fbe0eb471b4ef3985a30c43ef8eef8c6221c6438884490a71d144294eed8dfa0c92773c5251dcb142c3704b5d87562d724e9c3af13a53b8674e8df09db30fd469f4e8192123a04340476d95ae0d2c3b64ed19212207472e4eb7921220746f74eab9212207470c4e9d875a358a302c3ad0c093a566cd8e83873e340a740c6a9190139fe0a78c609cdf124c451875c95fb2bf46b3480b8e36202c68f4cbf8e2a1c6462c4c238d5e2ba2453c90907fe229c7244ae198460fb41f28ae099633944653c3ad1b0d308e6118e4b184b0eb46c14c238e362422569c3df07da2b4a60ec3a319d130662cf8a62969728c42298a38962b0eb46f84afd875a37ea56ec3df07da2b5a259cab707c6308a1e8c41d07fe12cc24983d0959b24245a583af1be12a662b2898a933b2b9c1d78a9893271484482499187ca24224c7c3ed07ca2b924c5c43f1589261e1d489f092ff0e8c1d789be92e330c41f48ab092db25b41f683e515b925b655483e9185125a638b890892cb2ad41f48c348f6304b40cd87b10ab1066e0ef819a8a4304b42904963874632b2309c333082514860ef86130a42066a4afc21706160ae2021cea71da2017c02145a58746333a0e6ca5f0b4a2942049c6310d0621a42b2843f0ad5010e7778ee11dca3b647738e83039a010c17f84f901be024a48ccc1d18e62abc48c8c7692930f7c1f68acc923731445548c1918aa246638b863107c621ca488ca09121b27d41d389f0921318c44394905875a2c42470c3ad1631067e38c83ed025a067a302c3a31961180e0c786e08aa3166c30286030c122bf42a890808c0b23848a5860521a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ae3188d988cdf19bc32c8b5a92cb1acc58a49638bd617324a4c7290bd64bba256c08f006604f425649139afa457c6b94903931e2592453c5e91c010fde00c801d0302035ca1840438086178405183f7114e240c8fc81b51452050c176801b060a0ae2481c02d005e0ae406c9430914f035406b8ac68ffb3c447284757875a0ebc59b474787a230ba259c3ad07a2361a1fbc0430532123c3a383bd07ee229c3fe84b30e363adc3ab83e50cbe358a3abc71b1bde26446b444b38ffa229c1fb87470532123c3ab84b310aa123c1d689028eaf1c6c3ab891307ca197c6bc4933875a258a48dc7e512330eb46bc49138e3635fc4c88e348ffb229c1fb82ab0146009414c848f0ffa244c48c891b104a197c6f1491b8532267c6f349199bbe197c6ed4913814600943fe80a3091e244c25987e510aa0f4472449138cd2198c71a48a787ee1d1c38d82ab0e8a028c2f080250532123c4538913162e1cf46b549138e8a1784247873d0ffa37f46f088251bd1240e3f28d8e91fb14f42b348fb8e3638dc4c88d80914f0fdc14c87450bc21cf424788a709661a0c31888551cb9229e3a285e10e7a38dc429c6611c850fde3a3881d106e0aac1fb86691bf10fde05180250ffa123c42983d114fd009601283f690a738cc32f8e3e8df7152401946038ab2154c1b7854e877b010c3a382ab0532123c37d8603077a214c45388fb1d3a1c6c14c863112121a0c1f28493114623f43b68d6091fb179c74f86b31ac923ee1de848f09661f9447cc3ad146d229e1de85e10e8a1cf438d848f114e37c44c88d6a914f1d1424784b30fca178439e8a8a90a70aac1de885307ca28ca429c71b0532123c4848a70877b1bec19983bd1dce0094a18460380860aac37d85e10e8a1cf43a38299091e29d44298dfb12d60ef430183e51acd180e38d83ad0c05214e37d80a30bc2123c29f88531e1e14a425287ef0c4a10e42cd8553089a20bc02c883f036a058c3ef48538bc21d1439e80a3091e20741e88989077a32c240ec5e10e8a1cf454a48198c1a15540ee812912651d1e3a28299091e1d1c5028819103a214c25988a690a71a0c3188855190120766348c710cbe31ba40cc5e10e7912ce29f80a30bc2123c434886d106612843ef8163036a04a42ab84390fde13fc25948178e560fe43ae47fd8bc2023c0f98e7103662e0c0bd928c8e8f0ab41558299091e281437d874718a231344898631077a1a0c614886d0926128445187fd0eda313a3fec5e7109219ec0b18e9318111d1e3a3876d8a521b723a3c5e10e8a1cf4051848f0e8e1d941e889fe8ecb320c6458c7a8e8f17843a2873d18d231c43278c6a8df71d142f0808f0a1650c401284270fde14b406d875102f63bb2259d431036a00bc00e814287ef034ca1843bf98da0efc62a43d18a7e17844278843108220cc4288818877f32342f08c770f5a16ac427882d087221040948851102d0ef62f0808f0666201c773852d10a605ec06d434b887e1eb2021d1cb0532123c021834b07a20ef44a483ed07be2b441df863115a90efe29f83df07da1d1c341886910da12842e6884f0bd62b4c56786fb0b6a2b6c39285671e360d242cd896715750ef63b684b30eca0f443a38ae30532123c48d89030a7e18c4341886d092612843ef87fd15460ef41df83f70d5220943928f9f123223e4402c5d90e791ff6247876505320f4448186310d0621b425087df10d220cc29f819310091db63b288fd07a22b8c14c848f1236240c318868310da12843ef87fd02d61db455247fd982e1db642788070a5224623b2cc1b07c62ab21e8cadd11f50d2e0218299091e0f44576834b0eca1c6c484881d1bde2c3c5778d3c8ecb1c6c14c848f0eaf242440e8e348697010c1e88299091e1d943fe8af10a7e2b5c1a5871b161a1db4446883f0b9a1d5c8b8862f16251ff614c848f0ff916d62da880b8e5e163a3fec7fd0e36347c7848d3a900b10fc2ab47fd82d61ff440284a10fbe202a3b2c04307a20a646968aff1bba04b4719834b0e36224c44691d526160dcc3b2822507ea2d443f88d7c95df05ac3ef91dd0ff92bb657186df0dba0c1427f8ac695cb127c42f4ae38a160c3456343d180860a64247891b0e32223441f8ae312120f4460f8c6902d62ac2571cc2118da2ad40b587de958f0ae40189430956f14fc2d5884f1e36210a557cb3f155922ae1d68d7c906f0eb451d48298e161c042c7471387f23042363c1030a6d024e29f886910da20cc2508f1280872c7c02182ab2396123c363809286cf0fb41f28ae681270a641b385d9055a0aac3a286fb0ea21c4c37e86f7106e22ac55780931d6e0fb457a865f15dd024e37b8713012620a440e85ad15f614fc78e885490530fb40968ab706e321cc414889281271bdc3898ed107da2c0c588853f10aa1aa44348fc9106617ac57b858f0b3615541b88092955f0a645578ac71d6e0fb45794ac785322b8c5878b010e4a18c429f868310d221b42b384a106921f7c56381631d252b8e1f6812d12122adc71a853f0aaa20d424981ed1ca91b1e28586c6956f166c2d0858f1d552abe58d83ed1da122ae52d86fb11562adc78c83ed1e2a2abc4464ab79c822c6429f83ed025a224c4468833107e15542e6859b0bd6163c71148ab9c7e2b8c732853f115615544178aaf907e2aba455c59b0b42163c710483786ce) (q (ReplayFast.packedGroup 6 0x223441f884f18ee20149b44191831208fc1bb802f28c2035c27f850b100e2c3c0498903003a05140c08427091e06440968abb06620aac24c861108824234845875921111846660839f1aad12665ae8d8c86e338cc4168e4683231c646368c4718fe14fc2208893111a0ffc419883f0922155c3ef81910985067e14c8ad6832b0ce43084093812606240ca823f0932029c1b883ed025a1c642478aa3112647540cf890904520a64553419f891e2a8c38c83ed111a118c57b889323aa04b43a2891b0e7a126c2648c0906920dcc1d08ae10d4a1a0414c82c5133e067a570c6e106722d6a551c3ed025a1c642478aa312d61a941f68719112620cc57984c90db90dc60c48371014f023c2ec80a71a12036406b86fd23ae09ec0c0802d05650dc61f6812d0e32123c1b88893111a4754419846307462be455786a50d0219f414c86ef127215542d58ce8955f1d1436e86df099213fc195878b28621bf401884b1856609ea1b8c12d0cc60dc224cc4990312065411f809307da04b438c8745091e12c42ec85290c4a166c4028aaf12d6224c35285651066347c5ac4aaf8e322e6c71b44b187da04b438c848f155e25ac35984b1091e2fb47858be2955f1c64247888d08c62bdc7188f0b1c892a8e5f08f0b17d525c65f4884f17e5246e38c8e4b1bea38da258c229087e12c224cc093091e198c24c86a5123524ce07a80a492370fb438c893316721a0224cc093032a198c24786dd0a5224cc59c871907da22342318737025a0624570882d12350dc65f0882d17d50656a30837701b200c401781950566035c0c48b0e832b0ddc01794610a1613fc06b809307da04b40c487192396123c4038b0f053225a40ca8abb066225c44ce849906e2167c70a497192d224164828d90832b123c1f6818928c213fc285880706ee00bc06b8b0f053225a455d8331075e0eb459d41938e5e1c42053d431003a17647878e710149024e0c4848f032a029c11f819312e20fbc0498af716f525c638c848f12d61a9436e84c91681064e0538189047e346c0c94495998612520c9cb03014f0624047946106ee036406b84ff0a1600bc00e8181028a029c40391d6814f0624a3080c706ee00740538427005e035c38c848f032625c41bb802f28c2035c2478b0f05322a8a0cac663155d024e1f78b7510da024c250859b032a2c862ec8b5095af058c1a383da955f06245578ad7047e2c8468dc3ef16f12c865578ad716071c642478b0295af0624a30837701b2035c27f850b006200bc40382b3161d2abe3318ad6832b2dd44278b768327064c14c8b0e832706243f2896910da2abc1f484a10fbe309c0c9819508824112587c18105352c0e449888d106620fc0c48c690a7e213c63985d90a5218942cd8d1b0aa92b5e0c48971091e2b4638c888d08c62bdc63e4ab385321f92555c3ed15ad16861f6812d0b422c0a553c37312f70d1c13d44b1825a12c4562422b95a2217a04cc4410e3225ac1ff89090d7211942488f03098612fc115897b01ca0262552c3390dc5126e1ae89390e620ecc1cb42cb888221a4436856509363c0c16584c2855b1a7458782ad154a35845598af710d221b4419849b16420a7439787410b362aaa552c2ad154a2c3a156c7190d3a2a9c1f782ac961f1c6463e8b0f15612a9669d8aa51ac30fbc4c44d3b87ce2622696c5e90eb52c863298b210882130c327809715712c8634e8d231641347e114886299874ee43724c8b870615ea62bc0d503ed2e4638c8b9098431c6460fc3ff08ca262a60dcb1f1271218e3188ac50872139c36e86e501221a94189867d10c60b4260bce971cb530461d18a1a95e704b45798b5898132bdc6794b59887e15642d486dd0a522fca42dc52910b51c4e3898c3496832bcc5a04b518a5218925a0c6b319112cfe19d832901b52ce614c8938963f0ecc48a4975898625d42b54ad7812e2b5a58dc39f19812c5e1cf8cf49627145435286dc962324e42d24b0f87de2bea586c05301592c261a483c495eb1c1414e498988821c6420388931212126c2b284c3058a3c0a3cbc12d07da1c644c4848f16062bd43cb4ad78e32110456b4b05886639da581c719178a2fdc6028441080e127c2ac85570b3614ec29e880b17b1259e3cb8097080e126c1d184c3088224e467a47979b8224e43cb45a1825a0fb438c8bc517ee110420383a3093e2e3c2ac85570b36168429d896717b12bd604b8af496032bdc6004afd9b922bee1ff849315ed2be6114873986e61bcc39c855495ef18cc359867c95eb101c24d843b09852bce38e8d0895e3166c3a04aef8aca3c0a3cbcbc5198208a41a4879695db08a47814add96fa0fbc56e4ae389fe25b256ec71915b92a8e4848aa295bb2df463f8c470882025c56bc4070936130a569c053014d134662c84d11ad51fce3f9837290c3087c11282e706622d02258c85f10c212c424f8ad306e52b561d78b38833306642c74ad38de6155a568c49f0ab10ab66218c450d6625aa155c2ad05563a4a567cafd18a92b1e6ad839f19852aee27f8ee495472a8c63f488991121562556c53d172d2aae5538aab08823a6a551c6810d6631f24c4c42d0a0e0de2268c39f19a10fde1d58b58847f010c4c484d105d20bac198827b05360d8c1fb823e9313010c4c4499f82c60a6a4c8d1d9109d263e2f392ee93131d143a886fd04f5) (ReplayFast.packedGroup 6 0x24e416383bd0a7e0ff44b8884f07d626246de43bd9b6a0fdc5f442c78c621c6439282c70a7e133442d83eb13120b2e8b8834919750b1e41683eb13120e8c65c4191903221ea049c3bd1272024c0c88c7b18922dfc63887650bce11044c482c321d906460c884b3099a3104220898905961f9416182c720c112ce33286e306722c8a0c8cb77099a2dd2049cc83154a1d1a021c04303221d1435240438086064438e8093091e12cc30188d90ead180e38c8b0715fe2ad439c8a9e8967010c0c8871d239634243f7946106ee031c06b84ff15760074213833124ae0664259843f0c0617ac2f3899d1c1d180e8a5914708e6408a259ce471b82179c6ac44058a2e452a155cc7f0ca232120ccce330ca238e20c8c0430556066454a81ed032220dc502419980860aac54a8a05080a066419889d2880b07b4a30850b100e20da1a5cc6d1c822bfc43788aa8557010c155848f06d20d2c20282d51ca1101620284998cc6391a202c725109e179c2d584a110822294428875b1626182a1a5c34b18fd0da638c8be518da38cc7208e2b07d608a439285ab0932101c1ff849f08ca0da4301854f0c7245c21dfc43f17210b5638c8405180a0fac78842ab80860aac0cc833305a90aaea3084ff0a16201c15542d5891e010c04988e1077e028c16a84b310390aae24782ab05aa32c41558719109e1284202840707ca366a16ac2d51af90aae6368c35191a0aac63b48e191c22ad247fc4411721010e47f80428323029c0c848ff8e8a1d5c47f84c90e7923fe24a86dc91b31d148bb487d977a2f0c3cbc53f0e3218cc3938af70f2e21a23f7c5e1047d0f6671383d91c61067e6d78db71b7e179c393819f113e1a02308cc73188631a463e85e70a2e1acc8ad40a783da21bc05341ed89fe18420c8c96d28c1010e02181910eae1764294862912da50c43ec801d01ea236473d8eec831f2ae45bf8c8318922e0c69d81f31871010e0c887570a52010c11f87ef0146109c0c782ea833f18cc29f87191082219c43e87df033e07b2477cd771c520f9457d48df914a1a023a9cc2f16ee1d4c63a4861985a2dd4635875387ce2bea340c6b30e4e1d6a1ecc6b30876145c8a643d18a7e2e420c8c0930e32123c0c883d110c221ec31886810a7e0ff442785cd0fbe25c40b183eb1d2225ac4468cf10ea60d241ec43fd8c6221142508493080e1f941f5829912722e4c1a4872b07f91a0638c8be907d61a0243dcbfb07d6246a430c48f0cc6206242dc3a3171120b61d18b8690331c6440c840517d60fac446883f0fbe058c7488c1c90331c645f083eb111a118c3fecaf71c610f4638c848f07a2320c6388c7b0eca18c429f884f0532210c49c8c150e561e5e4bd856687a31d5c33183d0899b14fc31887250e32213c42188450ace124c1a389590fc90f46392848f156231a4639884f0bce0f4425084cd114a21ec36e475795c651823a3cb270752303a39cc3eb1be9101638c84048d0325ac3598e3c87ef0fac4c443bd86e20ef4618866318710ef629f8719077a0fdc42782ab09422dfc261c3e7080d0fde5bb8d3b18810aae38c884f0bce128445282ab080d0ef65bc8c4318e60f9c64d437198d230b461f8d3b16e906460c88333157651840ccc23f008623ba0c8c093033206441b884c3161636241de88ef06620fda261c48f047e010c05188ef05d60cc410f89050986213c54c8842898736041d58b5286e30dc411f804311de0cc41d68ad486e3123c11f8043014623bc1e883310ead064615d83b9091e518427f850b03220dc46c48e4b013236f21b8c2bb0e320dc4261884f1086211425085650926101c3f283e50532356c4308f02898736d404c8d8086e31c646c88e371b8a0f9464e419185760ee41b884c30a7e30941d68d530b5a0642261cdad1aee389c04cc3e501310dc638c8371080b2adc6fa437192320eb433286e306622cda0ccc48f033208fc1b88c7118f614fc42785e710862104419885111be20621b8c48f047e010c05188ef06620dc41e88b250e8d0dc661683b1164506668e5848f28c20ddc27f850b08660dc46418c4918e231ec29f876503220a642cd819911fd0dc64ff85ab080a1a04261853f109e179c0c884a106e2309a261c66509851a0638c888d107e199442784c38dc60cc45914405986231a4568884f0bce12841b8c8a5055710148f741918882154c41a84650922124c78184c30fca087c048829905d5024e0c880930556062438c848f0d0204b41f683710e6e126c3cb80a70e721ff41148893111a475441f8373069233b44278ce28ffb123c41647398e72391a3cbd46106ee1e5c06c803105651ce6719848f1e150dc634083ed025a062438c91cb091e0dc4053946106ee168406c80310566259c3cb43718e320dc43fe84998e321264114889323aa20cc39c437186e2396a340c1890e32123c6368b7d15ba0fbc053888d18ee20fc42746118a525182155c1890126240c0c88745055618445719431006200bc00e8241028a2b8ca1884270e6e04b48e5848f0d4a1a0442d89098e3208a444990852106475441983730de611a42aa485b825a20b65f28f0b17dd1a063408d8c8d4b2b8c40294608d03305c58b4611825a1c642478837180a396c7208aab0a7e224c7888dcb106639442aa85d910b512665f2882d17dd0aae0c489030e32123c6368c7f15ba))) (q (ReplayFast.packedGroup 6 0x31f41a58c5e8a4330bc606852118e91e5e1fc814e8b43360c7228ce90a430fe41b844998b66202a1fec65119d50d2e2f4812a858f010c38f8745011e009416385d703da18a4124946106ee0364018802f003a10cc21385a109590b1e290848f058e31c463d85e702563222163c043058e0d2c34f871f06cf177c684434b855a518428584ff058e067438d8377005e035c290848f161e0a641b3896911f6371472584990bce0ff2163c2ad0a42010c1a583770866109c2ef82dd28c2036406b80c7011e123c16387650bbe007405481ff0366058c38d86a5111a20fc1ff8493112618c457e8b010452063c379916714f11d968eb8757834610521a5c2ad06951d1e67383f91b011ce62f3867a8d4b0f941f58bb8858f38dc72582c71cad18e607b80a48c2317ac2f38e128a431484308864f140518462908a008c0730cc1f38b7a8b6b2ddc1f38c2e8a43010c290824906ee00c4a3080d909fe142c0ce82b312720e8c1d78aa5137d16961d683a31419168616e81a30ea21a7c8eb45218cc623e2266c22916391326379818e897b2eb46bd83eb15f512ce1ae882289332c3c14c887287fb1bbc8ba434b86ee00c4a3080d9056600bc06b8b0e855b010c124c71f0d3a1774684423f890e120423a9142832b224c0c7d1d50aca0dcc2b5843902520b72053c05b00ae0b72021c2490d3a010c0c78c550e8a029c38e88d9047e0ab424d8195199e0e845a642ad9ace2b8ca188433086a0ab2053c043031e092434e8c550e3637742478dfb06962f3c1f583fd014e379420384a11092058c74885a487fb010c0c78ace8697010c0c78dfb0086063c62a86130f610926021818f1b3e0d2c5e78c5506ee109c21a8433003a00c4a3080d91bda090411483fd1bf60aac6678df304ba0e7c6b383f7169a10f412443fd831e010c1a58c5506ee00c4a3080d905662c421a5c043031e0ddc21a843328c2142c27f8c550d3e201c6b383ad1bf60ab61558520831f0ab40c787450d3a1cf4264834b0db90fde19c82908493092487143718d662bdc9118ae8855b518406c818f06ee00c415682b315ea09ea156c50b09fe1a7c36e42ab8e3a1d141ae87310e2105160a28c4c831f063c155869d055a0d2e2859431005e1b2c06a830d04f60a6c37e88d903010ab634e8613155d0aae0c78043091e51841bb80d909fe142c018819d05660ab41a58df1033a2f4c1f5871b05550d2e49c82ad0746332c3278ccc85fb12f483142c78bce04aa156cc590cc631420a2cc4f0bce05120cec69f100d06462a08edc831f010c51781910086063c1f2819d0e36123c155c96b033f1acc6fb419d875a063a0c8c0431dc2063e0218c51008631643278c52828b314c095caf724461a02092c3491a6102667288e2322be3902049c53f0a7a3822021d1cb00861a7c092819d0d3a51841bb80d901ae13a427f850b006200bc00e8433084e09041598093028a16d40a1815b013206440c7843f025608a44f5412ba106439487690e920c2427c87590ef02560bf407281cb0aee25f20c7ce331b82385c729843b031d06466368c7f190a318421f818f8bd6114c8a340998086024c0c7869d06ee0074017946109fe1d3c312859b0d3e036401882b301ae0674047848f03220dc41f58143161e06d40b180990e32101c44684a108c61f7c3fe4191891e010c3a7869f033a1a74a3080d901ae13fc1bb802f003a00c4049818f0c4a166c159808f03220dc404c419197c21e5c5fa418f8d3a51841bb84ff0d3e036401882b3091e1a7434f8191058e21bc156414580861a74a3084ff0e9e024c34f8377006200741208427005e06748e5848f031e2814543819f028a26d415583eb12110aae2d08a9e833f18942cd8a870e3206241a58143036a058c2dc87df088212845e283eb080d063e0c780430e9e1a7c0ce869d0126518427f86250b3603641bb803105660074219802f01ae472c24782ab033e026638c83b9161e06240a181b502c602641f583f7080e12843ef8a4481331c6404c87df0b721284220840707ca2e9a04cc09917790aae0c780430e9e1a7c0ce869d0126518427f80d906ee00c4159801d005e035c38c808f091e279c1f5840709420aac1b8c86f06d306048eb42ab961e050c0da81630fbe246471b418f891e472c021869f0d3a51841bb80d900620acc27f874f012618940ce8433005e035c0c7819f90de24e40c0815907b61c142cc85be831f2804318801d005e1c645878371031214fc0c781430e4a06d413d8163068e47643ef409380861a7c34e946106ee00c400e8241084e13fc8e5848f01260aac0cf836908820f643288bfc87b308a4874847121d50ef61f2917286d31c645e28dbb0e7236ca0cfc7191c662fdc39c8e468127010c34e837728c2142c049869f01b200c4159842709fe123c1b48719033e18c424d83bd07ee0f6429f8797171a2fb41a4872b13210f663288be2877b0ef43288db0877b1e5c38c887d0e7236e204cc3f701322eb20cfc19f07b214fc3cb8bf51c8a0fac21d85a917210da60c886110dc60ce416a87970cce2ca216ac65118d50b1e5ba879716f5064638c88610f2e30cc5bd8c7d1a763112049c0430d3a1a7c247809306d2064416a84991ca1064663f87ad0882311a049c48f00861a7c0ce869d28c213fc2858377084e0074018824101b20acc04987190322) (q (ReplayFast.packedGroup 6 0x1e7c1b182d505370a6c8eb83b3060a031406a81ff0366153457b476184ba0a3a389c5e70bd2298225ec5e709790b5619283570f3e0d742fa87450bc20ef443d82d50536475c182830d018a036429b871310fa0fe45b58af918250b5619283570e2e226c43d87450bc20ef450386a90ec2227c43382d515e52be63548317224921f661b851d10f92bde9af828f0755101620287fc903b39bc57943ab903a0e7c1d589be95e718c433f4aef87ca0fac5d8489b9cfe21cc44d4ae98d664b2a571c43f1d9d2b8621f83d095bb145426f4ad781f606da56acd7907ce2f82248c53f0e32173c42184a11066101c248859d13c20f9c51844918a7e1242568c43d158a08a45d64acf87d6277255dcd55097e3632559caef11250fde5598c350b5210fc1fb83d0956712fc51645b9892e110476785b9106a058c2498ab307b52ae6348844a91df31a462d8c3f11de2ade220891291f30f9447c4ab58f6a01da558c71908823c0c42f8465093e0ffc2a9853d0ea52abe0d881b300a2050a555c0c70bf92a9e06b8532954b0f9c4f143a987522832551c12102b92a7e14c880895330c5c1f38c9e948b15243884a1589fe51824dac16312b916ae29f83570b5626d4421895d13a7058c78349b5906612462488554933b17ac4c8c83f0b9d25ee2d18a508ea735b41f38bd4892304a41514145828a31dc6278c67092e1c643a9414593fa124462a8497028912462d4849092db10ec28b85a9236e3b3a4b4ccc707422d224b3ccb907422d12481c43b17211ce66ee8d670e72333a46fc4a111bd1eb666487ad0a7e337a47dc6a90e561d6a425c43b239d20c661d8b7111f630a23f7c2150fdd124629f843b0a2e124476784971062240c42544bf8a7e125c2d484918876145c2a984bf092220d24b2c1b1036a03d4054417d92720ecc748817d02f624541ca873302b5258e29f916692bb14fc64a46a58d4a30e41f38b7e924f2a0c2d48a5e9223202c488491b81921012489c53d1721073648985a90399244e48d85ad1225246e6e885a71bd1246604583249227167c70949099d2205ec482c15b0729240e2f38c6c91f70f9c43048f996de0f9c61348ef96ea0f9c61648e196e60f9c61548ab86ae229e09c82a290fb1aa48ad887b8bd2179c62d487396fa0f9c61a4861892e0f4a42dc08b011a0a6a3cfc0bf019207fc3cf485582fa0c92427c5a714c520de5f493a717b920b604580890369207650683a1138520660ff81b29017202c20185a5073e287a405c5a5147d174e446883f274e174c6a784971ae5201e446883f274e174c534849714851ff60d881b501ea07fa3f2c7e514291fbe18282b28fcb0e7c51a47df87ca1f7a3d6ccdf19761d96446883f22cd0de621383788dd70e8c50a4677892e2092302c6330d6625722eac6ed0cfe173c290c299133d105e0f78416897b17a46b644b3873e337a256c5430b660c4224cc50f00ed101606a91d687b30e7c66343d3911a20fc1ff8493109223c40b186ef0d060b5614c829a858f21541638299133e0b521b4c54112c50b561fc8cdf0baa3352163c6a90cfa1bac3ae42ad92721ccc58f419d8e36224c1ff91d5025e0dcc16780911a31066621383768133223439386af0bd2249a021c6690cc63962012c08f00861c7c01280990bae07b4124834b0c5251841bb80d9006200bc00e8433084e12b416e81a323ad02660c88a05055a0ddc21a84330062518428584ff239606440218745091e1c6c16a869f033a0da41e9809909321cf42ef890303320f648b9915e8133518428584ff033a1c6c1bb8435091e366c1f2888d107e02641638e8287a703647158d871ca212641558e0f1c9a33b412e83d286d30ab4a30850b09fe0b540ce8191194e518428584ff033a0ddc21a81910086123c1b483e514750da60ce871b111a0eb441f8913058e181217ed14b22aa11b481842d58e360ab41bb842708660074018946109fe031c8e581910086123c054824105aa0da417e849903320f648af84a107fa101a1ecce170ca2386a1b4ce2b1ca22fbc72384990452383c72685eb08a643ca17ece41180a396c6e5822907b2179c17e90f685ab0ab41bb946101b200bc06b8043011e0b541b4837728c203642138433011e177c3b282dc87fb0fac4f543f787ca0fac5da43bd8d3a1cf21a5c69f1a110b560c88836858f1d14259419180860b1c0c885d70b6e07b4312419180860924a3084ff0a1606443a786dc8323010c163824928c2031c1bb801d0866109c8d0803109fe142c38f8d090d3e090406c843523960aac12e8499091e06441fb834b077a1eb416a85e70256101462243bd877a0ff425e85e70a422f0c202c43d0809148611490f308f23fda25ec667169d0ff638b86b3025625ac2f385e907d62f521dec6510cce2d5a1a5c34b0e360ef43d8812b1c6236fc5fa8e1507d619da1dece0b1c8a25947134191a8c203641bb8031056610cc047848f23ae09ec0b18347077a1c5c0c8852105aa179c424812b0942180c20341918c6206441fe84bd07ca0fac5d944bd8e2e2234449883f031e21241148be287fb1c5c359812b12d6179c1f284bc832318c438b88ef07fa1cac3f28d85032238323f2c7170d660dc44b583f90fbf0fac5d745a187d608a40ca43bd8696168438d87b1025638c46c583bd10911ec62f388a68f5b194463a434b98e6) (ReplayFast.packedGroup 6 0x126c1b5836286db300c47d43638e8a17841de82ab02560fac36089ed0bce1aa487c836d212a04dc1208363042a09ea155c49b05560dae1b582c393260b542f3875b113e219c57982c313ad0aae2f3812b07d627b435486c121f20db484a8a2900ae1af2095c5e709360b544c9875b113e210414e8705064a058c9d389fa802b038c3a2829b002a0f0433082ab07ee04ac1f589e282572dd461f8c6b0d0204ac359889f114a216443384ab0ca62bcc59182c325422b140ee84b70c1d0fde2f083bc878331b41f58be486ef23ec4f042ab98de0fac5f34015802a0fac43d429b81c605161ab8f070eae0a8a071c29b01c605141bb82ab14e20f042f38a4907ee31fc38d8771113e19ec74b8cf487ef179c24b886102561c6c63e43c186ee29c41e08a4907ee1c6452b43f790c22a1a155cd8d1aaa35e4430871b05550dde5778ad505560f9c5bc8bc117ee0f0425f8bcc855730c41e08abb1ac5051614d80e30bea05141fb8a7105561ec41bb84050e3631fc24b86771f7a064464044058ee2218444f867b15ed0dde6d38c430e521c6c97783f9093632f2155c29b01c617d41fb8a7106ae1ec452484050e320aac4538dec85571ba424b812b11e23ef42508377086610d445282ab0cf633ca202c29b01c605141fb8a71143629221fbcd8d1aaa35e424b87b10256362a0a2c0e3128e28da071c29b0e2e10140a280e307ee10743b8889f095e21842f3872f12da1cfc74b8738895f12bc6238e97163512be4ef87170bce0ffc232877110a21cbc1dd84af04522b148ef859b08fa182a257c717146620c220ec4af11f10fde14d8405028a038c38b841d07ee218451d43f787760fdc6a6441d853610140a28acf083a179c61a84970256180a20ecba707d6309a071c71701c610742f384af10c21dc444f867b0ba63a5c66c45d38e2e223441f915f05b2126c3178cfa895f179c1f283e710e6125c0958b7a883b038c38b88f90ee2227c2f3867b0dce18c41e982d91d2e32da16cc88d107e1ca49d3880705b1038e2f385d301c62ed424b812b1765038e2f38717031223844308771083a223461a89571ae62554428889f095e20fc1148729029e1d6c8af889b060613dc14c82cd059e038c25c8e85234d238638b83eb10e6238431884970e5215048af8843108a159c249834712b21a0a2e9c7171aae2e9c6a78c270c621ca42a083eb0ba645c4403c1631de505164f1829b080a201c0a28c6d073e3a5c6714145853610144cf8807136a0eec38b83e707fe11945298f03045205124dacc3f073e3a5c65c499f880a0a6c4cf88078e2e30b46a88d7d175a0fac1ff846515a1101638b829b080a26d440383c10bce2a4c54c849710c204ac1f389e8953325b452d4a9393be29041f38a338a7e16a41df4a2d892e2622403c7170bce201c50d83e713d6125c09589e89437179c3b88861113e19ec24d8a1a900f290c4ef854107ce274c40349b59cda26d2509c129043e0dea4dac405133f1c5c389899f0936284a4cfc3f90e562a949774405947628cc14d83570c6228b424b899f06ae246451785df027210140b18849108a124c54f8682933f16a42dc489b933e4e9a373c49b198112f624b89de85371d142f083bd11362a244da889b14e20a6c63f871b15de1b9a14dc89b136a0a6c54989e714e21aa439783e7097a1cfc52b4a939af230c42f3871b15de1dc444f8cbf1b1526d644d829b078228dc5388a57150e1aa425e894787ce279a25ec5e70e321dc425e889f128d226e2f08745077a198454985e10e8a0ef414d866114ee226c51e89b513da18c42f3871707ce130c3b883d3097a128444f867912ba19ec0b18325068e0d740ce8c12936b1d142f083bd13da179c38b87450bc20ef41f3877107fe227c232868114ba12b421c8ac50452321a44dc5e10e8a0ef433089ed0e8a17841de829b07820d5c3308a770e2e226c26184a10a42297244dc7450bc20ef43308a3c90fb1c5c3b8888d113e20fc23185d48dcf179c3b8889f197e2a322eac5e70c621aa42ea875a8a4326d419244bd911a20fc231895d0a4219fa248c48f062e0f9c38b841d095e0b44048856907fe1194562867908722b7454c429b8536058c3a285e1077a12443d884bd1b1e38d470c93a70942229433d849b19ed12f6248829b02c61ec443e8a71113612f437386e90b9e1284452867b0eb61aa457bc49b19e921f63d88d7110fa35e24f0c9e10936334a4f0c7290eb61aa424d8ce28f3f024421c848f15b91bb61f5879e89230a6c0b187450bc20ef424886ed13da226e00a89e313c21ca49d384a1114a19ec3ad86a909362e3a376c01517562edc43e8bac89231c5c14d81630e8a17841de849107ce1dc4446889f107e12f4376867b14ee4e9c24d8cda8ddb179c2f48e06897b0f9c446883f0ee2227c389867b097a4e9c2e786ed0eb61aa424d8cd8897b0f9c3b8889f14c22bdc53a44918e8a17841de8a3d097a1c5c2488771111a227c41f8af910fa173c6b986ed11352be66b68d7d15ef1ca444dc6a90eb512463a285e1077a28f425e83eb1466124443e88e089230d5c25e8a3310fa124415181391ab921f639493a7094222943ad86a914751e7e8b993a68a9b1ca43958cd6802b179c00a42d58e521cac605419d8452067214dc2d5064a0d742f0835714021e7c1b1829a85ab0c941ab835d0bc2)))) (q (q (ReplayFast.packedGroup 6 0x179c14d832502c6092411483eb1126101c250836b0b9d09266028b930c6225642f382cb180e09245e3849710e2212214dc32502c625646468631182a179c165836d191e21b412484a11892125c4244195901628220a7c2d50446177c00a83690e2e053c49c8e910766058c48a87030bce0a6c1bb84a1106e173c11483eb0dde1bcc0ca4377914a101c1f58c050d02300214dc5e7191a319464488df274d053e16a82230bbe00541b48717064a058c1bb829b1c4633745ee863106921cac11483eb1126053c8b843778bce31949d3884504f6124c14c836d991a305431886830596125c1b68c8e8537150414d436d849231221b5c6ef09910da6453866304450d9e6ba83e717b90d8e6c083e717d10d36118823700650b3e19281a30545088e00a8a8b002a0d345f982cf18f608a41f58e511842088a1a6c2cf002a088c38b834d16fe301431883670dfa0d745c98be90a7e0d8c4218869114225c42ea8497180e04ac5e34367802a30145f4832502c6257442284930c0a30021b1c3490e56159a1a6c223059e0d341ae86fd068e00541b3836315290d9e00a8717191a3054318872b18e214fc2f38567108621a445085cd0baa125c647812b18910d3611182cf002a1c5c1a68c8d1c820fac446883f0a410d361a6836384521c5c1f58c1e869b0054638832502c6257442284930c0a3222167c2cf031d0b6634e84e6859f0b641ab8855059d0b6600a8a95002a088c1ab872105aa179c132821f064a058c4ae8843094215944528f03143e23ec527812b152d0b5600a8a78845711041158f02859f24e41d98c1b0e662422165c6a911f6488c33f42c7802a2a2a161c441033a284c2ac42ab89ba123c431429b8e2e0a6c3188c050dda390214dc29b07d620dc1128b928537224c20382c309424e9c67342258586210a111c01514bd067638b8ab2831f0054541412b8d3a2362012cae515890056012801514f50096012801514fd0096736802481c71c5c248896a804b18c438b80150936009411180e3025606745eb8cd518ba3694114872b0692125c4499171131214ec6e885df031d067631887170e5215042f5917505963102095c12b17ae0fac62e412b893618c438b85eb13fe15041f58bbf1712125c161879c81c718c438b8c6717be37fc66f822504521ca41a4819d0bbe0a6c8b84025802a038c24d85e10e8a0ef4111812b05560ee40c484030c621c5c4469165004a335462e8e110e560d2435488fb22e217144b54025911a20fc8b287290a8217ac4a49171004a1d6c2e7834d06921ae43d442ab8c62319c5ef8dff19be08a4394819d86921c5c4499171033a0a6e29e8dd8825718c438b822505360fac5eb8b8902562fc214dcc790c9a31d2112cc6707d62f7a111c14501c7126c00a871704460aac071863105360b1c112888d073e20fc65d8cd5092e0da2163cc67181a31741fc894881c7005411185e10936038a155c7df0b69038e3a283bd01c508ee318889f1146216429c88670ee62b14168867d0f3e1b5a095c7290a8217ac09540e38c621c5c14d80e316ee2f7c5eb823b1711038e38b83e701c6130c44684a122ca118c16386a90922205c1148c0c853735dc6b78c2f195608ee39485410fbe3b6a112c4b318cd088e1ab88a7002a279411187310475088e00a8225146a1c5c26183e7094229bc4e9888d22ca1eb411189630cf617ac6d2422384463742112c357114e1d142f083bd002a28d424d8f07044a058c5ef8bcb17122f5c5f886a9102e14fc2f58ac2847716ec8ef4225802a17843a283bd146a17841f383570e2e130c1ff888d0942124c8b282252392087c24882c6844b33bc7168e11044717ac33d40e399de0e7c63c4025981a23ec63c40159cda005407180250536280438d82231c660b5470b422389360054012829b14021c6c2a687b114e21d141e9877110c2227c3ad86a90cea0b646d383f71c31009600a80e3044617d4012419d86921c5c161814f8a76063a012c14f0bbe009453a8a690e2e223441f93a722be226c0b182d905321bc40ce89ea804b1c5c3a28631004a21f443083d305b229ac1fb8a42804b298438b83ff025e11943b8889f06ca126c3a287290bd21d6c1bb8a7707ee009469189670476089456290f5097619e416789e2844b0894266414f85561c5c24d8771107a227c0a78a6905ab223441f93a71136058c046881f23ad053e7028ce31bba1ca42f4814f0b3a14f464542ab8e2e126c3a286310ee2227c15583f705aa179c43083d30d020b646d442d58e2e0ffc23282d517aa373c5768da285ab348c4b389690882167448942ab8e2e1dc444f88930c62126c155887d07a60b646ea8cdb0a7e2c22155c6310e2e126c1558e070c9a380a155c5e906ee377c1558ce485870d24396856685570d2439688fc844700543a2829b10f6088c1fb8a050e2e1dc444f82ab0d0231aa155c7170c6221841e982d91879088e24d82d50e2e1dc4446889f107e1d6c50287170c621aa46378c630a820b64478412b86920db200ace6d002a0a6c50083eb13cd005607185f5002a0a6c1b1836b02560fac11180250556089469189ba8557179c691823b097a43d2111c71d0d460d9c155412b893604ac1618d23137a088c4eb412b8bce04ac0128d23047643d424b89f686c70a6c1b1836b87fa28121b1c015053617d43a285e1077a) (q (ReplayFast.packedGroup 6 0x25d40948090833b1bf4095835d06ae1c5c35284d105863a54318819d0a7e0b2c5848b92833b2fa40ce8db485871a9416142cb845200942208ac6824b027c57a8124858731246468b7f145a31c2092c35d06ae0d1c11282c3077e30140928e408587198464742258e2e2f4c6fd8c5919a237f46f083eb0c620f1435487170ee225ac44f85c511f5027e04f80d3152a0b2c04f822501a60b0c2dc8bc7087e009410f822923923122161c2cb044a027c0698015058607cc48c85db0e8a260c1bb83c10a4e0c940bd91d287831a8c42e83c086ef027c11280d3002a0b2c4c182c303e624642ed874510de0ddc2f9829b10ba474c35143c197d236d463883eb033b08a40ce42c3858616e45e384af1ab50d8e351875085871c5c1b18be91b6a224c0ce883304520b0c63842cb813e034c52f4225813e034c16582251bf630147208125191908961658225002a06441bb8529077f214c21f8661004a0e266038229191d0dde00a81f310aa176c43785e3155e058c53c853f0839064600a83770a5206421bbc96f002a07cc48c886f0be60a6c8e9819085971c8409582cb06cf198473242cb844a1c840958191002a1c8409588530a7e176c3a2885d03e60b2c26c8ed70252155441a8465087e225456242cb8a7e005443785e3064a058c20e422594be08946028d9b095e3902112ca5f044a1a743a28ea505961a945704025804a3b3a165cbe918e208a421f8ac510ae118c3028e3c844b297c11282ab8cc2301a112c22507ce2b8442942258cc236720c8c6611bf9034e4438014813f027c06980e3032208941658717055616e42028c0485572f1c6d584b31ab508961b183d283231c5c6eb8bd31ad60f9c0c78de0824b0fac57040d381a6038e426801481a7034c192816301c6296c21f8ecf105e20fc09284bd17b104962a085eb0b9d038e6be8e0517ca10d46ee40d381a6038c09281910b72353c47c8ae083233574625839f1d2e3312092c32502c615042f5841d093617ac2a08717024a173c25088a50cf6130c5c24125844a30a2071c0e31b9e2f546d18c5b04522ac2071c63101c63a5c29e87290e2e04941e08edd19720f9447f41258e2e354465481251859038e6af8c4d1d2e0f62069c32502c6126c06980e314a216e46a784af1775038e38b85eb0a8210742a085eb0b9e12844528a2f0cf60ff45c240d38e2e034c6e78bd51ada1d4c6d184c3093e0b0a069ca530a7a038c0698bbc81c70efc6a880d3912a2ac204fc919002a176c1c480e303e60644294869d0c520a6c2ff80d30a12138c00a85290d3a176c0f986290536027c8d6429b82f6246a0c8ca9510a606443308e248477264444641918e520a6c3548a9681c72a5448c80150e8a038c34e8ea503221d1434e8ea50d4a14a404f82ab0596176c1b38c651bae2f74114823a86cf1a941558717031d0aae2ed8983064a05ec0d291ad0c5108ee34e871717220ffc21c84650555038e38b80150bb60ddc11d82cb01c6367460384b31c49038e35480e30e520a6a071cbdd1aea0d9c071423b9b022fa472186a9047631c4114827b05322244579423b9c121ca45f483631b02215400a85db04761d1c1d9c32504f605ec1d9890484771aa418b875d112a08ea071c0e30c762e421bbc0150bb6375c5e98d6b1bfa1ca41f38de10bd60ddc10f8229239231620c8c69d0a5246ac0c885090fb10e263a280150bb60ef442a8493095612ec0b1838914b614fc21f8553105e20fc2e785eb0cc238821c4c0150926176c3a283bd071112fe2ff85230c5912ee00a81f30bb63c1c55743898c62126c38b84b70a7e0a743918661087e154c6978651105e387467e9165107617ac2bd838923c512de3308a5c8957124c2558717097614fc1928163097a12dc5ec44bd8a7e10fc1e8855307ce20bc4ce8d728977359c5e784b31ba512de2f5841c89571d1400a85db077a124c2558661053a1c8c25b8bdb15d20a6a25bc43f07a20f9c3288d9489670f9c0c744af87ce2b82255c745002a176c1de87170cc22f440c78dd4853717ac255875b02c6227c14d83da89571ca42f5854115861d6a249c745002a176c1de86610ca238ea248c0c70bfd10d629e83bf87ce0efa219c53d077d089638b8d4d1ace32946ae91670c62089220ec5cf108620cc57144059bf6366c6e583e711fd0ff62e784a1098628ba1e9ce09156e36d21e0c8ef18990b2e29f85411bad0926295852301b5088e2ef831e829f349c8b34015802a29ec00a8223029e0d741ab82c68447088c15683c10447088c0a78015058d088e4538249055a053c00a8223058f285c1d18a00849321541248015029e088c3d8871514e228041d18b8b19ae0fac1654223802a053c53885ab14ad024604881b6829f0b1c00ac14f04460f4c00a835d18210056111801515290f4e0a7822306ae28121b4c22907d61fcc56242238cc600544f780150e2e053c1a383570c62088c3878a090bbe16820c7c5eb0595053e1e982ad031e053c375836887a7063c1b4814f0dd60f0649c83b310aa24220c7c14f031d0dde354831704761d6a165c541080e128416543698cc60da21b6c44305b90da60a7801506d231ea1b5c05b089600c411e4369914e088a16ac6f30b9d0b2e41385ce85370a644338af2829f198c0a7424992720ecc484414f86d2005411182d5029e0ab42a185df0e2e) (ReplayFast.packedGroup 6 0x1e92336c9a713720e9c4d2466b85760ee41584665861a0ae232fc50104e9040e31281030c4d196e32d910b0c7e444232dc6430c824542327c66d0cb6193c5af865516b5193e327865f16c5196e32d86650cd63952336c66d16c219845b4466d8cda199c72e47b181b600a412b45d180761742256c2e309591eb638f88da8f5300b409e479f8056112a3cec21b05611e4e215844a8ba309dc03941838ba2060a3c4c0c301ae14d21bcc4ff06f11dce1a783cc8ecb081c15e89788ebb06f498b92288d4b0e14352475b81fe01fa3abc87b13fd1d4e10b830b04ad1d1e3fe81d1036118f61b781971345050e0258142801b0034009863c8e7f1a7c173473b822a057239cc05b04811cb657a91c88e5704e48f54725843e1e62389c70f0e0a164a0cac19513dd1bc63a186990e791bb638291c88dd7090c14846e980b614ea15ac08d0616036a10ec2b50562087415346e783961cea24dc0ff0c2e126a369c33104811ae634e87888d4b0e0c880468387060e048524559825a1562340c69f06661b7a078c2f701e1011e1c28046824b028c092467d8e2e479233bc1bf0f95138618487be89bf13843a784de8ceb0e0477c464785ea49ac3b788d28c6301648e6813e8c2308d48e4460f86b60a8a306c103268d182e11a82648c0b077c30646038bce478a2c7c08b0112163a2f9c089011e1392261c82b0986408225bc1550b2a13442c9435f86be12da2f1c7030e0a049a079c0f3015117568d181b68ba707cc95043bf877e448c20790ce8b9f1c34380839887831c941e045cd83e61f1a2e2c3f51415107619c841d03de4a822dcc1cf23f116d60db81b3022e28a2202c611080a38ba2d5c549086d033e04591f9019e00ca2d2c733148916866518e2287530ea44e1449783463c1a166c29f05990dc624b83708b3b3a1c371458f817e032440c453b811e14ea2bdc5030bf915a618282b08acf18cc35986d28acb030c5534553842a0ada2a6c1d5023a056229dc427006514e606c82b08a4750d4002452185ba135e38782a28923030c24844d18a1a47020bcc1790362074409344cd878e2702264c6470729130e235902689571e8c3cd86e2883b1b9425586de83d707ac20e446388c619fa25fc4250941124e2498b2b165912f62d7884e897735ac1fa8d20896f1ccc42344b3863a1afc15844af826200ca250c35906b600ca1afc35f0941034e03480d2895b015426b44ab8a0a14ca250c3610065126e281853289270fe41fd8b32886b0c3c12c441d9a260fec65a44058bd238221fec5330dc10f4e6a486b31a890f164fe85eb13f50efe204840b21990e263898a6f0bd6298a1aec5a912f50a6e51f8a1f074a2752112c3a7076226fa0f5c3f907ea32820c8c191034b0a1414082711ff506461d589bc82fb176c39e41458232046c38841258bc21f12038c20900e1038e1fa8c2281a7019c1ca409182fa198c00a85db0122166c07181f30c5a14a40d2812501a60d9a092c0150bb602442cd80e303e6189c0d2862d0a52178c092814501a606441a386fd044a236442984d90a7e06cc3e38163025210fc78685ce83230c940c8816310a614fc2e7843f108615943308389158905160a280e2834b00542ed859b03e6189c14d84be81c702442cd80150bb6038c1ae81eb0d3a14a431681a50c4907ae33180e30cc22a5c5aa8090825f0ffc09789590ad104de0f58a5a825704dc8d540e38122166c00a85db01c61a74294812b0c5a189437e81a5864a069427181378fb212948d940e381c60efc4558136877f038c04885ad096d0ece2d385ad14a106562d685a71791038e071819515e202420f5c59f14d1038e04880e301a60f62071c59b03d60054071852306ae176c192862702f617fa167ca5f0b3e29b20f5c357059d038e00a85db0c5a0d5c00a85db03d60f4c1bd80e301b217fc31240e38ff62022048c0e301210dde8588fe108e642ba0ceca1f07422752092c745002a176c38f875103e618b426a84d905360c440d985430249063e2ca87930b1d02463318090826f16944864091833a0ecc048870506ba0dda048c0910e3e00541e2812b0766176c3a2818f19c2150c09b8311077e1ccc55c43bf833a1d14048871f078a0054095818f19c204dc2ed83b30a860c440ca872f1571063e048871f002a0f1409583b3033a1c5c1fe83bf0d4a06541e98f01064a058c0c743bf802a0ecc1e28091077e0f4c1fec0150bb6189c316829b0a4e17fa1f2c5db0ea10f161e283d98cc22a5a092c5db097e04921e9c1a306490f161d98369002a176c3a2873d0d460ecc0488325078a338425681a309aa18b21e2c0150122176c3a2873d07661a8c192812502f617fc291862d03460efe44b8f00831f0d740c7853b14f21d9452743b3877e0d7442a8091002a16c41d943c18e521c9c70f418f9c82063c71143bf812200542db819d03290dde8ef8194824b176c09281a30c4d0da638291de8597109413c42c3852a1924148419d91560242092c31509aa1892048c6630121027e1a691c88123005404f83470dfa0d5c1ae8af5024a04ac0ce81f301220b0c1658d0307424a845b342cb83e61c5c31882cb0a7e10fc0128d2f04521cac5c942cb99ce0e849508b5285871c5c6248c8d182a31c422086310a7e1cac6974091802a07cc2ed8bd31bf6368462c82290c62378424b843d06d2))) (q (ReplayFast.packedGroup 6 0x11cc82341118bf211fc82240f1861e143c36240d1870640d203ec247208a238403e825f01f609f434a903a80fb0e3c03e81e3208101f607d801f071e01f40789051048e410c36881111de210240684111a08a140446d40d1871e0a2481d904305ea074400f80fb00ca036c15a8255207e044415e8207206e0c6c06885ca81e30c3c0ba407d871e410c00f80fb206a0c6482781d300fa143482692fb208203c41c184090c8903c61c7806501f6074c00f80db061e414497d90412086147c3f587f724e2074c0e48383081203c40a8904b0ada186c2fe4319a08640d418c84618eb2414218cc38f08c21e8422f831910e210d218cc38f20860a2c820838308120c64322904c88c30e3c821801f01f60194187850f01b6073c81b838311750e3e1c78461208e468c00e879a88c3091c433438f848e41141c7848120990e3e828838f208a40f43208ef104be03ec05e903b0c763a34235847d0fa2411c82584610a02188c33885330e6e3b121c7d0450d9a1b3c8258481209a188c1c788e091cf41443cd88e5803a4682471c86d20952386235904691bf11f482248db88fa412a358c48523821094822431983920bd420488db1f9a03a401c827f207a4a6401f876f08020c6419083b905761b341a8903f010a1d8c27486b120a20c3c36448db81f601f48d0904f003a1d643cd9050917739f42b691a3114f007424c400f8392017c1c5800b258e4c4c992800f04a1002e004800b1d3122961778307207a410c104838b114709449198e7c914314dc825489b837e410a44bc1592069225681c886d157d224601c903c911b19cc15c48838f9a46fc1c2815090fb019407e80da90f711cc23b904b0c2e413217dc08505f64b1a17cc2f305f24104a12903e80fb091c82286190afe411c75480fb00fa21ec233904a90f7126c8cd83f71d8906ee0dc81bd037640d481b8581023a056a33ac675208521ce2338edf208921c64bb80c710df00c48e0486d88e6119c7e68247208921a62398fcc90cf11ac822486387aa40da430c0851d69131e0dc81c1037a413c81a85030c2e16042fe4379898e0de242cc4c72089011e023903490af500481a48558b12214e3ac904e90a33ba42cc484f909e40842399148909f119c236902e8b5f249c2d685ae908f015c09f48459456287c421c3e1069e2cba41ac69f066220d241fced91b2120f641e8cad07f6342a41ec3f907ea326241bc5830afa1c42416c25b0d860a5a3eec58d0e211ebe2058b3c8da73bec72b433586620cd403f4683884e113232dc27d050a3fd22e2c6831cd513162e28a0c88c710f426242cd88fa454a0b3c339052d025609c85df1059007e00f86631195007e00f802b004e005c0148e88811b1c5c4b5406d8d4245da00fc01f1d2e20f44cd401f82ce20ec00f89450ca2250a00fc01f02ce0fc404a806d059a256c046895287e320ec45d85e4859b059c00f809500da100c166883d011b032c064883b00520974066808f011a022c1498463046a211414e872f121e17fc365865b106e45042e4884312010b3606581670052097400f809500da266c49683f105260b3411a8907053e265c487829c88c71ebc1fd8924859b023423c911483370b3414f84630fb9059e04a801f11ae3a5c0b3819b01963a5c03680170052097414a82930da620fa3d7c3f50f5d21168618643217920fe74b883f0cae24c41cf891c907f20fc48b419b90b624dc06580c9019a00a46488925053a0fec397825d0bfe253c0cd8950907f0e7c49647b188f23b1a0b3ce97107d007e04a801f02cd058676586e4803f3a5c422808d01160a74382872f07b60a1406480cd0bfe009c0b080cb003e02fc3d888e911ca239c47688eb07e2066a422ce9710b6238a0b3c095050a23ca0b2c16502ce4922421c93f053e260241bc8370c8218fc87d4837a23e190c87f478f8c8640aa04ac78f012920be47a829c8f1f02fc3c7463ba07618ec8224095812a20bc74b899a905f02543288e971329025641b8843012a190c14e899a812b032c014825d019a02340458ff91fd6025436486cb10921c347fe882f07b60f1c49b87af87f2248204ac0cb00520974047900309e602247e9808b1fd602347fc8063108e401c31f899705921a6c34c890712c2211404b80950f5e3ff2422c08b1fd60324013810f02b23f72421c7010e0a032c014825d011a022c1ed8843109221144974849819a032c047808d1a5121164cb894b0c860fec7fe48439922032c014825d019a023433986cb108621144238643125a0fec4a248479ff219e48034845a01219e480d4843819600a412e808f20263f94801865b071624b2417c85b105d20fe42d87f10bc920ee046808b110520de41b883b107b19444ca483b853a03340658029121e1cc4365825d2056190480048379336032c0148e9704ba24b48008381202120d611a82e69063181c0e081e6875b28dc1d68a0082eb143c0ba482f996617921d7c3af139d16be2d78a5487b30f645454827941208a454546f18bba1bc240fc1cf28ad205e38b91b8859b0f84166474980361d22405c05101590d7e1af80329013075c1924807838606ec0e3909c8ffb017402f80631fc51fce0e181bb1fb503ce3a781b28093012407947df80a6222a3e5c523084e00123e2cce10bae16c402c83108af33a6c29e85788f7f177c16e47a58a52) (q (ReplayFast.packedGroup 6 0x20c02682bb24d64b1c91292c5049615b442a90470c961164009820a8497214c031903d00c2047481b8083009a071415d926b244a00bc3b490470c960e0477a824b04da09bc81d9041060702747e642bb823e047427e84fb09ee413c82390490b0e098212cc3250571018e8218021004e008c03180dd01d6036c82585050a06115a031c02d04b20cac8238063023a40dc1819043038a047c0908ea91d4e0e4c388837f0106013415d905107aa412c276926b007e1004205842190da40e2200c1c5009a00b41eb8401207e0ee4344866487ab047481b830306fe410c1959047005a096415d905102aa008401380230c1a141481c80db081604142088b4a8577097c03181c5010601340108027005a008c27d926b007e1dbc238904b0682036c55f810520724104467840b0f9e0aec1eb83b9056240fa1a0d04b0a06214a195c30320860554017849900ee4144286885285f7128c1dc888c809b0bec177802d04b20134820831b85ea410a026c02300990c0e016825c809b0a2c7e6804d05ff122c82542fba07a0be617f904284cf0c0482880230a0a0be2117c50b0d0e50c2113c3010aee192c451421b83924c6c02f80eb05f640fc3bb8009099e0bfc17a903d2082086c110c48b1f99086e1458b80840700ec5b6903a83b3122482641b98a1e008c184801f10f90596237904682a30c249a3410b8a0603fc0a8904d0c2e14dc088904700fa40e40328023003e036c08590510c7e059482092fb06560ca481e904304e21eba0b2c10b0a0603fc0a8904d0c2e14dc24d869d06261b7a085c0650a0603fc011801f01b60544826861700fa40e40dd8111208e0c3c186903d207e17f408586431d6215b42c08883206905460888475208d0446268801d22fe1094822904b0afe11ec826410d82ca18b2085c26704da40ec04e904081df4894739402380463f34085904701ae030c8d0801d2381008e011904b0216411c06b8110801f003c82140eb81d603bc0ec410b8046412c43480232096030c4394023821a40f413880230406410410d8fcd021a40f404e86752075008e086903d0372035c3e691bf004640d40858385209e05442b682268047043481e904305fe075481b821b1f9a080c820809d207608143e693830f92108403e90390372030c06a838d23420e0420580230c76006c01a8401207e19ac1174203821a086c7e6822104060c4c148422181861922085c10b2085080e101821b8c3619520f1c21b057105963a786e4821b04340dc83d524e20594820828b1f9a1a3c02e83412086413c3be931b08a2088481c80e70816079c18d81e30c0240d482581d5206e020c17886d920a20c0c27e92c685e3035c061853684430744068822082cb0594074c0ed01d2076681c807d1f9905960b28409208505961ea927103720bc43f587ed263611441a08fcd00fa40e40f381d902ca411a0ecc60100fa40e418981b901ae030c82184110216413c303845f20961b3429b410b83b2075c81a810b0f85117e03184f9116e191a0b2c16501ae0354437825c85e30594418845f2076090c81f82f127f9117e10987b305ee414222bc461209d0f5608681b90eee1ee43f383411f9a01f414590392082103c07681e70c0220c4086828b208201f481c83d508ab171c82143d581ae030c36686d511410bde17b869486830434418834120820a1c81d803b07a90d060b280d501d21744361903a82cb05947e68485208a122c23c834120950f5603980eb090a11e482583b5a08a0d068c49046844307440e7886320690596086837f106201f41458165206a104403e90392082103c0dc82210ada05443d0845f076a196451c422180fa40e4820840f01ae088481b81d70822413c51882278aee09d4823422180fa40e420780ed021e0f543ae87a10c02117c1da86450e6e17048264165821a0a24432837f00fa40e41459041081e03b481d88310372035c7548ea703aa10441c8839302ae410c81b81af116a27d451889a7156a22dc51c82f5208e115c22a92850cee08841138164821b0434101c7591f99043646984cd03a240e4073805d03b2413c0ea9037208620c40dc80c301aa01cc3bb877d0efe4c6c3e984510ede236c12b87530406084c81f903b021a0bec2e5904109fa13bc15d834120a21b6482548db899a074481c81d9209e410c41881b902ae272420585e903cd234e06a803b207622ee1098258899b1d6481a831b099921c6246904c899b1b1481c9043039e40dc4188219042e133481f48318d9e097c3acc0c300fd1b3e1428fcc8d8b035412c468f83b2074c81a831b207113361ed84cc8ce31ddc93887c2871f0e0c821431b9f9a0a148218383063641447e680e703720e3c81d803b0d1e01cc81b877703ae49c482781510ada15dc56c9046871f0c6c1c790508cab11e4823431b9f9a039c18d903703ae10d64299042871f0e3c1bf8fcd01ce07741099043037210d45b6825f2082104494c840d14721dbc22f83b50caa234a18dd043060619c482384fb063519c68218303063613c4338904a8d2b1b4419046719f9a186e242918920890e3e0ee90431e0a4104208840d0706283218dc10f010606e41c1929c86070c0c8214319890a411213ed2571f99013600f82ef02da411c026820788f23f32026c0fd0516495c027804d0c7640ec145827d139d078e075883082eb) (ReplayFast.packedGroup 6 0x4c81a804d021225f4043846d209245ec82240458042009c01180dd01d6036c281904a8017002c81e80b1208e008401380232086018c02280dd01d603a4825904102a20c1c828863f0389011682180b1208e0424009903500c6072c2bb804d2626049c230400b82ee011482080b1208e05c4828864b01a2004c81a81cb0aee013408481c500164c4a068c0b1208e004c81a8109060a40fc821838b01a21b9a0b8c171024f00bc0428087207e049c8244171808a4104184826f002640d40e580b1208e15dc03dc04d021225f2022c013206a072c05890470aee013408480e900f63f3403e903902e241444be802d010a021c81f9049008a1a2c332417181d2004c81a81cb0162411c2bb804d0c9609b400640458162411c009903502120ee4821838b0dce01143e7407b81d201ea093c50b0d1650c203dc013206a01340e58038801b1f6c006845880e3410c03d9041024e40f40099035071601c203dc17120a2049c81e8013206a070c026802700460c24137807b10fa00e47e6407b82e2414405890470a0a092a038c20901d205c48288127207a004c81a81c3010602c4823805f009a00840138023044e4eec1c3807b24aa51942b68577207e413c038822f8922036a113c0b1208e004c81a8021004e008c27484ed01b6412c07f8abf1f9a15bc81c420981d205c48288127207a004c0b185e3206a02c4823802301b20c34821903f071601ec27c84ed209e412c2ff933f0a964cc20b8c127207a004c81a8171208203a4117417184b203640589047024e40f43258013206a008c182903f20860824452838b044e15b42b88171209e41340758ecd209509660589047024e40f43258013206a09641c281c484b3004c81a8127207a08be1c281718162411c27d8170838b02c48238013206a042401080270046037407580db2096140c27f904f0ae64122093c0b1208e004c81a81090042009c0168023024e037407580e92096410418392fb02a221dc12e84ff20a2413c1bf90490c7e15ca093c163024e004c81a81c506160c1c81f904320820e0c03d41c58106004c81a81c3009a017c0b181270ed646fc0589047021200b4011825d06fe11c498986e7209615b42b8904f209a140c76641278162411c0098021004e00b401184e909f613e4828904f061e097406d8361024e152c2484171802640d40e18083009a042494e407b8162411c00990350106070c084804d262615c48268577209e017c935803f277649540b883c707ae062433b840300f640e2058c0b100c6410a0bbc013070a40d2090c013206a009c011810520864bec1c5903c823b0e1481e40b1816214348278013206a13a40e58501209603ac084804d0a0e4124043929c81a348cc739406381a2004e0268109005e3aa4753811d023e048481b808300c60714009905106120c341879041208640fc81e80e9078e018412c90470642413c117904902ee13d4926425980c6004c828830920820c3c81e826920860c3481f83cf00c6004c828830f207a018408e903720860c3481f83c704120c2482080e9038a0364041804d005e1f2499292e1258e0aa4279867304b1004e13e87c900c6004c8208307207a410c182903f0576411c1c0857484fb047481b8063002641048218305207e0f1c183903d04120364026802f25c20aa4339867904b350c4824401380260aec823401380263f3413f805d023a40dc82180e9038a020c02684fb24d61dbc20480e905ed004e08e903700c6004c81e9043061640fc1e3811f07b6031400c878d208601f481c840d01d20c4c3b2903b05121044599401380c6031400c801304be09ac13e401381d2096482784fd00250bee49e904a80270714030811d206e020c02692c7258a49ac91280230576411c3258e8b0846004c1bf84590ada057a15dc06301b202c212cc02f057613c427d904b04b2411a15dc0e92086071408e90370106018c06c802f0ebe411c3258ef4838b047481b81c5208509662c4839c849711c4825406380c6410a105c477209901c62748109005a143c288850b208e413c82485c902ee107c17d406380c640f4030811d206e020c08f804d021200b40e2820b04de0aec3d3807109d2143c288850b0f2a411c8279049002217240bb841f078e092c2514071805e082c12c826f023a40dc031903d023e048401380210046036c19586cb00c2008c7548ea70ce60d04388868900e10d062c585fe84b3082c137811d206e020c02681c500c640f4030802f023e048401380210046036c195879500220aec3d38109005a3aa4753904f068241242e48177078e40fc12c86890ce61c44251841f208e163424c4341a06e50c403086730d1601c6038903e86573aa4753832b209e13e427a9047209208be24c822f0fb90cae0118ea91d4e0c8482384ed20960cac279904886571b24296852f1cd21c442c585fc8643162424c42bb841609bc08e9037038a018c81e806101060134017876b0576413c19084ed09d6411c824858904c10c86017820b023a40dc0e28083009a018c81e806104de1dac0138021004613a406d82bb209e1fb48258abf10ee03fc81c90411f9a103413583210d9a1b2215dc4f90f36411a137c021004e008c06e80eb01b61414825420b8042009c011905104160374075834101b5092e3398259207d082e828811d206e0714031903d00c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6009847f1f99018600690350392004c7e6837f00421d8c820405f88fe411423985f9208d011e006824507290036014800d020a412c03d80131f9a1224826858502e9003603d800d208e161482680131f9a1224023904a801b004c7e6904100be40f403d856d001a413c2c0820a801b0bcc0098fcd04d600a427c800d03822252006c02901ba003202fc0af0046002c0ac839100f61ccc01480c71d523a9c3da91c0809b2264823402980c201e481e82f301d2004c7e6826b0052013482140298052411c0098fcd0016008c0ad858510e100a6005802300be02e4014405f8016008c02f837f112e017c03c811c80bf01e481e805f2096190c0098fcd00c209ac179824f24b21ddc3e8881b00fa03a423b904d0016008c0398007098e116481c856d02b640d40e5904f0a06203a03ec00b004600a60148781016613cc27c904900fa413a059c06100f240f417980131f9a09ac074800d8c86003203ec05f2096140c0098fcd08da21ec42c85328053018403c903d002600a203cc0131f9a02cc82581750166412c03c80d900f901c6038904e816701e4185903f061e414403080e900263f3414186d1016640ec15286730cf241241bc83188167084c0098fcd00f2032c034800b090a411402d80b18066109432a407980f202be057904680f301e482580690046140406d802b0f4502be009820680f3004c11040618042410202fc01310d100860098fcd0042195400986b11f99008600f80131f9a008c06c84790042411a009c05f208e004c03c8061209501e6068805f80be414403c80ff2096143c03ed1c1084a237a03cc8e700bf017c059904a80c34804433405f81a2044421a4013803e0194011805f20820184075904b002603ba030c05f20820a2c81e806500c2099c180904b20a206e40684061803e008c02f904100ca01848288013037203448254061803e008c02f904100f221f4274828b207a0184146903b04be01f481c86411d1a4c9405792c70382413c28181bb0a1a412c0b2904c815f130481e407980be4104145903d04be01f481c82ef06120c148289043207e19040df886109e213f4057904a80bf017c82580ff0c9201e482886d1003e019402f904b01fe008c084850101b60bbc074831304be01f481c903b021640f415a8411207e0b9420780b1010a0af415288f7242e1ad45d9410b8da20bbc03e90390c82081412693250fd6115203cc01f00ca017c82580ff0046042428080db06260c3c03c829080c7018c0bf4109a08e017c825838d10cd01e617d805f84be01f481c840f00be40d40de80d10daa03a403e903900f2079c3e0876f08a901e603e90390c0e042202fc07d2072103c02f889b20860bd403c80d08213044482740efa0a202ce0858434816301f481c81c1015f042c827407b8016008c0ad4079a07203ac28a800b0046056c2c28589209e18ac27788c5118624d202fc07d2072002c303860900bd01c62bf81d880c70ee43e7405fa09a4f14827404da06a072442b404788ee120c1da404591320a9a014c0471f9900860b682fe802704140a8400f9f9a02cc05c80bb00260084011800f061221da010c00b0052005c015808f209213cc7449046802701a4448400fa0723f34820800f09d2008c00987e90d91004e27480230bf5003e187903d0ade410a005c023004e00840178013206a02c48238071206e002c27484fb09f213cc2769051209e4124825837d23061fe481c8249061e0c2481e90412086042c2b78fcc801701c481b8013206a01340848021004e008c005904f00be003c0319051024e144406d804520962afc03c90391d924102022c00f0016413c0319051024e011402f8013206a013408480af207206f44be40638016413c0078071206e02c48238019004201ec82080792096018c12f847303d23f32057c0b110da411a031c00f0016413c0108071206e01ec8208079209602c48238063207a192c022805f002640d4026800d037a108203dc0b1208e018c81e864b0016413c007804500be004c81a804d0042009c136800d037a05c481c400f80be018c81e80b1208e004c81a804d015e01ec0079050815f036402f8063207a02c48238013206a042405780eb01d2412c820812106120c140a99051207e1e8432580ee80f7017c031903d002640d40268109061a410c81f81c907163e82007c64b001d017e005904f0162411c0099035004615b42b8904d00be03ac022904b01b23b3202fc0b1208e004c81a8571209a15b4005904f0042009c02f81bd207201ec0b8c7d511c501ee06c880e80bf004c81a8063207a0e1400990350ada0134084805f20a2049c94e405f80f6018c81e800b209e01c481b80b1208e004c81a805f009a00843258171258e108c992826d04a2410410280792076412c239830282e3002c8278021004e008c04390490a1208ba03dc00b209e008c06c85fe80c7002c8278063061640fc042804d060e41040748013206a017c82181c9099e1ee406c8109004601ec81c840d12fa07242b683f30bed01ee0318013206a0364005904f0162411c03d856d0ae2203c826407b80c60c1c82080e9002640d482181c9061640fc042807a80c7018c05880d188e2411a031c00b209e01140589047002640d401080270046412c3ea85032072036c0de80ff1f9a018c2b685711d9a4132031c0b1208e) (q (ReplayFast.packedGroup 6 0xca0a8c5410bd605420e2c53d025a07142aa42f385e61e620fac1f506e70cdc20c436d86ae472411b8369864a21fc08b813e86cf0b3415243618a362662068c3e307f6180c2f3816b01a1072634e81c886bf16c40ec41738a5205ca1aec69d1d490d3614f881c868305ac3ba927283bf157c151401183be025c008414f82d615040a7433380b60b320a7c14f1a010cae0e8815e8643031c06b81f68637052c15f42a9855206d218cc2930f060a4218ac0c316850c4e2a68746861704e426b4303848e4d7c3e342d185fe0b4406d80f90f8d0916016837a815703dc055406580ca0912103c065040d0c060328b3e80530194014408780ca021a17fc0651ccd0bee032928e85f3019429d42f780ca1282124c06504910bd603291d285e701941a642d580ca518a168c06510250b3e03291ac81b7019406d403380ca00ca166c0650d59049e09380e501210af6390803e8577019406b87891ccd0ad6350873c85571c7402340a38d42028c175414b80ca052a04fc065013d0aa62dc81b6854b110c083428d80ca04d42574115822a056a145c46d22110a2634c85d910b909fe09c88110e1e0c7a13ec69d10b909663878f0081a71acc40e406b8272096201dc0a3007501a609c84d70f7d019e38c8aac80cb034c035806900ce09f413f806508f20a0e35290a880cb01a403380651ffa0e147ef427f80d601a4033806507060e047ee8479214109f64958651119909de34f885c84df1a948548381214109b61f083e3154109ae135865d0cce395a135cb610ca22d92134c2a7063a0c343ce4267891e457a127c3ed049d09662ef83148087010c1b38e5a84af03ec20c425188d60b32127c559025a0712126c289240d092e38b87191be109162d2835e8477392c72e8e5b104a38da0e9c62d03a61892117c52f0dc1089e3f98fe9037a3f62110c6170a61086e11a82a0842f0aac5fd41a1834206ba105c1050a6d08262ec85290dca138c07b8204840f1c3c2a28547069a2042102c4e31dc61372101c0170f3d07a60b5853f1a6a1dca06fc77907ea0fec55e403781be00da0ead18303a907662a188a883ab150c8c588a88397297c4dc812d1411072629486e482e305c433d41c590720dca0e1c7050dfa1c2438781e28247048c0c241c18e3e1ae20b6c0e502d906fe3948d2c80c7176403140838e86020a0ddc5dd06d906e634e87a483470ccc39f407b834601ea0d8c5430f8906860ea921e83371a5c259417f80321ada0bbc3b3059d05d6331866e82e7176431640138026213c23b846f08d2407a009c01302e6120c23d902482e7450c244901c8027004c8a2416d82da00520b8c90b0c0905b635088d882cb0cdc20b402183a600820a9c719172d05460b5823a824f1a8468441218a7a240a009c01322a5040e08185350c490476121827a8103020473186b31cc9020635486af1cc10176040805d254904461f7809722d60b42085c31d054e0c34364410986ba306452a41078bba0c42077c595022a063a075c369239103a62db874081cb1a6446c40dd874a27d2068c89f1002210416a83cc8197032c54e83dd1535032e1f383e1159103061f783e3174900d62848034817701ac25f40b78e322222059c0b3016e2d1a016c01b005a04fa05cc0c518ad02de21d8b34816710fc59a40b1936629640968a02815f01543bd409b836601440d8408782361bea042c67f10060f2a041c69b0e7901f608b818080f7045c0e7818080f31a5c34d834280e709c432d40719dfa0f6433186591ca9018e37b86ff2339018601882b1056e0c34775405f805a006411e404d8bba0ef2023c69d22d100fe3a1889c807b111476a403b8d420bb201ac427286100a6047850915bd008e70185e91c5100868e185fc8027213c23f902680233abc0d0400f8d3e1a8429a400d8d2e1e4c153400b8d4e18cc0cd4009898a0fe41fd8a20800f13bc07284b90b9205cc3d587a700221e1c24e8007013500060069035071e000400490408003410c01481052096003c81e800b001a40d40098fcd000202ec05b80dd040601cc3bb821b1d41003e17c80008017004c36740098636000601480010012003c55f40098002004c0108029020e0024824800b009900260069035002613dc27a80088043000401481052096003e005904700263f3427780708017003481a8029002613b427d84f920962afc004d051001e413a000c029018e004c7e680012082041402f904a800300840098fcd000209dc13580472076084c81e4001805203740098fcd001a40d482181c900023a8c81e4001801a40d482181c900263f3402e802901ba00042678777001241140118035007640ec1098029018202fc0098fcd001602c2011c00d206a410c0e480131f9a017401480dd00024852004c0131f9a00f401f40018042410c0069035010a0004004903f004640ec10a80470ce200fa023c029018a004c7e6825f04d6095c81e403f8052037400980731f99008e82180131f9a00240069035039200a406e8383007d00868218047207a018401190450016021481f8217010e412401480c10dd240ec004837f001a40d40e480dd00263f340109041007f48a491785d0804700a40098fcd00464104082847f2095008e0308083206e00241bf800d206a072401480131f9a002c0118079157e40e4206922927121e840c4803f00c5) (ReplayFast.packedGroup 6 0x23c1308457084e09fc12286a10a621162107c20f082509162e092050489083e01b81c305be083c122827f8e8205d2122c5c1053a1cf40efc70503bd051628b851d1499018e25e84e8806f1c840318743006e0e2c8e48145054101de223844d084e1a64775802f0c6a0c7418682b1027e21fa01bc41300ee0c9c01b8799048a0974149422184c2126415f403780ee0ce40388077046e018c14e8741159a1c1413f82a3088e04fc0178279006e188c22c403780ee08dc14e8705054604fc017827900c62b3413f8447006e1162070c51b200218fc803403780ee2b3414e8705054608dc09f811700c60ce413f802f04f2111c30087410e6e0a1c973832d04be100c1b2822101c2121423c8037100e432217dc5350a0a0bec066831a80ef135c03b872d02ee16fc21082a10f0a130c00e82788593408c769902883470d4c164808f0295018e031838b03460cf49508433a5460a8219ec4d70347018c691838b04ca104c031838b048a0cf40d186650d010cf61c5872d00c60cf40bb85bf08d210cc75682cb1d5a098426980b30d3a137c36e88a70149134e8a4848b204110ce11687210f1610cc29544698cce0ee4545407380e60ee44ea405980b211321c5c06308d20e2c903446980c6348c03bc4150a7614f426985470e9e11a41ac823d003a01dc756454789a614ec29e80630dba11a41ac823d003a150e24c8eac89a7018c26986db0825134e20a853b0a7a1d040bb822d0e42217429b86210aca134c0bb852a8a7b018c2df829d0e0a348c234453b8c26018a03bc07723e6470a29bc6210d2514ae32f84c28a3f14a436d8ecb142a083a28dc6410f1d10ce2698446870310cc1c28381215510ce4919102876f37ec21d8dca85170a2c1db4137826e29a452d8433150d142e13c84588a13139ca3040638772018a0a2c7050e1a012c0a24507884a3ab227dc02f003a04fa27ac785054107e606280d503f1112605e8c9680c7018c1ec432d865a0d5426042d385a61fba0f3c7b523762ad2031c1e709ae1d0414e870523920a8c02b8acd027e00bc13c84ed00c6112422c445d8c4610621dbd0051ffe119c800428b851611fc239910685170a2c8864227a01640cc33c902c83cf2b340fa8741053a1c148e482a3046e192409f802f089a09e42768458806f0edc28f845d0f7a1df401b81e708f2417a0f3c0e703cd038627d87bd01c1084623f846d2165038611383b70fee49c410884f501c2079a27dc51f076d13e602c805b054113de245848520dd13d67e78fd30ece3f42279c48b08f241c2278c6570cc237ac6798bf51a8234e2108cfdb1fde1d9c7f4420d8d4618e426f41e584220794233820c89df19248d0813b054113b6311841489d7158424ec443093913a654185a314d9138e2ee8423020e0c7c221813304d709ac04f44d7a676481c15044cf81b2031c8e18d9287873c141e191c91cea0a82266d2b317fd131e68e829f1799131614f8bd28417082c3638418898347241518057233d12fe0638274896f016431b802f027d108621082a080c70a74382806308d112ce2d388be83a7176459085290372074c96044af9512128e32b8a84825714a40958b2089431ffc052852b0c59051e3dd8146893b09ac151449b8b86063a24ac07f26be4cec56b44779cb23af472942bb860e0972144c72107c905e606a82ba823f05740af811f02f109ae3878476824f1784093417582ea09aa13fc7430511092e2ef827e840f025410341c78e2a092a0ddc5450375001e0e38006884301643c2432d8e76183c0ae41c3843604ec305832d0386257c2104323827221aa185c30b17520f84683430b87ce0f745cc422382720c2c11142eb934e0fbc4ee42b985722ed41f08d0e85730f9c1ee8ba081470f9c1f489a081431a8411a821b0c220d6401d878501420bb415c82ea8077028c01d82b986460ae20e1c611046a0a3c9af91a1115e03140e14489887e10f45204421846a10844574483812a0a34221806888ef0d641be803d05ed108e387854707c7151404f42d585aa09ea1a0c3e30681076e0fd81da87af20b414a439187220f9c1ee8b9e8797108c1e540238046179c2a8405380a60f5a0a3c14705450a3623b823704620a3223dc70f06b6063a23bd1c9054204d417b428d85ee0a3415144759a2a283a237c35704ca1fec13d4469a3920a8c02f8846848b0d6412242e9906a08d419886ea85cf0ba41734461887602da22fc4910c5111663d88885203a11f481243a3937e0e8c4de445785ee0df415144559762363414f8d0a88a311441ee83e7174511465db83e11a2111160a08000838b0fb40e24435874e28da211c3dd07ce2e72210d35f052d107e6a08d3c881b222c079440986120a520a2c145027d100606380a487f316b452e43f38bd615e21edc3210c510f5e05292e70b390f5639984b685d32b4c17443cf8a5a149406d43cd9362292404b89e6871f292c1158a8c84130e3c34e8529092a08221e5cbb107c2342a1c8cbb307c23432065c0cb07220f8c1f78b94878f00c400e823c877b0c3c16143b98cc6196454243b58a86166210ec21d05910ece108847d03c90ebe0618aaa87270ebc500437d82760df2057c4dd015e138a1c8c3e901950e3e34e876c83b30a348f541b18362112c0ec438b817a4a821bfc66306fd0e1e08b818486ff19a4544437d8266))) (q (ReplayFast.packedGroup 6 0x30c06382b102b217ec0f480ad05ca0e2412b800920d6446c16290e685cb1c3438283b5085a0afe36482be857b13bc13fc2a1027647241ac81ad835a0c620a7ca95137229b453c8a2b1516293c0a789ee8127024c0a9423d942a10da0f4c70d04da0bda060c0c1137208f453c8a1f14be07a4515427d90920192136c4a70f2108ee31a82be841b11046fe408d841a023411d425793b226844ed89e501a2278a125c6492342012c15041e385ca0bb434d81e2848b1ed42ca41f383e6059a11ccce91a66391c6a38bea845b2fe467b8def083e39620d8c5b106be1a440d84227910e01c2110c4c110f1084e3a6874b0e8600143e58508841f18d4385814b0b860f52060c26d01822b6a106c20f1a0505d609f8117064900de01b817480d7170c3c2801d09a24704035859282eb05d403841e588b20794756417582ea00de736803682eb104c19c8174841705a4307815884070c8c2d7822c83e7141c22641ed8c5a189c082878b0a0614d20d4c015064a06a415e41af944606ba0f3ca89087e29720f2c5610c6106e689d847f2259059e0b3848d0902121c80f40b3898620ac75c40438166010c236847f226502ce895900f08e6449a041c7430d2e0582035c0d70299016e05e8432806f00dc02d8449054100de02d8037026a4a8c99d83732341016e01b884d006e01ac02d85bb010601a2035c05b006e21342e0405b8e8201ac0f2805b006e02cc04a844d084a2134031822d0371025604a81390939079603584f9006e092c0bb822d0166113421281b99d5a135475240b380d602cc01b41ad85760a5a059c1df088e080c3a4813904960ccc18f406b806e213401b806b02ee059c059803700d605dc26185010415059e269847d090a40ba059c0b3006e06e40b380830359059e01b85bf0b82059c04a84ea82cf07cc2e98167101a0daa0b3c1390b9a01540f988110e1220343d68167168506e605980370372477c37f870507ee0a8c09c8446837302cc01b81e503ce04e412581b9063d079e0598177088e08b413e41e5816600dc0efc5df0bc2111a059c0b3006e01a40d6c84d0b75059e4a084168167184c05981670cbe06b419c8ad90dc506b61e3827882cf00dc3a0806902ee130a059c1ad006e1d040348177045a217434e84c30cbe134c0b38469016506b601b85df0bb616ec01b85db0bc21d3c20e8613035a00dc2ef85db02121d3c1e3833c835b00dc3a6874f0e4206b415041c184c207b422c41b98e0e151402d81c1089501ce02381b90a5209840f24043a022119c80a4037806e010c27784d7066e095a021c0731a46010a0e1c4f9011e109c22b404380e201cc02180370e5a03a414e86f1010608dc11885310e061c044878457047210dc13a91c3082905160a28a810a32291a039c043006e1c8403982a1038600fc2af827e838701cc396864e8257098456c82750a720afa039c073006e010c3a186970f5a1c8401f834101e30a740ef874080e700dc039864f01070a743a087050ac20a8a039c64f008600dc074829d0e821bc429887050e020a8c09d855f01063bdc1e3822108b1010e01b81c30086175c078879923920a8417a870906b204ec42e84570256110c3518d2301e21e6415080370256158407581e700e504ae078820d02560a4a107ce5b163235241228e40841b00dc02180f123921c3c45485b702e904ae01b804301e247242eb870910ba0a8409d8799038604ac0f38413067208320f3c3c3082504ae01b804301e2472438784ed115103c60788d23038603c401b804303ce083c02d85d706d61bd4250812a83cf010c01b81e711521c0c8ef817484230ddc108832c82571a7409541e7808603c40e18721078e09e422c851f08b903c60e1821305ea00dc02181e700b603c42eb82270462138c22b86a3084e001442e422781d2193a109c03703ce070c02180f123ce01c2078c5d70ac247ac15182f50e1213ac07841e7806e010c0e182271152079c17a842304250bd641d85e4842722a438191df0c9d079e454870323be1c1c2eb852106ea04cc09d8721072e084c16681e7098612cc46b4227806e010c2eb85210386089c17a85d708b2098426f86a30766217217ac4ed008508f653685eb14f1089e973935a8087070c01b8721047a1e648e4826505421c241ac85e50276115c02181c1044e158421285631d5a1e2c1934227847a47243848037008607040e1879904ca17943878721061a03ac18880630e9e130c1138ad90db9089e2b285010a6e0bd2021c037047a47241ac82a10276070c3cc82650bca115c38480430ac6110c078c6a310b9010e0e1823d23920d6413282b70e1e00dc1c580eb020e018c298801304c2193c14984d301e2010c2428226871708f4186432d9d863f8a11ec23d1a460cb41a0c5c104fd0cf619e85430db90cf61ce84c2865b08f46918741047a070c01b8721053a1bfc382804d054615842af8751078e142c36d83278832470c346423d80e21d040e180370e42170411e82370462104c14e8e970e061bfc382870107e20a8c22b855f0ea21a8c2b0831b041b08e4106431b8cbe132c21b423d806e17040e184cf0416083c14e8705054604ec11e80310a15083e02d85610de9070e01b81c3041e1cb40ba430d8e5a1702122c7170681083e01b820f038603a40ba423984c21162107c239046600dc0e18613041e) (q (ReplayFast.packedGroup 6 0xbd42bf8628814301142db807081131cd438840778f1214d406c82b105f50116022883b1162231c45988ad01a22302025c089011600240c588ac808b012c11a80d30c221c2438783570e0a03c417480450142108401b807680c7018c10d40d38096086c308813b0e1208d438783570e0a03c43088359046a06b2025c04b06da012c02280d3006e0ee43a080090b5e27bc5158a1f152a3e5c42141078e2e19841ff8eff08ca15aa069c32300970114083803700961d0402283b901a5012e01b804500960a8c1a38705053a01320c1c0ff049501361dc800913de28ac5458a950e2e328a025c1e3046e012c02280370ac2157c0269337015a029434e852d09ba472c17a404d8abe15840f18231046e115c166804b008a00dc0fd872103e622f406f878b03061704026829d0e020f5c32f843701b251820c1c3b90776034e00489ef14562a2c54a8a91053e034a06fc16f030607840c3818d01bd07ce0f18231046e115c0258045077207cc125809d0b3907ce2b0855f05b20dd40178231006e1c840f982f5085a10c400288370bea09d406c825d00120e2483585c508e907ce2b0815d0b0a0eec0f5804281a71c9c06941e3a3921c1414e81b98772061654581098ca22a42025c0450096041e1ab887f08de04cc06a81808097012c046c74100e1012e083824b021208c411b8457008a03fc9af8037009620bc038404b8186031c06583b90e420dd42b0804b011a0ebc0048389225e11f489e408d8e0216cc2c185ab0102123c046404b805e084c3da8b0509be17ec15e80090095041e0848231046e115c0c28231046e0b3401b8009037201c439781070886078a083c10703c717d41c48531065906160848231046e115c0178037030a00dc0848231046e115c16680450e4215842af81f30dfe1c0403885b30ea21a8c18d82f503c6100413a41f38ac204241ba8037046208dc22b872100e216cc004816f0f6a0bd4178857b07124064897846d226d06e68ef807082134724150813b04fe092c1ac80c505c903be062825c80c70d6409d81ac80970e241964045806e1d0c0258611046a086c34d870f0e0a1c341ad835701e20ba403187850842007402882ed065e011407780090e0a1c3c0dc818f02120b120dcc27909a21c4a077c73b029a106c077406b8372405a022c0370b7601ac02281e323361e8c2cc41e389be226417a40458a620bd43cd804480ef14c400481452256121480a406b8b7600dc2c2814d05e20bd2031c04b0c220d5c3878359043604ec22b8705006e1c3434d806b00ee477c03140f18e42092c9af80fd018a078a03bc0ef085a116c085406b8096086c34d87430abe2172025c06b06461d04035804b046e03c40f482a3027e045c01784c1046201dc01b81fb0b5e0c8c11b81e905461a6401b8325043a07cc45e80b2864716ec73685c283d30d5c17b806103d103c60358acd01e10c0633082eb8ca22a3a10ed1c10f36226406c821c81e3012c11b823100d600dc2e185af01e20bac17b80330546045c2d785c3015a07ec192800905f3324c33642eb805e04fc43f830081e3012c11b806b0b8601c434b80f10b5e08c403b803703f6070c17b82a303e622f43d180b283e707cc04e824d077e0e046568651195d070e0178635027e0a8c43f8705033610b423d40f18e861c84260817f0e1e1c14386835705ee057423d842d04d101ae025806b0d2e03c4125809d01fe1b92051c0a305d5059e5458435142d03c63a1806b0d2e03c402582370462115c31a82cd0e42070c1ab87110e6a1a5c108816681e303c439e42118e861eda0b3c87f005e0d5c0c087210e8618d408e8565042220dc212816685171c5c4c74211805e06042b288090376165c2b0828b04220e1412bca190ca2285a0e1c06b009608c411b84570c6a066c0e182310c6a066c21684a7006e08dc1668257018a0cec1eb42578012095a0cdc69703360a9a12bc635086e010c2548532801b0be40cd800c80d7012c118823708ae00bc166803700d60c8c1ab832704ad076e06a81db07ad0c8e11b803706450cb60a2913c864700bc0c280cb0c6a1d0c39083750e2217d4391800907123e6c977406380c61704180406b806e012c118823708ae00bc035835706460c9e12580c303010c8e01b804b046208dc035835708ae095e08e802f052a06040edc0d501860d0a0c0c181064906ee2a6832480d7115c017806b030b06ec056800903f606140c589b70cc226c208cc18b0cd901ae22b8635059a1d0c39083750e221cbc038404b8e8600dc39082a12392099408c870f0e0a1c340ed87850842012c12b869704d20a742e185af00d60984004912d202e11b489a406b853a01ac24d430d81aa030c06b82b115820974270828e84af076c01b826504ae16ec084830180120b162fa8389227d095e0ed82a10f0a012c00e803704ca47241ac870d0e0a1c3c08c82c5018a031c12b42f58012010a162c2c502b20bd406c83430ec10bd62fd91c10b310b1606a80d704af0ac43648ac083b74724150811904ca0d641be818502761c34382870f0e8600dc39082570d2e09a425484a7058a1cec2fa81db06020b9406286bf09de0d4c1a8828e85cb097418c42c58e424724387870d0e0a09943a1869704d2464c150847b0abe00fa15ec1590bf60ed212bd1c905420464132835906fa04ec01b82bd018a) (ReplayFast.packedGroup 6 0x9b2071c013001a178439080890d81037e006801301be038c90283f681c7004c01b800d011e0a341dc842700d207ac06f869d0b8616bc7cc8ea481bf004c047828d094e1b02006c013001a03463a0829d0e0a0a8c09c8322817f031406386c8801b004c00680be818318d40cd40bf8446111c05981830171010e1ba81b6801b004c021828d001a08d43fa85c280870ee446b400d817e00740178031002600dc2e185c1027201a42ef82070546010c215800d12ca1c142cc8e8703ae2d0c0ff81b68087010c0ac8315034102fe00980370b86170409c85df040e0a8c18987050b32144449486c9018a0ef2046c717011902ee1f48aa0817308fc128914908e24512035d019226e11cc89e406380c601ac6f8404b877207ac02540ad9a7e39746c880e31cad023638c8f6d098e37b2041c29705760a4a025cd3f19f2396c1a7804a80df44b4037911880eb018c039c651158a3982037c3b700c6131c035c43b087e3712031c43d087e3682028cd411cb5013669285a117b9012e69f8ca317f501160bf815c80830fbc1f38ae6802f1c2c42482cc80270114009824b00b603f407f8017021a023200bc013049601d400b84f5046a004c12580c3006e01d400b804b09ea093407f80c726be084c07e805b008a1c84020804d110e0a7413a8705054613ec31b805100120064141805988e211ac895405181061672026c04b028e13d410f859b0e42002403880470106059c03983b9152a04a452f822b149d012e1ab8368808305fc0ac40178026092c07f804500b616c42eb845e8027005c3a0801306ae21fc1328237008a005c2db81748033287450c864d142d005e009835710fe099411b817500260d5c30880450e42175c00c801310fe04cc41d826504620d5c02285d7002e08dc166831106fa1094152803700960c840208eac8097175c31687890301005e009835710fe099411b817500260d5c30880450e42175c00b8019807e11bc1948024802f004c43f8561008a16c409985d706ae184400b845900320602012c11d0529006639080d50f120224237401790fe20ec132823106fa0d5c3a287210e6a1ed2009c045006e004c00b8027017e032406681f7009604fc2eb80190b6e221c2ff86268033004c01b88b911620e9c46b4013806e011439080630032004c308823504360ba438787090e0a0d6c3c2842101d613ec028804d001200940bb871309a2063a012c06b225a405c2368167226a12241ce86a10bb20092026c0eb0f0a01442a6804300120be41ec866907f1004e00c801305461c148ef801305460a8411b835b0e0a1c3c00c8063006e013435583b9031e02b2026c03700260a84151823705ee0d1c38482310032018c022872100e2011c004804d02ee44b42448166809b070c026401380c613ec00c80590e8200dc03184fb0032004c037804303fa02e41ce80b2815b07ac060406f802600dc03184fb0032011403881730a4e098c291806f001202b430a838705f205dc05cc7a30b2d02b60b9872103da12ac059406f806e018c27d802d098205341a3870d06ea0c340264025a32216442724013806e018c27d80190026009419091c0804b0064009806309f60114268862a803300643088705053a0ba4038401980c600dc02280ad00320a8415182370e0a0a7402189330c3e1c3c39087090ea21c34382862301720c842df885101760092021c1d104150096012808900de0342012cacb043e166c021803f07722a5452f8a8b14f210fc01240438d4601bc0219193057d034626f91cb008502b600c82a30e0a0a7400c82a1046e00dc151834705420024091807303d20132039cb0d0231006603184b7008a1c8400c85d901120824390804500e600642ec8089110e018c01b80cb026e12bc40b80ad043e1cb2056c65113162962050c037001102263a18148803301cc0228887025200dc031872100320a7438291c9043e08dc586813f005e09e42cd800905ea187401f8077150a0f34532845320cd01de328838f14b100660398045110e00dc2cd8063001201dc00c801d15ea027a03bc12901961e14056821f00ee1c5c08384070ca21bbc24f855514b101de1e68a65136228945388ebf02a101ce03184b7006e01143908073077207ac0b7804707b101ce01b8063038e01cc1dc81eb152a21144f7407380c600dc2df859b008a1c843a18073007e1a5c30e82f50afa08742c18899086209a2039c0370252032c1bf8a5f08c2293a037c83d0cc607aa031c06f0c2208d4031406f808a01cc0378259054501be03980450bae00dc39081330276053c18880a10896109403b832101a201bc044803f020503460b481d503c901de02285d700e604cc0a78311027602843a480370e42034403b803f01131d040444077815a037c0c3873d00ee1a8a0c3c08900ef18b4313849100ed053e38783e281a304cc03980450bae221c1af8439014218b41dc8515151627bc4dc8a4f0e2e2662050c44304d501ce02285d70e4216c42db80730a4213ac038803f01130ee40a74073808a16dc2d885d7006e04cc09d855d0ac201cc31187ff01120ee40f583b90086098426f814e81131c843ff80370642084c05c814b007e465c14b8375011101ce2b080450b6e16c42eb80a1006e011439083b9137227bc065807301a214545458a4f0e2e118a068c03701a1034e32f823c81a3)))) (q (q (ReplayFast.packedGroup 6 0x365a03bc325022e00aa029d1eb0266177439582f308860b64029879880eb39e4057404182760d9c1be402580de009419d804080df029407b804080d71ccc1af8199000a06c2019c0610065016e1aa839a804f47ac39083550e8609f431a8697004e016c0b0820e80d347ac0034033829603ac0194061819221240ad85ce80b7046c1ea402b86aa0994118802b08de095426440518f32001a025c6990421011672d8dc51cae0dc471b40419d0e08ba01dc04100762ee2021c325005601f201dc041017500d605b83d11c6d00ae06a84b0801b003410291ab01ea117a00ac0150075009629482010d06081200ecad90cbe1b7200cc899043a00c406040138026403c23c9126802712142359010801b109c1bc803507b650c2003c721002600342ed8007007e00641a5846f06ae0ca4062824b00490066009800d0e42001c0158019008e345c37f8709000a0a3414e82a3084e04e42df81d2803300dc00680130bb61c84003803f003208d411b85530056011400e80e9053a1c14151800902621bfc1f284470e021c0c3a0823100b6012c8dd80cf23820144021404b888e166c2a980d30096070421b8ad90dc60a1c5128a7114922a1c4f38d05142d012e10f812900ed0126242848b225500761dc85db03d6007409c82a312ca0d1c0b18a2b152a27bc2b38a90805f37ec1858b311bed00ae01b8013001a176c3908007007e0ee444381eb00561a740238d170a5200140b7828d094a4d7c3ec402b806e003444380190026176c3908007007e0ee40f587e1046a154c10f844700c6444c083802b054604a403181c7009601d442f849f0aae14fc53c402b846e08d42ed835b06ea259402482a8803b111c2df817700dd006600991c906b20a8409a8018800f001c1ab8013001a18443a28721003a0ee4192846f02f603641ec888702fa09d42ff86a3024e1b045328a71150e2a2454286a916290076009800710fe04c413282371076052c1468357006e003430888ab0e8a176c390827b055e0074038817d01ca016c3428447053a0f5c3818343097e10da00ec2270019001e009806100e220bc0068071110e00bc00e80370026176c12f805b00d21844004816f02fa1a8c3a0829d03b61c0c38091f923a200ac003808f084a25cc26f81ab0c5100ae26a831a800f00bc8fc86a302ba00ac360818908b2109c26d80f30c32144c06d82ef0fae025403584fd000e0174279406995ea01c2003d0131fbe3fb480a8fd5021e001a00ec013003a0186030828c803b00dc009801d054604e4006807123921d0c0be8699088e221c11886110c6a04ac2ed805b046e04c43a081db23f2014422c405b8496016c45e845e80c32354468864d11950146311840c803b004c3868849051a007400685db00a2004c3868849051a00741ac801880a30dd411a835b055207a44b280498152030c8fc401981060c64077824a802b0f841f38d12801b004c006835710fe18440d4800d06ae005408e81bb0bea0e242e28018802b1c8400683570e8a004c41d828d0c22005431a80710a92064a006c013001a007c146403b974a0f745dc400d80760ba401b8013007603440068061077207ac00e802b00620adc03484250852012402880a1223a194408380bf1a8901260ef8139063e13ac15183470092025404683d30e2e19446008ca31cc1025689c84792035012602485d480d300c415b8037077201a456681eb00a20254050c3d30142194405f406185d2018205fcc011cc2350467f40a1833e37ea04ad131223a10fc083408d9cae1acc72d4061803a00bc0188eeb0d2e03040d184a9056215a406283fc807700c40068037002602fc775803b00c2028404a8009011a03c406f8771113e03f407186610ca2397c5ff8d431a8233f2078d11d021a040a050c00d017e004c05080f081fb03f411640f1806e00c4775803b00d20184046810b079608b411c80f10ee214742d48875113e223c07e911d0dae103c22a410b80d200c4775803b00c2042c071843f222604363288661099a397a085c069226210fc3288a58820f37ec2628d2081fb1aa46c6847719e903c668e8ded12762f32071caa915d500ee11a803a817f02fc212801300d2023c002842f0062038c05080fd0c2208d407840fd81fa040e116865709e2394a07ec5310cc219446e38eff1c9e145c89540e3817e10c4009808f00620034153823b0d360ac42b48243018a0b0a06fc45105721a9c1c840bf8026038c06f8005017e1c840ef84470272086c1b140f18e0a03c404140e3803a00bc018800d002600dc31a80df054e08ec3a7869b0562031406a80a923f2206206fc427017f14c401b80598012010e02c912708fa44ca006c037002600340478005008617842c7828d084a03f41ae86c0808700343cd8013001a023c2878031084a10c43d98069008602fc06f829d0e0a0a8c74386cb0be2102206fc0310cca20d401b83b903d600c43328425003a143c031912922263a1c365875501520c248959065224212e41608bc6817f0ba40cd4043801a00c43d98013011e001403886c108620074047850f006e1c8405f86c9232a042c13a80d50e9e1a6c39780a9049607fc3da8043051d023e047842d05190036009800d01be00141ae80e280a334fc67c8bfb00a237c205bc3ff016e2e44232854e81fb1a642f085f3024a0a3431a80eb80c2) (q (ReplayFast.packedGroup 6 0x2163308a0080a70eac029405b8c661acc14f834f00b5003e26c800f111502060a0813f00ae099203ec62306460a7438187be80ef00ac14e4069802228444e48069074a00dc518407581ce1be2039ca6514ce1934535400b800e002a037c011058d01ae503839f147901a64e483a113f5019610c827a80c7090c34f82e680c319843288c8680bf006c3d4405b87f60212029c9f101ba26f2005c011001501460db81b3022e050a026c0111221011e023846b090a3fca025c2150482001c77b40498092405423e900e808f434c23c8ff0808b122c23890108083001c99d83c900fe22041bd80c301f606ba01ac9c71392167c4e189c91382272c4e289c707ba1504481403384ea09e406388e4805b209c4f74011808a00b43998033000e00d414e8010805b00cc0228007006a00b4008c011151500b61aa80070e6200b48f5813300821e62022c0370065010e17e82c908e611fc8a3403fa66e02ac5868296806701140218045007e348c01980351511011674b80351515010e01a8392807f00d41d640339d2e3bf2016c355005a47ac01f82330f3100b61aa8033005a0dec02f8041872e22ec1cc80d502b500ce1aa879923d604d4019402d805a00fe1cc83970d8a045201dc3f7088d003638e800c806b3a5c1dc81088067044c1cb402f89be06ac76a402b8dfe2052013c2e30b69009602b86bd0279007e3a48738803325fc4c383a2802f001c26b4015802a0fb41f589a0802b275c1f789a28023273c1d88a3680170a6c11283a8800f001c74b800a801b1764044400b8016001c410801107721c8400a80e500190056005800723d620841ab80770016001c3cc823723d60d5c008804b02e900360488a8a8017004401b8721001a178400b800b000e0d548f587990e6604d411880710d3a00542c781d9010e170c01d820300ca1ed403a8245105214940ab85fa802b00443cc8355006a0e5a005c017002200341dc8037000e20848f58799025204d409881c7043e08c4019800b0032073400a8093005d006634e879906aa0a2401a939e801702040058d9d1a96301c72e8e6507820fd41a6400b80fa0204005802b0032193473083c107ea207200cc00b0056085c326829f1cc1002e69f8e5717f6396c18b800a802f0044241800d801a005c0138006802f00340388037000e20841dc8011002e01a40948051046e007c0e68018803f1a742ec80248033032c0e38893106600640178a3f07ea054c03386f30099005e0068071000e208400883b9006e1c843a18047039a071c06581fb0b7a17d420290e1147e102c1e092ee801b01c40068017003e001c01f825500220d544108053079e055c43c403f80b6001a00bc069027604cc008800d000e1ccc03880371042032c1aa83b90e42005c68b899b129a256c4ca8985131a1c9c1fa828a801b01a40288237046200fc003882100e200442ee869d006e0104294806f001a139a020c3b90b82235c020403f800e2084008835500d204cc09d8061006600c404f4035850e0722015cd451a7e19346a540199a42349448f8d36802300d4008801904ca08dc11883570c2220ec14687450e42001c01580650c6a0ab2015c00700320d5c308801110fe04c40158011003222ac13283b906ae184443f8129043e1d1401b803f0d2e0a242de81cd0bea10140318447229d00fe0e3808d007e065454b83e7025d00fe01f83e7042d00fe0498df71be219346fe4019800e3a5c00c403b849a0e5a00cc019000e20840088799043e1cac1dc8037007500be25d802e8077018c00a8072803300441dc87210e860064003835523d61e643998135026208c413e814b053a235a00cc011077200dc00c803b000e20848f58799025204d4098823100c2052c146803f1d2e030400a81c7039a16f413087710bea1014049889f22ae37dc6f48dd70c7e06fa01fc4470a6216ec09580b88077006400883b9006e1c842ed803f000e20848f587990252087c74b801501410066008872b000d004600c887f06ae18441328237046220ec3a2872100860044003827d0296055443c4011802200d674b80068023006413283570c2221fc094821f077200dc01a8045077200641ab861104ca00dc01d887f02522c342eb8010806b071c031803b02ee00d40478df0808b1c8400c835704ca08c4308887f008600fc038402786aa088200cc027000e0064399829c804f0ee40228063004e00dc00388210e4a0292013c04500d204a40038019006e2084065802d00d6014411b805b027e0a1c013406b8772001c01b87250141005e0a58016808b00641dd8045000e006401b882101960d541dc872123d604a4405806b00210116003801906aa1d0c0348823026604ec00f814a8033001c74b80370772006402880071042087c0658073008a10f43288dc8814b032c039c0450e2e01ca022c83f008902860e38771113e02b404786d30c9a028200cc0071d2e01440528007104201c434b8019000e111c1aa84c10b7e0e5412680b2814b001c4108743006e032c1dc80690252202c05286971d2e1eb400840178e860e5c3888253002d0296034813b000e04cc030814b0e860d5439080510462005c38880070e6201c2050c20d1b99023e20383ff093e11942b586ef0c5e155c6fb401183f60042039d1b900e5004651f89ef149e26e40088a82811b367403ecd910c9a) (ReplayFast.packedGroup 6 0x612009c013004e00dc00283a5146e194c51c4027801a0e84002401f85b6012a00ec4d50a6100661cf8004802f28943288a268027273c32889d0801f0f8402d400d94021944501400b8e762a8c08f4009800a000400880090fca0e844e68a7d1a46195c5404009801200044ff4009800a000400389cd074a00dc51a40058022095a000c01104ae0ee400280011372221c3a080e9053a26ac2cd89a90e4626cc22989b1087e15e42f589ac800300040048a4b0ca22922004c00b053a1bfc2ec82b500160a7437f87410b3603a44438009001a0d2400782ab13da297453581c504522a22007c00b0012001400a80e90e82166c443800f0cae29640588066801f1984532400d810e0214503400980160a7438287410b3603a4443800500220d940038037006a028c00682090026002400c80170092003a00cc59b0eb6197c007401390fe0c9408b8080801f1b0404a801301c610e4489400b801600dc1dc800b0002293c00c800f00e10006000801d0016184c038401d800212d40748447003e1a7c443801d004e1b9419a8458804f0a7430986ff0e820014008861d0a5e09dc013833100c60b0a00fc29d0e461d042cd80e9110e01cc00f8a77003e297454781e708a60fca00fc3010945000600089e90ca2279a000c4b50772001404b8031000e00fc000800b005600e454b802d15160ce404b84b5087a007c0fa91a10c92013c830401f800e0a5c00f80b506be3f5c23c84f7073a41b2016c007077200b201ccefd0003001425a8031007e001c04b80e902820004058803b13f20e7c1b78a2f0cae00e201dc005000e03a40a0809700021d042cd888707de04b409089fa80730a7439187410b3603a44438031000e00e46918a5c807300e44fd8a030876114c1e2857880730d2421d824e80630fbc1dc80390076275401880e9093e271c38c84068077087c1d0803b110e1d04074829d006a166c376812113f100ee1dc800b006e282201cc097096a00e41dc80050e3200ec4ea80e9138d00ee0088281007602ac7598271050a3c1404e8e8e80773aec5868f4680730fbc1dc8111080e127c140803193aa221c07489c91096271a015c1cb0889006e331806e801f0ce40e44005909a002c443829d000a01ec3a086230c2e09d4007801100361bfc074871d0bb600ac1b280310cae01ac29482730fbe16d2018c011012500ae0628649002203540af800b0e3a00d40158a39140628641d2800713a100ae3fe82ef0bb60624300865d0ca22324229803121ba40a485a81bd01ce00ac01c86bb221e0c3c8ac403580d2001c4fd40318cba0bbc2f785ed00563fcc37c80ed201a0c2418380e08057017403a8047095a417a013c01100a5006e426800b00220a7438291c900a62134005829d0e0a4724002874100f6188c07485db0036023414b401b909a002c14e87052392003c194801100c212ba007c011000a2134005874100f60a7438286170c46176c015800f0116006c061810501fe0b441eb808f022e04d48e4804123f1006e00885db000a2134005807b0e82188c14e802b001e022c44380e90dfe09d4382861701b605ec00d81b7117a009c0bc84d50012004a013c00b00221b6c01d83d7105a0694249801280374d7c0d384d9054614d436d808e801f06cc04d80f9001d00660088019033a2822002c84d0062006c29380d9019a035c12484ff018e0044005888701d20a740028705004e0d1412d81a5011e05f48e482a300ae00d4020c04504f5009e00d85db09fe002c00880050e82188c074871d0062149c06b80c701b2001c1eb8343004e1cf4041829305ae0b8403288dc8063006c06385db26be19242f8838d00821734005874101d201f4028401b818e03642ed8011009a0a7442686ff0e0a00c413d873d048601648d0807f00360b0c16b807905650166008804d053a213406c8705006209ec12185db0dfe1cf4063805900f20cfc169829280b30164026884d01b200c4443808f10fe116424b897317050166008804d053a213406c8705006209ec12185db0dfe1cf407480c7013e0b0c04791c909f2011616d8ef6806301344268011110e031c06c803100b220b41eb81a509260114024c2cb0091016644380330be20c0c02c408f802220b41eb81908063013414e86ff0e3a176c3a8804d053a1bfc06c884d01ae1c742ed808f0c5204040038011110e03a404f805904f200cc018808305be02d202cc84d0022016204fc0c701b200ec2278342811f01344268741002203a42ed86190a1a027c003808d011d027e06b80c701b2033419f82cf06890136426800b80160132046d35f00a101ee04685db053a1c144438011109a027c42d832504f605ec12185ff0c520bfc0f8807b060a21fc1618190813f2134046888704ea0044047c009008b011489984792029023607485db26be0234951933b000e0142046c29d0e0a0234181808e81272864048c39f147102362ed808d0929023e9af85cd110e004413a8058811b4d7c2ed80110f8e06d40e780fb017a047416a829080d701ac50e40618ca20184330808d073e3652046c6510cc233f2043c69d010e013414e86ff100a021c026801113e20a7439789fb0e82166c38086ff0e3a27d434e89ff0eae1e5c0b8889f13462004420816d00da27cc4eb91631d820a64502831d04ce27f2043ca031402104c19c86531379))) (q (q (ReplayFast.packedGroup 4 0x3a4022829d0e060b740018009008210540f7802f00560984014801b8092010a004c009082a06e400185df00160a7438182dd01d20114951802b0bea003e02481452296121481840099a46004a001c5df000600240168412801306e4022874100063a5c01b80e90b3614c400d80350062105401581dd0012003400b8049001e0f7c33e40038372002c2ef80e9008a1c1c015801305ba17d40b285f10005002e0dc85df01d20114005873d005617d400981651dbe000e0248002801706e42ef80450e823a5c005856101d20a7438282cb0026059476f8d23003a007c1218413050e00dc006804b08f2122c847836f21e1012e002827b002e012c7f183832021012e23883fb2029007e0dc80e90e82004c74b81651dbe348c00e804505960a7438285df0016156c14980a7003e09ec002826f002e0fec23c8471202901262f585e714c500a601480d523d1011e34e8d2a808b0eec0dc4041892a05942f8403fa122422c2339092801f2a144f38a87001e285a01dc66113cd001e0dc803b000a004c0038d23007e006451b403f8ca20244501403b807614c42ee801d00ed00ee07481b88037178400d4039942e0e7c51b401b8036022201ac01b02d900c600d806c805b006c3c5401980320032015ca730ca229c2013c0070025006e390871d0036) (ReplayFast.packedGroup 3 0x5ac865400b83721d0401b800d0e36000c00a8045000a0b2c2b0843901d2166c95081450012002c007845314d6298c1b08a42801f008c5478a7d1b86292a005d08f20e2065c86d4009936626ac4db8099135d0016002841903720014009829d0e06000c01b80e9008a0cdc19c800926be1e0c019809d0be200f401585f50a620514024803f21be41cc31e90f6801306e40098339053a1c0c0748045001200ac76a85f50a62003a004c1b900263a5c3f88003006e017c0128082800b06e400987f11d2e000c074804523860cac01082750826515c19c82f10056006c022802100561f8c00280490b89000e0dc800b0bbe)) (q (ReplayFast.packedGroup 2 0xc00280091dc6015449980f70821001e00380098fe2004a003c005000e004c004800b1a4627b2005c03b00130044004804700160bac544400b8cc2128a004c1b90e8200dc006871b0006005407480450016470c4078d23028a00240dc8005048e000c07481f9008a0a741eb8705103e0c9401580170092) (ReplayFast.packedGroup 0 0x9c00680030ca200640008a38800700040088038800306e40008acd000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43779 : (runProg 6 (evenMask 217) (s43779,get4 s43779 0) p43779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h94 h95 h100 h109 h114 h115 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s43779 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,Z6811,(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R (R (R Z4793 u12 12) u76 76) u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1574,(R Z5305 u115 115),Z1574,Z1574⟩,⟨Z2454,(R (R Z5790 u109 109) u114 114),Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3839,Z7079,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 (R u28 Z988 28) 52),(R (R Z4886 u12 12) u76 76),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z5405 u114 114),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5956,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4224 u109 109),(R Z7598 u95 95),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R Z5033 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z5503,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),(R Z6200 u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4636 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1346 28),Z5208,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2222,(R Z5630 u109 109),Z2222,Z2222⟩,⟨Z3372,Z6504,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,Z6859,(R u65 Z25 65)⟩,⟨Z869,(R (R Z4813 u12 12) u76 76),Z869,Z869⟩,⟨(R u1 Z1677 1),Z5336,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2495,Z5811,Z2495,Z2495⟩⟩,⟨⟨Z292,Z3883,Z7220,Z292⟩,⟨Z1038,Z4935,Z1038,Z1038⟩,⟨Z1895,Z5429,Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z6016,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4316,(R Z7697 u95 95),(R u65 Z428 65)⟩,⟨Z1207,Z5077,Z1207,Z1207⟩,⟨Z2054,Z5549,Z2054,Z2054⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6268,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4734 u12 12) u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1396 28),Z5231,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2245,Z5715,Z2245,Z2245⟩,⟨Z3428,Z6604,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z6890,(R u1 Z41 1)⟩,⟨(R Z915 u114 114),(R (R Z4849 u12 12) u76 76),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1729,Z5366,Z1729,Z1729⟩,⟨(R u52 Z2620 52),(R Z5833 u109 109),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4020 u12 12) u76 76) u109 109),(R Z7334 u95 95),(R u71 Z319 71)⟩,⟨Z1079,(R Z4958 u109 109),Z1079,Z1079⟩,⟨(R (R Z1948 u46 46) u54 54),Z5460,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2872 u115 115) u127 127),(R Z6068 u95 95),(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨(R Z489 u76 76),Z4393,(R Z7795 u95 95),(R Z489 u76 76)⟩,⟨Z1231,Z5125,Z1231,Z1231⟩,⟨(R u57 Z2095 57),(R Z5577 u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6348,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4754 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1455,(R Z5262 u114 114),Z1455,Z1455⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5739 u114 114),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3473,Z6672,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,Z6951,(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R (R (R Z4868 u12 12) u76 76) u109 109),Z971,Z971⟩,⟨(R (R Z1815 u100 100) u115 115),Z5386,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u52 (R u36 Z2678 36) 52),(R Z5864 u115 115),(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4107,Z7483,(R u7 Z336 7)⟩,⟨Z1118,Z4984,Z1118,Z1118⟩,⟨Z1973,(R (R Z5483 u109 109) u115 115),Z1973,Z1973⟩,⟨(R Z2928 u128 128),(R Z6134 u95 95),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z545,(R Z4536 u115 115),Z545,Z545⟩,⟨(R u121 Z1277 121),(R Z5181 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z5610,Z2177,Z2177⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6428,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4775 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u62 Z1509 62),(R (R Z5286 u109 109) u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2394 126),(R Z5766 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3531,Z6756,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3609,(R Z6820 u95 95),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z4797 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u28 Z1611 28),Z5317,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2472,(R Z5794 u109 109),Z2472,Z2472⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,(R Z7137 u95 95),(R u71 (R u65 Z221 65) 71)⟩,⟨Z999,(R (R (R Z4891 u12 12) u76 76) u114 114),Z999,Z999⟩,⟨(R u36 Z1836 36),(R Z5410 u115 115),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2758,Z5968,Z2758,Z2758⟩⟩,⟨⟨Z387,Z4239,Z7607,Z387⟩,⟨(R u71 Z1165 71),Z5039,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z5513 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),Z6216,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z652,Z4658,Z652,Z652⟩,⟨Z1353,Z5215,Z1353,Z1353⟩,⟨Z2233,Z5636,Z2233,Z2233⟩,⟨Z3378,Z6520,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,Z6866,(R u65 Z29 65)⟩,⟨Z882,(R (R Z4822 u12 12) u76 76),Z882,Z882⟩,⟨(R u65 Z1694 65),Z5342,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2504 u128 128),(R (R Z5818 u109 109) u115 115),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z296,Z3918,(R Z7258 u95 95),Z296⟩,⟨Z1049,Z4942,Z1049,Z1049⟩,⟨Z1909,(R Z5435 u109 109),Z1909,Z1909⟩,⟨(R u63 Z2827 63),Z6032,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z440,(R Z4340 u109 109),(R Z7770 u95 95),Z440⟩,⟨Z1215,(R Z5083 u115 115),Z1215,Z1215⟩,⟨Z2070,(R (R Z5560 u109 109) u114 114),Z2070,Z2070⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6284,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z685,(R (R Z4741 u12 12) u76 76),Z685,Z685⟩,⟨(R u28 Z1403 28),Z5237,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u36 Z2253 36),(R Z5720 u115 115),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3447,Z6616,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,Z6895,(R u65 Z62 65)⟩,⟨Z926,(R (R (R Z4853 u12 12) u76 76) u114 114),Z926,Z926⟩,⟨(R Z1760 u100 100),Z5371,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2631,(R Z5840 u114 114),Z2631,Z2631⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4027 u12 12) u76 76) u114 114),Z7370,(R u71 Z324 71)⟩,⟨Z1088,Z4966,Z1088,Z1088⟩,⟨Z1952,Z5466,Z1952,Z1952⟩,⟨(R (R Z2876 u115 115) u127 127),Z6084,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨Z493,Z4406,Z7808,Z493⟩,⟨(R u57 Z1239 57),(R Z5149 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z5582,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6360,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4759 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1464,Z5268,Z1464,Z1464⟩,⟨Z2310,(R Z5745 u115 115),Z2310,Z2310⟩,⟨Z3500,Z6706,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,(R Z7005 u95 95),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),(R (R Z4872 u12 12) u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1820 36),(R (R Z5391 u109 109) u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z5878,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4140,Z7539,(R u7 Z340 7)⟩,⟨(R Z1126 u94 94),Z5008,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,(R Z5488 u114 114),Z1977,Z1977⟩,⟨(R u57 Z2936 57),Z6144,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z606,(R Z4567 u114 114),Z606,Z606⟩,⟨(R u28 Z1291 28),Z5190,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2187,Z5614,Z2187,Z2187⟩,⟨Z3322,Z6448,Z3322,Z3322⟩⟩,⟨⟨Z787,(R (R (R Z4779 u12 12) u76 76) u115 115),Z787,Z787⟩,⟨(R u62 Z1516 62),(R Z5290 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2407 63),Z5772,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3546,Z6764,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R Z6849 u95 95),(R u1 Z16 1)⟩,⟨(R u1 Z830 1),(R (R Z4804 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z5323,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R Z2479 u64 64),Z5799,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z247,Z3875,Z7155,Z247⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R (R Z4896 u12 12) u76 76) u115 115),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1873,Z5418,Z1873,Z1873⟩,⟨Z2769,Z5980,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z404 1),Z4271,Z7622,(R u1 Z404 1)⟩,⟨(R Z1177 u95 95),(R Z5045 u114 114),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u71 Z2023 71),Z5518,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),Z6236,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z657,(R Z4683 u114 114),Z657,Z657⟩,⟨Z1381,Z5219,Z1381,Z1381⟩,⟨Z2237,(R Z5641 u114 114),Z2237,Z2237⟩,⟨Z3386,(R Z6576 u95 95),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,Z6875,(R u65 Z33 65)⟩,⟨Z892,(R (R Z4829 u12 12) u76 76),Z892,Z892⟩,⟨(R u65 Z1701 65),(R Z5346 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R (R (R Z5823 u109 109) u114 114) u115 115),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3992 u12 12) u76 76),Z7267,(R u7 Z305 7)⟩,⟨Z1070,(R Z4946 u114 114),Z1070,Z1070⟩,⟨(R Z1922 u109 109),Z5439,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u63 Z2833 63),Z6044,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z472,Z4360,(R Z7775 u95 95),Z472⟩,⟨Z1221,(R Z5094 u109 109),Z1221,Z1221⟩,⟨(R Z2077 u100 100),(R Z5564 u109 109),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z3048 121),Z6304,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4745 u12 12) u76 76) u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1412 28),(R Z5241 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2269,(R (R Z5727 u109 109) u115 115),Z2269,Z2269⟩,⟨Z3454,Z6636,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z6900,(R u65 Z66 65)⟩,⟨Z943,(R (R Z4859 u12 12) u76 76),Z943,Z943⟩,⟨Z1765,(R Z5376 u114 114),Z1765,Z1765⟩,⟨(R u52 (R u36 Z2669 36) 52),Z5848,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4032 u12 12) u76 76) u115 115),(R Z7458 u95 95),(R u71 Z328 71)⟩,⟨(R Z1102 u54 54),(R Z4971 u109 109),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1959,Z5471,Z1959,Z1959⟩,⟨(R u52 Z2885 52),Z6102,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4440 u109 109),Z7822,(R Z518 u12 12)⟩,⟨(R u57 Z1253 57),(R Z5168 u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,(R Z5600 u109 109),Z2151,Z2151⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6384,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4763 u12 12) u76 76) u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1472 u61 61),Z5274,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5754,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3506,Z6715,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3820,Z7017,(R u36 Z160 36)⟩,⟨(R u52 (R u28 Z979 28) 52),(R (R (R (R Z4877 u12 12) u76 76) u109 109) u114 114),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z5395 u109 109),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 Z2688 52),Z5898,(R u52 Z2688 52),(R u52 Z2688 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4180,Z7547,(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5017,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z5492,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z6160,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z620,Z4595,Z620,Z620⟩,⟨Z1305,Z5198,Z1305,Z1305⟩,⟨Z2198,(R Z5619 u114 114),Z2198,Z2198⟩,⟨Z3331,Z6464,Z3331,Z3331⟩⟩,⟨⟨Z799,(R (R Z4784 u12 12) u76 76),Z799,Z799⟩,⟨Z1554,Z5295,Z1554,Z1554⟩,⟨Z2423,(R Z5777 u114 114),Z2423,Z2423⟩,⟨Z3566,Z6785,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z6853 u95 95),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4808 u12 12) u76 76) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5330,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2487,(R Z5804 u114 114),Z2487,Z2487⟩⟩,⟨⟨Z268,Z3879,(R Z7179 u95 95),Z268⟩,⟨Z1023,Z4908,Z1023,Z1023⟩,⟨Z1885,(R Z5425 u114 114),Z1885,Z1885⟩,⟨(R u126 Z2806 126),Z6000,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4299,(R Z7656 u95 95),(R u65 Z421 65)⟩,⟨Z1203,Z5052,Z1203,Z1203⟩,⟨(R u36 Z2042 36),Z5538,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6248,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4700 u115 115),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5225,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2241,Z5647,Z2241,Z2241⟩,⟨Z3413,(R Z6588 u95 95),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,Z6886,(R u1 Z37 1)⟩,⟨Z907,(R (R (R Z4833 u12 12) u76 76) u115 115),Z907,Z907⟩,⟨Z1712,Z5350,Z1712,Z1712⟩,⟨(R u52 Z2563 52),(R (R Z5828 u109 109) u115 115),(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4000 u12 12) u76 76),(R Z7298 u95 95),(R u7 Z315 7)⟩,⟨Z1075,Z4950,Z1075,Z1075⟩,⟨Z1928,(R Z5456 u109 109),Z1928,Z1928⟩,⟨(R u63 Z2840 63),Z6056,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z485,Z4377,(R Z7781 u95 95),Z485⟩,⟨Z1226,Z5120,Z1226,Z1226⟩,⟨(R Z2082 u100 100),(R (R Z5572 u114 114) u115 115),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u52 (R u28 Z3091 28) 52),Z6324,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩,⟨⟨Z705,(R (R Z4749 u12 12) u76 76),Z705,Z705⟩,⟨Z1447,Z5245,Z1447,Z1447⟩,⟨(R Z2289 u100 100),(R Z5733 u115 115),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3469,Z6656,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R Z6923 u95 95),(R u65 Z70 65)⟩,⟨(R Z966 u115 115),(R (R (R Z4863 u12 12) u76 76) u115 115),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1791,Z5380,Z1791,Z1791⟩,⟨(R u52 (R u36 Z2674 36) 52),(R Z5857 u114 114),(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4055,Z7465,(R u71 Z332 71)⟩,⟨Z1108,Z4976,Z1108,Z1108⟩,⟨Z1966,Z5477,Z1966,Z1966⟩,⟨Z2914,Z6118,Z2914,Z2914⟩⟩,⟨⟨(R Z540 u76 76),Z4457,Z7831,(R Z540 u76 76)⟩,⟨(R u121 Z1270 121),Z5176,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2162 u46 46),Z5605,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u63 Z3231 63),Z6408,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4769 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5281,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u126 Z2388 126),(R Z5761 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,Z6748,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3830,(R Z7059 u95 95),(R (R Z189 u76 76) u100 100)⟩,⟨(R u52 Z983 52),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5400,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2735,Z5926,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z364 71),Z4203,Z7565,(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R Z5029 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5497 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2950 121),Z6180,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z626,(R (R Z4632 u109 109) u115 115),Z626,Z626⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5202 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2210,(R (R Z5626 u109 109) u114 114),Z2210,Z2210⟩,⟨Z3352,Z6480,Z3352,Z3352⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4789 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u63 Z1560 63),(R Z5300 u114 114),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5783,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3583,Z6806,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,Z6812,(R u1 Z5 1)⟩,⟨Z811,(R (R (R Z4794 u12 12) u76 76) u115 115),Z811,Z811⟩,⟨Z1606,Z5307,Z1606,Z1606⟩,⟨Z2459,(R (R Z5791 u109 109) u115 115),Z2459,Z2459⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3840,Z7087,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z989 52),(R (R Z4887 u12 12) u76 76),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u36 Z1833 36),(R Z5406 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5958,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4227,(R Z7601 u95 95),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),(R Z5034 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z5504,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z6204,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4642 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1347 28),Z5209,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2223,(R Z5632 u114 114),Z2223,Z2223⟩,⟨Z3373,Z6508,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,Z6860,(R u65 Z26 65)⟩,⟨Z877,(R (R (R Z4818 u12 12) u76 76) u109 109),Z877,Z877⟩,⟨(R u1 Z1678 1),Z5337,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2498,Z5812,Z2498,Z2498⟩⟩,⟨⟨Z293,Z3884,Z7223,Z293⟩,⟨Z1044,Z4938,Z1044,Z1044⟩,⟨Z1897,Z5432,Z1897,Z1897⟩,⟨(R Z2821 u114 114),Z6020,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u65 Z430 65),Z4319,(R Z7701 u95 95),(R u65 Z430 65)⟩,⟨Z1209,(R Z5080 u109 109),Z1209,Z1209⟩,⟨Z2058,(R Z5551 u109 109),Z2058,Z2058⟩,⟨Z3018,Z6272,Z3018,Z3018⟩⟩,⟨⟨Z679,(R (R Z4735 u12 12) u76 76),Z679,Z679⟩,⟨(R u28 Z1398 28),Z5232,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u36 Z2247 36),(R Z5717 u109 109),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3443,Z6608,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R Z6892 u95 95),(R u1 Z42 1)⟩,⟨(R Z916 u114 114),(R (R Z4850 u12 12) u76 76),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1743,(R Z5367 u114 114),Z1743,Z1743⟩,⟨(R u52 Z2623 52),(R Z5835 u109 109),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4021 u12 12) u76 76),(R Z7363 u95 95),(R u71 Z320 71)⟩,⟨Z1081,(R Z4961 u115 115),Z1081,Z1081⟩,⟨(R (R Z1949 u46 46) u54 54),Z5462,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2873 u115 115) u127 127),Z6072,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4400 u114 114),Z7798,(R Z490 u76 76)⟩,⟨Z1232,Z5138,Z1232,Z1232⟩,⟨(R u121 Z2112 121),(R Z5578 u115 115),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6352,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4755 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1458,(R Z5263 u115 115),Z1458,Z1458⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5740 u114 114),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3488,Z6680,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3800,Z6956,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z972 28),(R (R Z4869 u12 12) u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1816 u100 100) u115 115),Z5387,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u52 (R u36 Z2680 36) 52),(R Z5866 u115 115),(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4116,Z7493,(R u7 Z337 7)⟩,⟨Z1121,(R Z4985 u114 114),Z1121,Z1121⟩,⟨Z1974,(R Z5484 u109 109),Z1974,Z1974⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6136 u95 95),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z599,Z4539,Z599,Z599⟩,⟨(R u121 Z1279 121),(R Z5184 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,(R Z5611 u114 114),Z2180,Z2180⟩,⟨Z3318,Z6432,Z3318,Z3318⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4776 u12 12) u76 76) u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u62 Z1510 62),(R (R Z5287 u109 109) u115 115),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2401,(R Z5768 u114 114),Z2401,Z2401⟩,⟨Z3533,Z6757,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3610,Z6825,(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R (R Z4799 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u28 Z1612 28),Z5318,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5796 u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,Z7149,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1002,(R (R (R Z4892 u12 12) u76 76) u114 114),Z1002,Z1002⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5412,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2761,Z5972,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z389 1),Z4240,Z7612,(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5040,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R Z5515 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z6220,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,Z4659,Z653,Z653⟩,⟨Z1358,(R Z5216 u114 114),Z1358,Z1358⟩,⟨Z2234,(R (R Z5638 u114 114) u115 115),Z2234,Z2234⟩,⟨Z3382,Z6524,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3679,Z6868,(R u65 Z30 65)⟩,⟨Z884,(R (R Z4824 u12 12) u76 76),Z884,Z884⟩,⟨(R u65 Z1695 65),Z5343,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u128 128),(R Z5819 u109 109),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z297,(R (R Z3975 u12 12) u76 76),(R Z7261 u95 95),Z297⟩,⟨Z1051,Z4943,Z1051,Z1051⟩,⟨(R Z1919 u109 109),Z5436,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2828,Z6036,Z2828,Z2828⟩⟩,⟨⟨Z450,(R Z4346 u114 114),(R Z7771 u95 95),Z450⟩,⟨Z1217,Z5088,Z1217,Z1217⟩,⟨Z2071,(R (R Z5561 u109 109) u115 115),Z2071,Z2071⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6292,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z689,(R (R Z4742 u12 12) u76 76),Z689,Z689⟩,⟨(R u28 Z1405 28),Z5238,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2254,Z5723,Z2254,Z2254⟩,⟨Z3449,Z6620,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,Z6896,(R u65 Z63 65)⟩,⟨Z938,(R (R (R Z4854 u12 12) u76 76) u115 115),Z938,Z938⟩,⟨(R (R Z1761 u100 100) u114 114),Z5373,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2632,(R Z5841 u114 114),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4028 u12 12) u76 76) u114 114),Z7389,(R u71 Z325 71)⟩,⟨Z1093,Z4968,Z1093,Z1093⟩,⟨Z1953,(R Z5467 u114 114),Z1953,Z1953⟩,⟨(R (R Z2877 u115 115) u127 127),Z6088,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4408,Z7809,(R Z514 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5151 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5584,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3197 126),(R Z6368 u95 95),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4760 u12 12) u76 76) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1469 u61 61),Z5270,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2313,Z5748,Z2313,Z2313⟩,⟨Z3501,Z6708,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,(R Z7006 u95 95),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R (R Z4873 u12 12) u76 76),Z976,Z976⟩,⟨(R u52 (R u36 Z1821 36) 52),(R (R Z5392 u109 109) u115 115),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 Z2684 52),Z5886,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4156,Z7541,(R u7 Z341 7)⟩,⟨(R Z1127 u94 94),(R Z5013 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5489 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6148,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z609,Z4574,Z609,Z609⟩,⟨(R u28 Z1299 28),Z5193,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2188,Z5615,Z2188,Z2188⟩,⟨Z3323,Z6452,Z3323,Z3323⟩⟩,⟨⟨Z788,(R (R Z4780 u12 12) u76 76),Z788,Z788⟩,⟨(R u62 Z1518 62),(R Z5292 u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2413 63),(R (R Z5774 u114 114) u115 115),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3547,Z6766,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R Z6850 u95 95),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5324,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5800,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z259,Z3876,Z7164,Z259⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z4898 u12 12) u76 76),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1876,Z5420,Z1876,Z1876⟩,⟨Z2770,Z5984,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z405 1),Z4274,(R Z7652 u95 95),(R u1 Z405 1)⟩,⟨Z1182,(R Z5047 u115 115),Z1182,Z1182⟩,⟨Z2024,Z5519,Z2024,Z2024⟩,⟨Z2965,Z6240,Z2965,Z2965⟩⟩,⟨⟨Z658,(R Z4687 u114 114),Z658,Z658⟩,⟨Z1387,Z5220,Z1387,Z1387⟩,⟨Z2238,(R Z5643 u115 115),Z2238,Z2238⟩,⟨Z3388,(R Z6580 u95 95),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,Z6880,(R u65 Z34 65)⟩,⟨Z895,(R (R (R Z4830 u12 12) u76 76) u109 109),Z895,Z895⟩,⟨(R u65 Z1703 65),(R Z5347 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),(R (R Z5824 u109 109) u114 114),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3996 u12 12) u76 76),Z7273,(R u7 Z306 7)⟩,⟨Z1072,(R Z4947 u115 115),Z1072,Z1072⟩,⟨(R Z1923 u109 109),Z5440,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u63 Z2836 63),Z6045,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z476,Z4369,(R Z7777 u95 95),Z476⟩,⟨Z1223,Z5102,Z1223,Z1223⟩,⟨(R Z2078 u100 100),(R Z5566 u114 114),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3060 121),Z6308,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4746 u12 12) u76 76) u115 115),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5242 u115 115),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2271,(R Z5728 u109 109),Z2271,Z2271⟩,⟨Z3455,Z6640,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,Z6901,(R u65 Z67 65)⟩,⟨Z945,(R (R (R Z4860 u12 12) u76 76) u109 109),Z945,Z945⟩,⟨(R u36 Z1773 36),(R Z5377 u115 115),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u52 Z2670 52),(R (R Z5853 u114 114) u115 115),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4035 u12 12) u76 76),Z7461,(R u71 Z329 71)⟩,⟨Z1103,Z4972,Z1103,Z1103⟩,⟨Z1961,(R Z5473 u109 109),Z1961,Z1961⟩,⟨Z2888,Z6104,Z2888,Z2888⟩⟩,⟨⟨Z519,(R Z4452 u115 115),Z7823,Z519⟩,⟨(R u57 Z1254 57),(R Z5170 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2157 u46 46),Z5601,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 Z3228 63),Z6392,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4764 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1490,Z5275,Z1490,Z1490⟩,⟨(R (R Z2320 u46 46) u61 61),Z5757,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3517,Z6718,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3823,Z7028,(R Z162 u12 12)⟩,⟨(R u52 Z980 52),(R (R (R (R Z4878 u12 12) u76 76) u109 109) u115 115),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u36 Z1825 36),(R Z5397 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2719,Z5906,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),Z4184,Z7549,(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z5018,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R (R Z5494 u114 114) u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z6168,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,(R Z4603 u115 115),Z621,Z621⟩,⟨Z1313,Z5199,Z1313,Z1313⟩,⟨Z2200,Z5621,Z2200,Z2200⟩,⟨Z3335,Z6468,Z3335,Z3335⟩⟩,⟨⟨Z800,(R (R Z4785 u12 12) u76 76),Z800,Z800⟩,⟨Z1555,Z5296,Z1555,Z1555⟩,⟨Z2432,(R Z5779 u115 115),Z2432,Z2432⟩,⟨Z3568,Z6786,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R Z6855 u95 95),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z4809 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,(R Z5332 u109 109),Z1659,Z1659⟩,⟨Z2489,(R Z5807 u115 115),Z2489,Z2489⟩⟩,⟨⟨Z269,Z3880,Z7185,Z269⟩,⟨Z1025,Z4923,Z1025,Z1025⟩,⟨Z1888,(R Z5426 u115 115),Z1888,Z1888⟩,⟨(R u126 Z2807 126),Z6004,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4303,(R Z7657 u95 95),(R u65 Z422 65)⟩,⟨Z1204,Z5054,Z1204,Z1204⟩,⟨Z2044,Z5540,Z2044,Z2044⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6252,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4704 u115 115),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5227 u109 109),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2242,Z5648,Z2242,Z2242⟩,⟨Z3422,(R Z6589 u95 95),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z6887,(R u1 Z38 1)⟩,⟨(R Z912 u114 114),(R (R Z4834 u12 12) u76 76),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1723 36),Z5363,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u52 Z2576 52),(R (R Z5829 u109 109) u115 115),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4008 u12 12) u76 76),Z7320,(R u7 Z316 7)⟩,⟨Z1076,Z4952,Z1076,Z1076⟩,⟨Z1931,Z5457,Z1931,Z1931⟩,⟨(R u63 Z2842 63),Z6057,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z486,(R Z4389 u109 109),(R Z7787 u95 95),Z486⟩,⟨Z1227,(R Z5121 u114 114),Z1227,Z1227⟩,⟨Z2083,(R Z5573 u114 114),Z2083,Z2083⟩,⟨(R (R Z3118 u116 116) u128 128),Z6328,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4751 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1449,Z5259,Z1449,Z1449⟩,⟨(R (R Z2290 u76 76) u100 100),Z5734,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3470,Z6660,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,Z6926,(R u65 Z71 65)⟩,⟨(R Z968 u115 115),(R (R Z4864 u12 12) u76 76),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1802,(R Z5382 u109 109),Z1802,Z1802⟩,⟨(R u52 Z2675 52),(R Z5858 u114 114),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u71 Z333 71),Z4069,Z7469,(R u71 Z333 71)⟩,⟨Z1109,Z4977,Z1109,Z1109⟩,⟨Z1969,Z5478,Z1969,Z1969⟩,⟨Z2920,Z6120,Z2920,Z2920⟩⟩,⟨⟨(R Z541 u76 76),Z4464,Z7847,(R Z541 u76 76)⟩,⟨(R u121 Z1271 121),(R (R Z5178 u114 114) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z5606,Z2164,Z2164⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6416 u95 95),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4770 u12 12) u76 76),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1498 u94 94),Z5282,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2390 126),(R (R Z5762 u109 109) u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,Z6749,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3833,Z7068,(R Z190 u100 100)⟩,⟨(R u28 Z984 28),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1829 36),Z5401,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2738,Z5930,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z365 71),Z4211,Z7571,(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),(R (R Z5030 u109 109) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5499 u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6184,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z628,(R Z4633 u109 109),Z628,Z628⟩,⟨(R Z1339 u94 94),(R Z5203 u115 115),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2212,(R (R Z5627 u109 109) u115 115),Z2212,Z2212⟩,⟨Z3353,Z6484,Z3353,Z3353⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4790 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u63 Z1566 63),(R Z5301 u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5784,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3585,Z6807,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,Z6813,(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z4795 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 Z1607 28),Z5308,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2461,(R Z5792 u109 109),Z2461,Z2461⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,Z7088,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 (R u28 Z990 28) 52),(R (R (R (R Z4889 u12 12) u76 76) u114 114) u115 115),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z5408 u115 115),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2755,Z5960,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z370 71),(R Z4231 u114 114),(R Z7602 u95 95),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z5036 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z5510,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z6208,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4644 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 Z1349 28),Z5212,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2224,(R Z5633 u115 115),Z2224,Z2224⟩,⟨Z3375,Z6512,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,Z6864,(R u65 Z27 65)⟩,⟨Z879,(R (R (R Z4820 u12 12) u76 76) u114 114),Z879,Z879⟩,⟨(R u65 Z1689 65),Z5338,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u128 128),Z5814,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z294,Z3885,Z7224,Z294⟩,⟨Z1046,Z4939,Z1046,Z1046⟩,⟨Z1898,Z5433,Z1898,Z1898⟩,⟨Z2825,Z6028,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),Z4320,Z7731,(R u65 Z431 65)⟩,⟨Z1212,Z5081,Z1212,Z1212⟩,⟨Z2059,Z5557,Z2059,Z2059⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6276,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z680,(R (R Z4736 u12 12) u76 76),Z680,Z680⟩,⟨(R u28 Z1399 28),Z5233,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2248,Z5718,Z2248,Z2248⟩,⟨Z3445,Z6612,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,Z6893,(R u1 Z43 1)⟩,⟨Z917,(R (R (R Z4851 u12 12) u76 76) u109 109),Z917,Z917⟩,⟨Z1756,(R Z5368 u115 115),Z1756,Z1756⟩,⟨Z2626,(R (R Z5838 u114 114) u115 115),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4023 u12 12) u76 76),(R Z7366 u95 95),(R u71 Z321 71)⟩,⟨Z1082,Z4962,Z1082,Z1082⟩,⟨(R (R Z1950 u46 46) u54 54),Z5464,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2874 u115 115),Z6076,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨Z491,(R Z4404 u115 115),Z7799,Z491⟩,⟨Z1233,(R Z5140 u109 109),Z1233,Z1233⟩,⟨(R u121 Z2117 121),(R Z5579 u115 115),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6356,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4757 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1459,Z5264,Z1459,Z1459⟩,⟨Z2306,(R Z5741 u114 114),Z2306,Z2306⟩,⟨Z3489,Z6688,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,(R Z7001 u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R (R (R Z4870 u12 12) u76 76) u114 114),Z973,Z973⟩,⟨(R Z1817 u115 115),Z5388,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u52 Z2681 52),Z5869,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4132,Z7504,(R u7 Z338 7)⟩,⟨(R Z1123 u94 94),Z4987,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,(R Z5485 u109 109),Z1975,Z1975⟩,⟨(R (R Z2930 u116 116) u128 128),Z6138,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z602,Z4543,Z602,Z602⟩,⟨Z1288,(R Z5185 u115 115),Z1288,Z1288⟩,⟨Z2183,(R Z5612 u115 115),Z2183,Z2183⟩,⟨Z3319,Z6436,Z3319,Z3319⟩⟩,⟨⟨Z782,(R (R Z4777 u12 12) u76 76),Z782,Z782⟩,⟨(R u62 Z1513 62),(R Z5288 u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2402,Z5770,Z2402,Z2402⟩,⟨Z3534,Z6758,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3611,Z6832,(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R (R Z4800 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1614,Z5320,Z1614,Z1614⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5797 u115 115),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3873,Z7151,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1008,(R (R (R Z4894 u12 12) u76 76) u115 115),Z1008,Z1008⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5413,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2766,Z5976,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z392 1),Z4243,Z7613,(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5043 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z5516 u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z6224,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,Z4668,Z654,Z654⟩,⟨Z1359,(R Z5217 u115 115),Z1359,Z1359⟩,⟨Z2235,(R Z5639 u114 114),Z2235,Z2235⟩,⟨Z3384,Z6532,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,Z6870,(R u65 Z31 65)⟩,⟨Z885,(R (R Z4827 u12 12) u76 76),Z885,Z885⟩,⟨(R u65 Z1698 65),(R Z5344 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u128 128),(R Z5820 u109 109),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z298,(R (R Z3976 u12 12) u76 76),(R Z7262 u95 95),Z298⟩,⟨Z1054,(R Z4944 u109 109),Z1054,Z1054⟩,⟨Z1920,(R Z5437 u114 114),Z1920,Z1920⟩,⟨Z2829,Z6040,Z2829,Z2829⟩⟩,⟨⟨Z459,(R Z4352 u115 115),(R Z7772 u95 95),Z459⟩,⟨Z1219,Z5089,Z1219,Z1219⟩,⟨Z2072,(R Z5562 u109 109),Z2072,Z2072⟩,⟨(R u57 Z3034 57),Z6296,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z691,(R (R (R Z4743 u12 12) u76 76) u109 109),Z691,Z691⟩,⟨(R u28 Z1407 28),(R Z5239 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u36 Z2256 36),(R Z5725 u109 109),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3451,Z6628,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z6897,(R u65 Z64 65)⟩,⟨Z940,(R (R Z4856 u12 12) u76 76),Z940,Z940⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5374 u109 109),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u52 Z2667 52),(R Z5843 u115 115),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4030 u12 12) u76 76) u115 115),Z7440,(R u71 Z326 71)⟩,⟨(R Z1098 u54 54),Z4969,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1954,(R Z5468 u115 115),Z1954,Z1954⟩,⟨Z2878,Z6092,Z2878,Z2878⟩⟩,⟨⟨(R Z515 u12 12),Z4416,Z7811,(R Z515 u12 12)⟩,⟨(R u57 Z1245 57),Z5153,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2136,Z5598,Z2136,Z2136⟩,⟨(R u126 Z3198 126),Z6376,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4761 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1470 u61 61),(R Z5271 u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5750,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3503,Z6713,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3808,Z7009,Z141⟩,⟨(R u52 Z977 52),(R (R Z4874 u12 12) u76 76),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u36 Z1822 36),(R Z5393 u109 109),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z5890,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4160 u109 109),Z7543,(R u7 Z342 7)⟩,⟨(R Z1128 u94 94),Z5014,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),Z5490,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z6152,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z615,Z4575,Z615,Z615⟩,⟨(R u28 Z1300 28),Z5195,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2189,(R Z5617 u109 109),Z2189,Z2189⟩,⟨Z3325,(R Z6457 u95 95),Z3325,Z3325⟩⟩,⟨⟨Z794,(R (R Z4781 u12 12) u76 76),Z794,Z794⟩,⟨(R u62 Z1519 62),(R Z5293 u115 115),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 Z2418 63),(R Z5775 u114 114),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3548,(R Z6770 u95 95),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R Z6851 u95 95),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z4806 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5325,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2482,(R (R Z5802 u114 114) u115 115),Z2482,Z2482⟩⟩,⟨⟨Z263,Z3877,Z7171,Z263⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z4899 u12 12) u76 76),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1877,Z5422,Z1877,Z1877⟩,⟨Z2771,Z5988,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z415 65),(R Z4291 u114 114),(R Z7653 u95 95),(R u65 Z415 65)⟩,⟨Z1187,(R Z5048 u115 115),Z1187,Z1187⟩,⟨Z2030,(R Z5534 u109 109),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6244,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z660,(R Z4688 u114 114),Z660,Z660⟩,⟨(R (R Z1388 u92 92) u95 95),Z5222,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2239,(R Z5644 u115 115),Z2239,Z2239⟩,⟨Z3390,(R Z6584 u95 95),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z6884,Z35⟩,⟨Z901,(R (R Z4831 u12 12) u76 76),Z901,Z901⟩,⟨(R u65 Z1704 65),Z5348,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),(R (R Z5825 u109 109) u114 114),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3997 u12 12) u76 76),Z7275,(R u7 Z309 7)⟩,⟨Z1073,Z4948,Z1073,Z1073⟩,⟨Z1924,Z5441,Z1924,Z1924⟩,⟨Z2837,Z6048,Z2837,Z2837⟩⟩,⟨⟨Z483,Z4371,(R Z7778 u95 95),Z483⟩,⟨Z1224,(R Z5107 u109 109),Z1224,Z1224⟩,⟨(R Z2079 u100 100),Z5568,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3069 u115 115) u127 127),(R Z6316 u95 95),(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4747 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5243,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2274,(R Z5730 u109 109),Z2274,Z2274⟩,⟨Z3456,Z6644,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z6919,(R u65 Z68 65)⟩,⟨Z948,(R (R Z4861 u12 12) u76 76),Z948,Z948⟩,⟨Z1779,Z5378,Z1779,Z1779⟩,⟨(R u52 Z2671 52),(R (R Z5854 u114 114) u115 115),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4040 u12 12) u76 76),Z7463,(R u71 Z330 71)⟩,⟨Z1105,(R Z4973 u114 114),Z1105,Z1105⟩,⟨Z1962,Z5474,Z1962,Z1962⟩,⟨(R u52 Z2897 52),Z6108,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z535,Z4453,Z7824,Z535⟩,⟨(R u121 Z1265 121),(R Z5172 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2159 u46 46),(R Z5602 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3229 63),Z6400,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4766 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5277 u109 109),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2321 u61 61),Z5758,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3519,(R Z6722 u95 95),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z179,Z3827,Z7037,Z179⟩,⟨(R u28 Z981 28),(R (R (R Z4879 u12 12) u76 76) u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u52 (R u36 Z1826 36) 52),(R Z5398 u115 115),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨Z2731,Z5910,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z362 71),Z4197,Z7554,(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),Z5019,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z5495 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6172,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z623,Z4608,Z623,Z623⟩,⟨Z1322,(R Z5200 u109 109),Z1322,Z1322⟩,⟨Z2206,Z5623,Z2206,Z2206⟩,⟨Z3341,Z6472,Z3341,Z3341⟩⟩,⟨⟨Z804,(R (R Z4786 u12 12) u76 76),Z804,Z804⟩,⟨(R u63 Z1557 63),(R (R Z5298 u114 114) u115 115),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5780 u115 115),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3570,Z6793,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z6856,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z4810 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),Z5333,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2491,(R Z5808 u115 115),Z2491,Z2491⟩⟩,⟨⟨Z270,Z3881,Z7199,Z270⟩,⟨Z1027,Z4924,Z1027,Z1027⟩,⟨Z1893,Z5427,Z1893,Z1893⟩,⟨(R u126 Z2812 126),Z6008,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4304,(R Z7659 u95 95),(R u65 Z424 65)⟩,⟨Z1205,(R Z5065 u109 109),Z1205,Z1205⟩,⟨(R u36 Z2047 36),(R Z5545 u114 114),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6260 u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z676 u46 46),Z4711,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1393 u95 95),(R Z5229 u114 114),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2243,Z5650,Z2243,Z2243⟩,⟨Z3425,(R Z6592 u95 95),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,Z6888,(R u1 Z39 1)⟩,⟨(R Z913 u114 114),(R (R Z4835 u12 12) u76 76),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1724 36),Z5364,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2585 u54 54),(R (R Z5830 u109 109) u115 115),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4011 u12 12) u76 76),(R Z7323 u95 95),(R u7 Z317 7)⟩,⟨Z1077,Z4953,Z1077,Z1077⟩,⟨Z1937,(R Z5458 u114 114),Z1937,Z1937⟩,⟨Z2848,Z6060,Z2848,Z2848⟩⟩,⟨⟨(R Z487 u76 76),(R Z4390 u109 109),(R Z7788 u95 95),(R Z487 u76 76)⟩,⟨Z1228,(R Z5122 u115 115),Z1228,Z1228⟩,⟨(R u57 Z2086 57),(R Z5574 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6332,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4752 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1450,(R Z5260 u109 109),Z1450,Z1450⟩,⟨(R Z2291 u76 76),Z5736,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3471,Z6661,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R Z6937 u95 95),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u115 115),(R (R Z4865 u12 12) u76 76),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1813 u100 100),Z5383,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u52 (R u36 Z2676 36) 52),(R Z5860 u114 114),(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨Z334,Z4083,Z7471,Z334⟩,⟨Z1114,Z4981,Z1114,Z1114⟩,⟨Z1971,Z5479,Z1971,Z1971⟩,⟨(R (R Z2925 u116 116) u128 128),Z6124,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4524 u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z1274 121),(R Z5179 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2166,Z5608,Z2166,Z2166⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6420,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z758,(R (R Z4771 u12 12) u76 76),Z758,Z758⟩,⟨(R u62 Z1504 62),Z5283,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2391 126),(R Z5764 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3527,Z6751,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3835,(R Z7073 u95 95),(R (R Z191 u76 76) u100 100)⟩,⟨(R u52 (R u28 Z985 28) 52),(R (R (R Z4884 u12 12) u76 76) u115 115),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R (R Z5403 u114 114) u115 115),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5942,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4215,Z7572,(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R (R Z5031 u109 109) u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z5500 u115 115),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z6188,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z631,(R Z4634 u109 109),Z631,Z631⟩,⟨(R (R Z1340 u92 92) u94 94),Z5204,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2217,(R Z5628 u109 109),Z2217,Z2217⟩,⟨Z3355,Z6492,Z3355,Z3355⟩⟩,⟨⟨Z808,(R (R (R Z4791 u12 12) u76 76) u109 109),Z808,Z808⟩,⟨(R u63 Z1568 63),(R Z5303 u115 115),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2452 u127 127),Z5786,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3586,(R Z6809 u95 95),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,Z6817,(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R Z4796 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1608,Z5310,Z1608,Z1608⟩,⟨Z2463,(R Z5793 u109 109),Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,Z7092,(R u7 (R u1 Z207 1) 7)⟩,⟨Z997,(R (R (R Z4890 u12 12) u76 76) u114 114),Z997,Z997⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z5409 u115 115),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2757,Z5964,Z2757,Z2757⟩⟩,⟨⟨Z386,(R Z4236 u115 115),Z7605,Z386⟩,⟨(R u71 Z1161 71),Z5038,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z5511,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),Z6212,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4651 u114 114),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1352,(R Z5214 u109 109),Z1352,Z1352⟩,⟨Z2226,Z5634,Z2226,Z2226⟩,⟨Z3376,Z6516,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,Z6865,(R u65 Z28 65)⟩,⟨Z881,(R (R (R Z4821 u12 12) u76 76) u115 115),Z881,Z881⟩,⟨(R u65 Z1692 65),Z5341,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2503 u128 128),(R (R Z5817 u109 109) u114 114),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z295,Z3886,Z7232,Z295⟩,⟨Z1047,Z4941,Z1047,Z1047⟩,⟨Z1903,Z5434,Z1903,Z1903⟩,⟨Z2826,Z6030,Z2826,Z2826⟩⟩,⟨⟨Z436,Z4328,(R Z7769 u95 95),Z436⟩,⟨Z1213,(R Z5082 u114 114),Z1213,Z1213⟩,⟨Z2064,(R Z5559 u109 109),Z2064,Z2064⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6280,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z683,(R (R Z4738 u12 12) u76 76),Z683,Z683⟩,⟨(R u28 Z1401 28),Z5236,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u36 Z2250 36),(R Z5719 u114 114),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3446,Z6614,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z6894,(R u1 Z45 1)⟩,⟨Z919,(R (R Z4852 u12 12) u76 76),Z919,Z919⟩,⟨(R (R Z1759 u100 100) u114 114),Z5369,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2629,(R Z5839 u114 114),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4024 u12 12) u76 76),(R Z7367 u95 95),(R u71 Z322 71)⟩,⟨Z1084,Z4963,Z1084,Z1084⟩,⟨Z1951,(R Z5465 u109 109),Z1951,Z1951⟩,⟨(R Z2875 u127 127),Z6080,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z492 u76 76),Z4405,Z7800,(R Z492 u76 76)⟩,⟨Z1235,(R Z5142 u114 114),Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z5581,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3190 62),Z6357,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4758 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1461,Z5266,Z1461,Z1461⟩,⟨Z2308,(R Z5744 u115 115),Z2308,Z2308⟩,⟨Z3498,Z6700,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,(R Z7002 u95 95),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z974 52),(R (R (R Z4871 u12 12) u76 76) u115 115),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u36 Z1819 36),(R Z5390 u109 109),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z5874,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4136,(R Z7536 u95 95),(R u7 Z339 7)⟩,⟨(R Z1124 u94 94),Z4989,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,(R Z5486 u109 109),Z1976,Z1976⟩,⟨(R u57 Z2933 57),Z6142,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z605,Z4548,Z605,Z605⟩,⟨(R u28 Z1289 28),Z5188,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2185,Z5613,Z2185,Z2185⟩,⟨Z3321,Z6440,Z3321,Z3321⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4778 u12 12) u76 76) u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u62 Z1515 62),(R Z5289 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2404 63),Z5771,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3545,Z6759,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R Z6848 u95 95),(R u1 Z15 1)⟩,⟨(R u1 Z828 1),(R (R Z4802 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u28 Z1623 28),(R Z5321 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5798,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3874,Z7153,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1017 u92 92),(R (R (R Z4895 u12 12) u76 76) u115 115),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1871,Z5415,Z1871,Z1871⟩,⟨Z2767,Z5977,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z398 1),Z4248,Z7615,(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z5044 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z5517,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z6232,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z655,(R Z4679 u114 114),Z655,Z655⟩,⟨Z1360,Z5218,Z1360,Z1360⟩,⟨Z2236,(R Z5640 u114 114),Z2236,Z2236⟩,⟨Z3385,(R Z6572 u95 95),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,Z6874,(R u65 Z32 65)⟩,⟨Z887,(R (R Z4828 u12 12) u76 76),Z887,Z887⟩,⟨(R u65 Z1700 65),Z5345,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R Z5821 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3984 u12 12) u76 76),Z7265,(R u7 Z304 7)⟩,⟨Z1064,Z4945,Z1064,Z1064⟩,⟨(R Z1921 u109 109),(R Z5438 u115 115),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u63 Z2830 63),Z6041,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z461 u12 12),Z4356,(R Z7773 u95 95),(R Z461 u12 12)⟩,⟨Z1220,Z5091,Z1220,Z1220⟩,⟨Z2076,(R Z5563 u109 109),Z2076,Z2076⟩,⟨(R u121 Z3047 121),Z6300,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4744 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1409 28),Z5240,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u36 Z2259 36),(R (R Z5726 u109 109) u114 114),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3452,Z6632,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,Z6898,(R u65 Z65 65)⟩,⟨Z942,(R (R Z4857 u12 12) u76 76),Z942,Z942⟩,⟨(R (R Z1764 u100 100) u114 114),Z5375,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u52 Z2668 52),(R Z5844 u115 115),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4031 u12 12) u76 76) u115 115),(R Z7457 u95 95),(R u71 Z327 71)⟩,⟨(R Z1101 u54 54),Z4970,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1957,Z5469,Z1957,Z1957⟩,⟨(R u52 Z2884 52),Z6100,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R Z517 u12 12),Z4436,Z7812,(R Z517 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5167 u109 109) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,Z5599,Z2145,Z2145⟩,⟨(R u126 Z3207 126),Z6380,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4762 u12 12) u76 76) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1471 u61 61),Z5273,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5753 u109 109),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3505,Z6714,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3809,Z7011,(R u36 Z157 36)⟩,⟨(R u28 Z978 28),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1823 36),(R Z5394 u109 109),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z5894,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4172 u115 115),Z7545,(R u7 Z343 7)⟩,⟨Z1129,(R Z5015 u114 114),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z5491,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z6158,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z618,Z4582,Z618,Z618⟩,⟨(R u28 Z1302 28),Z5197,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2196,Z5618,Z2196,Z2196⟩,⟨Z3326,(R Z6460 u95 95),Z3326,Z3326⟩⟩,⟨⟨Z798,(R (R Z4782 u12 12) u76 76),Z798,Z798⟩,⟨(R u62 Z1520 62),Z5294,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2420 63),(R Z5776 u114 114),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3550,Z6780,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z6852 u95 95),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5327,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2485,(R Z5803 u114 114),Z2485,Z2485⟩⟩,⟨⟨Z267,Z3878,Z7173,Z267⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z4901 u12 12) u76 76),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1879,(R Z5423 u109 109),Z1879,Z1879⟩,⟨(R u126 Z2800 126),(R Z5996 u95 95),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4296 u115 115),(R Z7654 u95 95),(R u65 Z418 65)⟩,⟨Z1197,Z5051,Z1197,Z1197⟩,⟨(R u36 Z2041 36),(R Z5537 u115 115),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6245,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z663,(R Z4696 u115 115),Z663,Z663⟩,⟨(R (R Z1389 u92 92) u95 95),Z5224,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2240,(R Z5645 u115 115),Z2240,Z2240⟩,⟨Z3412,(R Z6585 u95 95),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,Z6885,(R u1 Z36 1)⟩,⟨Z904,(R (R (R Z4832 u12 12) u76 76) u114 114),Z904,Z904⟩,⟨Z1706,Z5349,Z1706,Z1706⟩,⟨(R u121 Z2551 121),(R (R Z5826 u109 109) u114 114),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3999 u12 12) u76 76),Z7294,(R u7 Z314 7)⟩,⟨Z1074,Z4949,Z1074,Z1074⟩,⟨Z1925,Z5455,Z1925,Z1925⟩,⟨(R u63 Z2839 63),Z6052,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z484,Z4372,(R Z7779 u95 95),Z484⟩,⟨Z1225,(R Z5119 u109 109),Z1225,Z1225⟩,⟨(R Z2081 u100 100),Z5570,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3071,Z6320,Z3071,Z3071⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4748 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5244,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2280,(R Z5732 u114 114),Z2280,Z2280⟩,⟨Z3458,Z6652,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,Z6920,(R u65 Z69 65)⟩,⟨Z964,(R (R (R Z4862 u12 12) u76 76) u114 114),Z964,Z964⟩,⟨Z1782,Z5379,Z1782,Z1782⟩,⟨(R u52 (R u36 Z2672 36) 52),(R (R Z5855 u114 114) u115 115),(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4044 u12 12) u76 76),Z7464,(R u71 Z331 71)⟩,⟨Z1106,Z4975,Z1106,Z1106⟩,⟨Z1963,(R Z5475 u114 114),Z1963,Z1963⟩,⟨(R (R Z2902 u54 54) u64 64),Z6112,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z538,Z4455,Z7827,Z538⟩,⟨(R u121 Z1268 121),(R Z5173 u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),Z5604,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 Z3230 63),Z6404,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4768 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5278,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u126 Z2386 126),Z5759,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,Z6723,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3829,Z7055,(R Z188 u76 76)⟩,⟨Z982,(R (R (R Z4880 u12 12) u76 76) u109 109),Z982,Z982⟩,⟨(R u36 Z1827 36),Z5399,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2732,(R Z5918 u95 95),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z363 71),Z4201,Z7558,(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5027,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z5496 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),Z6176,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z625,(R (R Z4630 u109 109) u115 115),Z625,Z625⟩,⟨(R (R Z1336 u92 92) u94 94),Z5201,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2207,(R Z5625 u109 109),Z2207,Z2207⟩,⟨Z3351,Z6476,Z3351,Z3351⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4788 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1558,(R Z5299 u114 114),Z1558,Z1558⟩,⟨(R Z2449 u109 109),(R Z5781 u115 115),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3581,Z6803,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,Z6858,(R u65 Z24 65)⟩,⟨Z864,(R (R Z4811 u12 12) u76 76),Z864,Z864⟩,⟨(R u1 Z1672 1),(R Z5334 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2493,(R Z5809 u115 115),Z2493,Z2493⟩⟩,⟨⟨Z288,Z3882,Z7207,Z288⟩,⟨Z1032,Z4933,Z1032,Z1032⟩,⟨Z1894,Z5428,Z1894,Z1894⟩,⟨(R u126 Z2813 126),Z6012,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4313,Z7672,(R u65 Z427 65)⟩,⟨Z1206,Z5069,Z1206,Z1206⟩,⟨(R u36 Z2048 36),Z5547,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6264,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z677 u46 46),Z4716,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1395 28),(R Z5230 u115 115),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u36 Z2244 36),Z5713,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3427,(R Z6600 u95 95),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z6889,(R u1 Z40 1)⟩,⟨(R Z914 u114 114),(R (R Z4836 u12 12) u76 76),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1726 36),(R Z5365 u109 109),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u52 Z2619 52),(R Z5832 u109 109),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4016 u12 12) u76 76),Z7329,(R u71 Z318 71)⟩,⟨Z1078,Z4955,Z1078,Z1078⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5459 u115 115),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2855,(R Z6065 u95 95),Z2855,Z2855⟩⟩,⟨⟨(R Z488 u76 76),(R Z4392 u109 109),(R Z7791 u95 95),(R Z488 u76 76)⟩,⟨Z1229,Z5123,Z1229,Z1229⟩,⟨(R u57 Z2089 57),(R Z5575 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6340,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4753 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1453,Z5261,Z1453,Z1453⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z5738 u114 114) u115 115),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3472,Z6664,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,Z6939,(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,(R (R Z4866 u12 12) u76 76),Z970,Z970⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5384 u114 114),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u52 Z2677 52),(R Z5863 u115 115),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4099 u114 114),Z7480,(R u7 Z335 7)⟩,⟨Z1115,(R Z4983 u109 109),Z1115,Z1115⟩,⟨Z1972,(R Z5481 u109 109),Z1972,Z1972⟩,⟨(R (R Z2926 u116 116) u128 128),Z6128,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4531 u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u121 Z1276 121),(R Z5180 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2175,(R Z5609 u109 109),Z2175,Z2175⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6424,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z774,(R (R Z4773 u12 12) u76 76),Z774,Z774⟩,⟨(R u62 Z1507 62),(R Z5285 u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2393 126),(R Z5765 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3528,(R Z6755 u95 95),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3837,Z7077,(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z987 28),(R (R Z4885 u12 12) u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1831 36),(R Z5404 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5950,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4223 u109 109),Z7577,(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R Z5032 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5501 u115 115),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2954 121),Z6192,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z646,(R Z4635 u109 109),Z646,Z646⟩,⟨Z1341,Z5206,Z1341,Z1341⟩,⟨Z2220,(R Z5629 u109 109),Z2220,Z2220⟩,⟨Z3357,(R Z6500 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4792 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u63 Z1569 63),(R Z5304 u115 115),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5789 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3589,Z6810,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43779 ok43779)
