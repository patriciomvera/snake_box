import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s41657 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 6375596055) (lf 105564391374912) (lf 6375596055) (lf 6375596055)) (node (lf 116561924366468) (lf 12885770304) (lf 116561924366468) (lf 116561924366468)) (node (lf 135805189808295) (lf 1130525562998865952) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 756683911430455428) (lf 117656200593419) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10847144912193109417990) (lf 819749696892747820) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731143) (lf 16107044970) (lf 7449731143) (lf 7449731143)) (node (lf 132507124957392) (lf 7674476113383164837896) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10805715081) (lf 10201415704) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 8043699249423435006004) (lf 12819226795) (lf 12819226795)) (node (lf 65426780905495) (lf 119855223963738) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 7010456383720266088468) (lf 3326217) (lf 3326217))) (node (node (lf 1677893641) (lf 918820092602056732) (lf 1677893641) (lf 1677893641)) (node (lf 1414164371814629418) (lf 8855419040162426601526) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451407) (lf 1130496974353940492) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244351) (lf 8191237162221244547104) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1138823) (lf 98967321927732) (lf 1138823) (lf 1138823)) (node (lf 123708011454621) (lf 1008918477992099916) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 1008911876761583680) (lf 1663051) (lf 1663051)) (node (lf 16108036326) (lf 1130517866820010022) (lf 16108036326) (lf 16108036326))) (node (node (lf 81000834017453136398098442) (lf 774711505085366296) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 128104447402121) (lf 116559775957036) (lf 128104447402121) (lf 128104447402121)) (node (lf 12396644407632502292496) (lf 112158642569292) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056419) (lf 5682263784414951669772) (lf 2056419) (lf 2056419))) (node (node (lf 29139004497941) (lf 8855401009271242670104) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959873587) (lf 981883681927544884) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 1080987063388291168) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 8560262109091584475156) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 1080949679992946716) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 7527136375461634375738) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018337) (lf 1103475377126588436) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342667) (lf 8191327237512327004198) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 94567060504620) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 117659019493462) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 13691191372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 827437) (lf 1130514569895690302) (lf 827437) (lf 827437))) (node (node (lf 647185) (lf 774702705502683160) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 1080958476085919788) (lf 102816082649251) (lf 102816082649251)) (node (lf 1728595) (lf 116556286427220) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 891789696731103244) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136316053) (lf 83570937643032) (lf 117110136316053) (lf 117110136316053)) (node (lf 134152566751396) (lf 8043618185729653817398) (lf 134152566751396) (lf 134152566751396)) (node (lf 119311374647448) (lf 1080990362862747750) (lf 119311374647448) (lf 119311374647448)) (node (lf 3178789) (lf 936856480001851414) (lf 3178789) (lf 3178789))) (node (node (lf 981870491076804746) (lf 94569275146284) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362592289) (lf 7896125300132025040954) (lf 4362592289) (lf 4362592289)) (node (lf 1013430876934635680) (lf 137999849668630) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440993) (lf 8191291226307494019142) (lf 3440993) (lf 3440993)))) (node (node (node (lf 188423) (lf 102261695397895) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 11275321450) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912724033677) (lf 14630600794) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192058031) (lf 1130522267282505802) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695919) (lf 7084387477402337886232) (lf 1695919) (lf 1695919)) (node (lf 11611226276) (lf 7527136372163099492404) (lf 11611226276) (lf 11611226276)) (node (lf 1531272257522401300) (lf 117654858530902) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162371) (lf 7969759128750899150860) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546404981246148614) (lf 7527091322972686172188) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974220161190) (lf 123157516910646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853197) (lf 1130512367248523272) (lf 14832853197) (lf 14832853197)) (node (lf 3244337) (lf 7010483408616565243930) (lf 3244337) (lf 3244337))) (node (node (lf 88521223348365) (lf 12215189558) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 102262635266106) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 1130512368456482842) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424627)))) (node (node (node (node (lf 286727) (lf 810731505138958360) (lf 286727) (lf 286727)) (node (lf 53328528777241) (lf 105564391587904) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504384708614) (lf 918839884214009920) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076843046387410583718) (lf 1130496975964553252) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 221195) (lf 126450683117579) (lf 221195) (lf 221195)) (node (lf 100617059377319) (lf 102266124582956) (lf 100617059377319) (lf 100617059377319)) (node (lf 14966989007) (lf 16107159664) (lf 14966989007) (lf 14966989007)) (node (lf 16175136976) (lf 7969660047360073564168) (lf 16175136976) (lf 16175136976))) (node (node (lf 1204243) (lf 918817893981454360) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 918833288083767348) (lf 16040583343) (lf 16040583343)) (node (lf 135804653084887) (lf 1080983764853407834) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293453) (lf 7969714097152671875092) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233353) (lf 954848890963263516) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911211163) (lf 100062672486454) (lf 105015911211163) (lf 105015911211163)) (node (lf 105785658228184424664121374) (lf 1130517865075179532) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3547567) (lf 7969885240535582031904) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 126455112318987) (lf 1204363) (lf 1204363)) (node (lf 123708011454609) (lf 112161461305420) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979623499) (lf 105561572802624) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960523) (lf 1130534359494672422) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293049477) (lf 11275534360) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044928033423917192) (lf 126455380754476) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123709085573325) (lf 1080976068272013388) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 981868288764755992) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 1008905279691817012) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882073) (lf 1080990361923141732) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244315) (lf 936836688792256534) (lf 3244315) (lf 3244315))) (node (node (lf 50029859659795) (lf 810742502201393196) (lf 50029859659795) (lf 50029859659795)) (node (lf 96114251522628260181950494) (lf 8486367067296275890234) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457315872) (lf 1130512368053829652) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293521) (lf 7674737351848366751806) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630814725) (lf 94567328989228) (lf 4630814725) (lf 4630814725)) (node (lf 15235080355) (lf 119858042749018) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 14227898452) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826572574827) (lf 1130531062570352702) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385055) (lf 98966247473176) (lf 385055) (lf 385055)) (node (lf 837765199746654346) (lf 1080958476085968940) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14430150867) (lf 116556689129556) (lf 14430150867) (lf 14430150867)) (node (lf 8121032793) (lf 1071933684510277644) (lf 8121032793) (lf 8121032793))) (node (node (lf 117110136283269) (lf 864783497901375516) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 837769594705231926) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 8456700010) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 972886377069330454) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 819754099502661684) (lf 1286173) (lf 1286173)) (node (lf 1581246) (lf 918836587021303866) (lf 1581246) (lf 1581246)) (node (lf 15504007363) (lf 138002265882646) (lf 15504007363) (lf 15504007363)) (node (lf 3457383) (lf 8781650087062056714310) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 1080969471201902599) (lf 1368199) (lf 1368199)) (node (lf 99517413499013) (lf 98967589650476) (lf 99517413499013) (lf 99517413499013)) (node (lf 990906280989769868) (lf 131956428636256) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131957436039342) (lf 1130522267685158992) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 2214731789) (lf 7527136356769936703512) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 864790092555223092) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 1035945570495938646) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 7969930265536739541004) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 7527109337371195686940) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362526745) (lf 131953610063926) (lf 4362526745) (lf 4362526745)) (node (lf 15101304989) (lf 1130522262853320712) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 8781532969282489057306) (lf 3375413) (lf 3375413))) (node (node (lf 990879889489084564) (lf 100066833236022) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235375299) (lf 1035930177333149754) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 1130525562596212762) (lf 128108608643239) (lf 128108608643239)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 810733704162213916) (lf 286739) (lf 286739)) (node (lf 87046200935750735069642768) (lf 14631108698) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127007486173379) (lf 954868682172563520) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243941) (lf 1130517866685792292) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1269899) (lf 126450951569419) (lf 1269899) (lf 1269899)) (node (lf 127005875364007) (lf 837764097147093036) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714443) (lf 981896877409255500) (lf 16040714443) (lf 16040714443)) (node (lf 1666396739890462770) (lf 8560009900915381501960) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3422740499) (lf 954846690597830680) (lf 3422740499) (lf 3422740499)) (node (lf 7583834129) (lf 954862085102796852) (lf 7583834129) (lf 7583834129)) (node (lf 9076798002144061571270) (lf 1080983765792981082) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244303) (lf 7674728321559367811092) (lf 3244303) (lf 3244303))) (node (node (lf 119307817394325) (lf 1008892085552283676) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564735) (lf 8855473083357955145782) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 1130531059214909452) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162439) (lf 7969930276531855818784) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 131952670539783) (lf 1597587) (lf 1597587)) (node (lf 1008911880453062800) (lf 116559507701844) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291179273090748661770) (lf 105561170198592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925803) (lf 1130514568553513002) (lf 925803) (lf 925803))) (node (node (lf 6346382602072256233604) (lf 981877087944785944) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 918828890439909420) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 963886875604074580) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007221) (lf 7453151215494289850380) (lf 2007221) (lf 2007221))) (node (node (lf 99516339626131) (lf 1008889887871205400) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 98964100382772) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 8456585316) (lf 66526963769369) (lf 66526963769369)) (node (lf 3440925) (lf 972870983906312214) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 11544100908) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309487) (lf 864793391492759610) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025113761) (lf 1103500665894404116) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424597) (lf 8781541999571487998020) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 864791193341919286) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 131952670539876) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 14228111444) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324327) (lf 1130517868833275972) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 8855247886883911794712) (lf 1187979) (lf 1187979)) (node (lf 3020251173) (lf 1080958477025542188) (lf 3020251173) (lf 3020251173)) (node (lf 14698602707) (lf 8486484176279750525014) (lf 14698602707) (lf 14698602707)) (node (lf 2056413) (lf 6272613637970259607564) (lf 2056413) (lf 2056413))) (node (node (lf 7822230218758660702340) (lf 94568469331996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 8043645207327418089526) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 1130484879457419272) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 1071967769371164694) (lf 3326247) (lf 3326247))) (node (node (lf 18143888187405) (lf 954862088324022324) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 8486484160886587736122) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 138004279394326) (lf 6778560549) (lf 6778560549)) (node (lf 3342697) (lf 8191327260602071187536) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9739988966106397196292) (lf 1106020) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 810740302977712260) (lf 8486313016404165951532) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436465227) (lf 868452) (lf 5436465227) (lf 5436465227)) (node (lf 925807) (lf 1130525566756962392) (lf 925807) (lf 925807))) (node (node (lf 139273) (lf 864774698452910104) (lf 139273) (lf 139273)) (node (lf 909359) (lf 119858847760436) (lf 909359) (lf 909359)) (node (lf 9003002017000365523092) (lf 117656200872022) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 8560262104693537964044) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 8043645193033766928412) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120705077) (lf 918834387595395126) (lf 8120705077) (lf 8120705077)) (node (lf 1826911) (lf 1130534357481406472) (lf 1826911) (lf 1826911)) (node (lf 3227961) (lf 8560262112390119358490) (lf 3227961) (lf 3227961))) (node (node (lf 2214846491) (lf 12483625018) (lf 2214846491) (lf 2214846491)) (node (lf 11953868503918561476612) (lf 1080966173606936634) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805324288199) (lf 1130494776672829472) (lf 135805324288199) (lf 135805324288199)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 85771236081692) (lf 1138821) (lf 1138821)) (node (lf 106113677893785) (lf 1376362) (lf 106113677893785) (lf 106113677893785)) (node (lf 1035941177349128326) (lf 981890278594658368) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1621357445551800420) (lf 1130507971215212582) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 42334217805837) (lf 702645111867277336) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322024707362447494) (lf 8486367059599694495788) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8781650092566125297862) (lf 1035940071327170636) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056439) (lf 7674755336560062316552) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 8043744270026546003992) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161132335120) (lf 963869283015376948) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 1108007568621101254) (lf 123153356193888) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3195157) (lf 8781541973183208931348) (lf 3195157) (lf 3195157))) (node (node (lf 972865490711117960) (lf 85770363502620) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823350956087) (lf 100064014712886) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269340878) (lf 1130491477332590612) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293511) (lf 8781623044573571514400) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 864785690750451719) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 1008923975550238806) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 123158993305676) (lf 120410416455883) (lf 120410416455883)) (node (lf 925797) (lf 1130531061228175402) (lf 925797) (lf 925797))) (node (node (lf 7527046286980775231620) (lf 1080956279747117080) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884478223274941366282) (lf 981879283881033772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322190992) (lf 8855446078252865290324) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147447) (lf 8559955859918876213260) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339658901) (lf 83571340247064) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187605) (lf 1080962874132480052) (lf 3557187605) (lf 3557187605)) (node (lf 123709622493337) (lf 1080990361923174502) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244321) (lf 972881979022753814) (lf 3244321) (lf 3244321))) (node (node (lf 120407060603027) (lf 981879288041783340) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935550638) (lf 131953878499386) (lf 105565935550638) (lf 105565935550638)) (node (lf 1013431976714764496) (lf 1130534358286712852) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3539291) (lf 8781623064364780814404) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074183301) (lf 918836583665713159) (lf 11074183301) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 1080990365681320038) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724082829) (lf 14362165334) (lf 114912724082829) (lf 114912724082829)) (node (lf 110620845065368920025317422) (lf 1130517868967493702) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433739) (lf 100065759117336) (lf 1433739) (lf 1433739)) (node (lf 3020201997) (lf 819754094939258932) (lf 3020201997) (lf 3020201997)) (node (lf 14698569875) (lf 1008923970986836054) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 7969714092754625363980) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47830836387863) (lf 810733701544968220) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974220161190) (lf 8855301946572114755638) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 1130493675550572552) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260715) (lf 1044953867785797654) (lf 3260715) (lf 3260715))) (node (node (lf 88521223397517) (lf 98967321772084) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 981886981804605498) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 1130494776270176282) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309935) (lf 8560289168072744091736) (lf 3309935) (lf 3309935)))) (node (node (node (lf 92919001325701) (lf 1138814) (lf 92919001325701) (lf 92919001325701)) (node (lf 56628540137507) (lf 7084369473998944649260) (lf 56628540137507) (lf 56628540137507)) (node (lf 5302214727) (lf 15435907174) (lf 5302214727) (lf 5302214727)) (node (lf 7584161873) (lf 1130534363923857512) (lf 7584161873) (lf 7584161873))) (node (node (lf 663569) (lf 116558433779736) (lf 663569) (lf 663569)) (node (lf 4228243495) (lf 12080463924) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 1008926171352268890) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 891794094777614356) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346057) (lf 119857237147676) (lf 48929945346057) (lf 48929945346057)) (node (lf 1405189058732671028) (lf 963870384271835190) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 69825498701911) (lf 1130488178260787212) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391803) (lf 7969849211738563002400) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 1080966176425508922) (lf 2080595991) (lf 2080595991)) (node (lf 116561924366530) (lf 117660629778496) (lf 116561924366530) (lf 116561924366530)) (node (lf 127008828350631) (lf 1130512368859136032) (lf 127008828350631) (lf 127008828350631)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 1105931) (lf 155653) (lf 155653)) (node (lf 6375858207) (lf 1035933478686605376) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 12885884992) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 1130531060557086752) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 756688309476966532) (lf 119856096428122) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 88859811120685952352403462) (lf 819749697295401004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 983146) (lf 7449862223) (lf 7449862223)) (node (lf 16175186152) (lf 666607513118081032) (lf 16175186152) (lf 16175186152))) (node (node (lf 14026940553) (lf 10201530392) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 8265060178308352278580) (lf 16040452267) (lf 16040452267)) (node (lf 122610110882003) (lf 1035947768177016922) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178765) (lf 6272613642368306118676) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 954848889621086236) (lf 48929945329673) (lf 48929945329673)) (node (lf 1414164371814629402) (lf 981884782378696758) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451359) (lf 1130507969470382092) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277119) (lf 8560172043696106668064) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204359) (lf 102265856778298) (lf 1204359) (lf 1204359)) (node (lf 106113677861009) (lf 112161461141580) (lf 106113677861009) (lf 106113677861009)) (node (lf 50033081294923) (lf 105560230625344) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957033582760) (lf 1130522264866586662) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 95118293082253) (lf 810740302104395800) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447385737) (lf 119858310889516) (lf 128104447385737) (lf 128104447385737)) (node (lf 12396716465226540220432) (lf 8855473095452583051340) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056403) (lf 5903624713299868942348) (lf 2056403) (lf 2056403))) (node (node (lf 46731190542357) (lf 963853891597418520) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840787) (lf 981883682867068980) (lf 3959840787) (lf 3959840787)) (node (lf 48934106603545) (lf 123153356243040) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293463) (lf 936833390257324054) (lf 3293463) (lf 3293463))) (node (node (lf 32437673631771) (lf 85769960898588) (lf 32437673631771) (lf 32437673631771)) (node (lf 96114251527134608856891422) (lf 7896071256936496496698) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 53332689952801) (lf 1130496974890811412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178833) (lf 8560262118987189125158) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 94567328940076) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 1035947772337766490) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 13691240524) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 630829) (lf 1130517868430622782) (lf 630829) (lf 630829))) (node (node (lf 253963) (lf 774702705905336344) (lf 253963) (lf 253963)) (node (lf 6862972516324592599178) (lf 94566053871660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839167571) (lf 116556689080404) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 909804095509020684) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 1080947481909264408) (lf 99516339626117) (lf 99516339626117)) (node (lf 134152566751380) (lf 8486340043499488362550) (lf 134152566751380) (lf 134152566751380)) (node (lf 123159866687640) (lf 126452293894246) (lf 123159866687640) (lf 123159866687640)) (node (lf 3195173) (lf 999906875724562454) (lf 3195173) (lf 3195173))) (node (node (lf 981886983818403978) (lf 1080958479844114476) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4362592289) (lf 8043699252721969889338) (lf 4362592289) (lf 4362592289)) (node (lf 6913040483) (lf 138000118136854) (lf 6913040483) (lf 6913040483)) (node (lf 3490145) (lf 8781587036667273412678) (lf 3490145) (lf 3490145)))) (node (node (node (lf 319495) (lf 102263910383674) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 131952670605424) (lf 99517413531813) (lf 99517413531813)) (node (lf 121510062301325) (lf 14630764634) (lf 121510062301325) (lf 121510062301325)) (node (lf 131957436235982) (lf 1130525565817438282) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 927837190414745734) (lf 102264782405656) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11611226252) (lf 864790091213045812) (lf 11611226252) (lf 11611226252)) (node (lf 117112149942421) (lf 117655798054998) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 7674737324360576057356) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279848181766) (lf 7896026204447548293148) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362526773) (lf 12214632502) (lf 4362526773) (lf 4362526773)) (node (lf 14832853149) (lf 1130514566271811592) (lf 14832853149) (lf 14832853149)) (node (lf 3260721) (lf 7305631313796454940698) (lf 3260721) (lf 3260721))) (node (node (lf 121506840682645) (lf 918834390816620598) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161600707) (lf 102263037919290) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 1130514567479771162) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 10201653272) (lf 155659) (lf 155659)) (node (lf 53330676293661) (lf 13691584588) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736550504854511622) (lf 918839885153534016) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076870068535266164902) (lf 1130507971080994852) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 352267) (lf 9060565092) (lf 352267) (lf 352267)) (node (lf 127005338443943) (lf 7527109346167288709164) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040730831) (lf 1032312) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 720650709317632008) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 8855355973274968883224) (lf 1543675923) (lf 1543675923)) (node (lf 1071961176664260774) (lf 918833288486420532) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415303) (lf 119854821359706) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326221) (lf 7969741118750436147220) (lf 3326221) (lf 3326221))) (node (node (lf 5972959257) (lf 954848891365916700) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998078634) (lf 1080963973644058678) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 105785658223678075989245982) (lf 1103500665357533196) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178821) (lf 8560181050895361425440) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 11275157511) (lf 1335435) (lf 1335435)) (node (lf 864779649611399312) (lf 963886879764824148) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 58829979639883) (lf 1035933474525855808) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960491) (lf 1130507971483648042) (lf 7449960491) (lf 7449960491))) (node (node (lf 112710479093893) (lf 918826693161484312) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044928033423917192) (lf 11543593004) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132505178595533) (lf 112158239965260) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 7010429357724455305228) (lf 1728691) (lf 1728691))) (node (node (lf 86321931657363) (lf 981868290106933272) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 1008905281033994292) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 126451891093604) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 972865486348091414) (lf 3277083) (lf 3277083))) (node (node (lf 50031738740763) (lf 819749701456150572) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405495) (lf 864793390150582330) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401054597152) (lf 1130514567077117972) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342673) (lf 8191327250706466537534) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9463472261) (lf 94567329153068) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 123156577468512) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 14227947604) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 1130534361105285182) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647199) (lf 7527082313574408159256) (lf 647199) (lf 647199)) (node (lf 837764100167843978) (lf 94566053920812) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698586323) (lf 1080980467258097748) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264484952) (lf 6272586616372495335436) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6641530511650192507012) (lf 11275567132) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228309031) (lf 105565330604086) (lf 4228309031) (lf 4228309031)) (node (lf 1558297154224275482) (lf 131949852033136) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 999907975236206614) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 864790095776448564) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953567392) (lf 8043744288718243676218) (lf 12953567392) (lf 12953567392)) (node (lf 15504007331) (lf 138002668584982) (lf 15504007331) (lf 15504007331)) (node (lf 3178857) (lf 8781695123058330501190) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1630343) (lf 13690830855) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 7527082324569524437036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 990904631520952460) (lf 15033368672) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317645164718) (lf 1130525566220091472) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 139277) (lf 8043645190834743672856) (lf 139277) (lf 139277)) (node (lf 385067) (lf 112162266251316) (lf 385067) (lf 385067)) (node (lf 9003002018649834406084) (lf 1080981565830152278) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3252619) (lf 8191291194421656813580) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 8043618171436002656284) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120705079) (lf 12214796342) (lf 8120705079) (lf 8120705079)) (node (lf 14832804045) (lf 1130525561388253192) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 7674737332057157451802) (lf 3391797) (lf 3391797))) (node (node (lf 990879889489084556) (lf 100066833285174) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8338874188302428700867) (lf 1080966172667363386) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 1130531060154433562) (lf 135805726957799) (lf 135805726957799)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 864776894657298439) (lf 548883) (lf 548883)) (node (lf 87046201075363972919820304) (lf 15033761888) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127008023044291) (lf 963875880487796800) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 1130525563267301412) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 131950724382826) (lf 1400971) (lf 1400971)) (node (lf 6715398561535624495238) (lf 105564659515436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14966972615) (lf 1008918473428697164) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 7969849198544423469064) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 8855392002071987912728) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474180087824) (lf 954862085505450036) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 999917878962176198) (lf 119855224127578) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3260687) (lf 8191237155624174780436) (lf 3260687) (lf 3260687))) (node (node (lf 119307280490633) (lf 85769021325340) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356244535) (lf 1035927978309894198) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708973774) (lf 1130534357749841932) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211591) (lf 8191291205416773091360) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 131952670539787) (lf 1597603) (lf 1597603)) (node (lf 1008911880453030032) (lf 116559507816532) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99740291233317385855918090) (lf 105561572851776) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 876645) (lf 1130517867088445482) (lf 876645) (lf 876645))) (node (node (lf 7526974222789667537028) (lf 1008898685709058072) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 954857686116761644) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178579089) (lf 8855401042256591503444) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523817079) (lf 7674512144379207122956) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525670547) (lf 83569998069784) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 98964503035956) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509781) (lf 131949449314404) (lf 123709622509781) (lf 123709622509781)) (node (lf 3490077) (lf 882809985133166614) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897477251082) (lf 918828893258481708) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144299327662) (lf 116560715481146) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123709890961569) (lf 1130522263658627092) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490133) (lf 8781587035567761784900) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 12214255627) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275619) (lf 11275272292) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 119861129461846) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833871) (lf 1130525565414785092) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187975) (lf 810731503863889944) (lf 1187975) (lf 1187975)) (node (lf 3020251149) (lf 100067638165556) (lf 3020251149) (lf 3020251149)) (node (lf 14430134467) (lf 8855419057754612645974) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 7010483400919983849484) (lf 2007261) (lf 2007261))) (node (node (lf 7822230220957683957892) (lf 8043555121041219354652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841255) (lf 8265006136212335362102) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 137997836271624) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 972891874627551254) (lf 3162411) (lf 3162411))) (node (node (lf 1279038238836817932) (lf 98967321608244) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 981886980462428218) (lf 4765294659) (lf 4765294659)) (node (lf 13134550210374361710628) (lf 138004682096662) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162479) (lf 8560262142076933308496) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1188959098322862084) (lf 1106026) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 810742502000967812) (lf 810742498040643628) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436465223) (lf 16107044964) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913489) (lf 1130534362850115672) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957257) (lf 8855301930079440338968) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 123157382692916) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 1008926170010091610) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3350935) (lf 8781623033578455236620) (lf 3350935) (lf 3350935))) (node (node (lf 2214797335) (lf 864776897476165660) (lf 2214797335) (lf 2214797335)) (node (lf 8120606745) (lf 918834387998048310) (lf 8120606745) (lf 8120606745)) (node (lf 53332690034775) (lf 1103463281961631756) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277113) (lf 7231979448788838760480) (lf 3277113) (lf 3277113))) (node (node (lf 2214846487) (lf 981886984623177786) (lf 2214846487) (lf 2214846487)) (node (lf 11953940561512599404548) (lf 102263038083130) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108608413863) (lf 1130496975696117792) (lf 128108608413863) (lf 128108608413863)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 94569274638343) (lf 1204357) (lf 1204357)) (node (lf 123705863938201) (lf 16107503728) (lf 123705863938201) (lf 123705863938201)) (node (lf 1035945575395639430) (lf 981890278997311552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621361844068098150) (lf 1130511269750145062) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 80999653353768227677749252) (lf 8855139800492854706200) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 864785693569187884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 112157300392012) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 8191327221019652587528) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 8265105198911463276568) (lf 14161240211) (lf 14161240211)) (node (lf 1369155863667130384) (lf 963869284760207412) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 1108007568553951430) (lf 123153758847072) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162391) (lf 7674755343157132083220) (lf 3162391) (lf 3162391))) (node (node (lf 118757994471572) (lf 1035913683316555804) (lf 118757994471572) (lf 118757994471572)) (node (lf 69823350956063) (lf 1080963974583681078) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610177982670) (lf 1130493676355878932) (lf 122610177982670) (lf 122610177982670)) (node (lf 3342663) (lf 7969759141945038684196) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 981879282806915079) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 117659019280470) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 13691027532) (lf 120410282221763) (lf 120410282221763)) (node (lf 925773) (lf 1130534359763107882) (lf 925773) (lf 925773))) (node (node (lf 139271) (lf 92369178263576) (lf 139271) (lf 139271)) (node (lf 90068884532267570048622602) (lf 981879284820557868) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1080978823360118928) (lf 1008922872817385556) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523800679) (lf 8781316788803793485836) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108525703317) (lf 8855473066865280729112) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557072917) (lf 98964100431924) (lf 3557072917) (lf 3557072917)) (node (lf 123159866687700) (lf 126451891126374) (lf 123159866687700) (lf 123159866687700)) (node (lf 3277089) (lf 1071961172301299734) (lf 3277089) (lf 3277089))) (node (node (lf 120409073885339) (lf 1008900885806055468) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844192430) (lf 12483231802) (lf 105015844192430) (lf 105015844192430)) (node (lf 1013431976714764448) (lf 137999044263958) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277151) (lf 7674755370644922777670) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221666949) (lf 981886979388424199) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 126455112515686) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121509793849541) (lf 14362280022) (lf 121509793849541) (lf 121509793849541)) (node (lf 110621361578709332567638062) (lf 1130525565549002822) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695883) (lf 7527091320773662916632) (lf 1695883) (lf 1695883)) (node (lf 368677) (lf 102266661453876) (lf 368677) (lf 368677)) (node (lf 1744981) (lf 1008923971389489238) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640414) (lf 8191075021639542636556) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47832447000599) (lf 8855247889082935050268) (lf 47832447000599) (lf 47832447000599)) (node (lf 135252682399922) (lf 864791192066850870) (lf 135252682399922) (lf 135252682399922)) (node (lf 9224362949183415074970) (lf 1130494775062216712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309867) (lf 1071975465952673814) (lf 3309867) (lf 3309867))) (node (node (lf 121506840682651) (lf 98967321821236) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624713411) (lf 1008908579568877626) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 1130496975293464602) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342703) (lf 8781695132953935151192) (lf 3342703) (lf 3342703)))) (node (node (node (lf 92919001391241) (lf 1080976070084001868) (lf 92919001391241) (lf 92919001391241)) (node (lf 10846928735012479320070) (lf 100067101294636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989323) (lf 131956831289446) (lf 6375989323) (lf 6375989323)) (node (lf 925777) (lf 5460866824533992112136) (lf 925777) (lf 925777))) (node (node (lf 9731940489) (lf 117657945423896) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 131953475846196) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 119853881786458) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 972858889278242836) (lf 3227913) (lf 3227913))) (node (node (lf 5972893719) (lf 123155772080156) (lf 5972893719) (lf 5972893719)) (node (lf 1405189058732671000) (lf 981884781036519478) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 53332690001951) (lf 1130491476795719692) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522875) (lf 7305793446681575456800) (lf 3522875) (lf 3522875))) (node (node (lf 4228112411) (lf 102265856704570) (lf 4228112411) (lf 4228112411)) (node (lf 954875284410613892) (lf 123158187999296) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941383) (lf 1130514567882424352) (lf 135805726941383) (lf 135805726941383)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 702645114081869848) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 105564391424064) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 12885934144) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266394278) (lf 1130534359092019232) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 756688309946753158) (lf 1080983766665396314) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 100616656707747) (lf 819749698637578284) (lf 100616656707747) (lf 100616656707747)) (node (lf 14027448523) (lf 1032298) (lf 14027448523) (lf 14027448523)) (node (lf 16175186128) (lf 5903624711100845686792) (lf 16175186128) (lf 16175186128))) (node (node (lf 14027071633) (lf 10201579544) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 918833286741590068) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748167) (lf 8855473103149164445786) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 7010483405318030360596) (lf 3195149) (lf 3195149))) (node (node (lf 5972893717) (lf 954848890023739420) (lf 5972893717) (lf 5972893717)) (node (lf 1414162721943142426) (lf 981884782781349942) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364418639) (lf 1130512367516958732) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309887) (lf 8781532972581023940640) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335431) (lf 105564391079947) (lf 1335431) (lf 1335431)) (node (lf 123705863905425) (lf 112161461190732) (lf 123705863905425) (lf 123705863905425)) (node (lf 58829174317131) (lf 1080969471202197568) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638249640) (lf 1130525563401519142) (lf 15638249640) (lf 15638249640))) (node (node (lf 112710479126669) (lf 819747501359153176) (lf 112710479126669) (lf 112710479126669)) (node (lf 92919873962120) (lf 123156845821996) (lf 92919873962120) (lf 92919873962120)) (node (lf 101553901350691461298487312) (lf 1035940072535146572) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056371) (lf 6051198665889813790732) (lf 2056371) (lf 2056371))) (node (node (lf 46732801155093) (lf 8265123213309972791320) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 981883683269722164) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769431) (lf 1080987064327864416) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326231) (lf 882793492458504214) (lf 3326231) (lf 3326231))) (node (node (lf 50029859676187) (lf 85770363551772) (lf 50029859676187) (lf 50029859676187)) (node (lf 96114251527134608856825886) (lf 8043645209526441345082) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332287299617) (lf 1130507970007253012) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211601) (lf 8781541985277836836906) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 1035922481624170540) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 119858042585178) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300426) (lf 117661971955796) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1957999) (lf 1130522266477199422) (lf 1957999) (lf 1957999))) (node (node (lf 647179) (lf 8855211858086892765208) (lf 647179) (lf 647179)) (node (lf 837765199746654370) (lf 94566456524844) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6107603027) (lf 8855473099850629562452) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 936825693675896844) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 774711505353801756) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098977826827436180) (lf 837769593363054646) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866671256) (lf 131949449314410) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227941) (lf 1071964470836232214) (lf 3227941) (lf 3227941))) (node (node (lf 8043618171440365453450) (lf 94569275260972) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532513) (lf 8265060181606887161914) (lf 532513) (lf 532513)) (node (lf 7181475939) (lf 138001460477974) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 8560262136579375169606) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 981890281211904064) (lf 581639) (lf 581639)) (node (lf 95119098552453) (lf 131952670654576) (lf 95119098552453) (lf 95119098552453)) (node (lf 990906280989769924) (lf 15033204832) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 131957436235950) (lf 1130531063375659082) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187857) (lf 837753100688637976) (lf 1187857) (lf 1187857)) (node (lf 95119165653132) (lf 864790091615698996) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510599237781) (lf 117656200708182) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195139) (lf 7969885229540465754124) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 8486322014807327686684) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421721) (lf 126456051843126) (lf 3691421721) (lf 3691421721)) (node (lf 15101305045) (lf 1130517864806744072) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 7674566195271317061658) (lf 3309873) (lf 3309873))) (node (node (lf 121506840682637) (lf 963870387090407478) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 1035930175990972474) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 1130517866014703642) (lf 131407277777123) (lf 131407277777123)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 954846693215076376) (lf 286731) (lf 286731)) (node (lf 53330676293657) (lf 14228455508) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821735768159698950) (lf 954868680830386240) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 1130512369127571492) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 9329000548) (lf 614411) (lf 614411)) (node (lf 127005875314855) (lf 8043618180232095678508) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893198023) (lf 963882477154910284) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 972852292208476168) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 918817894920978456) (lf 1812111379) (lf 1812111379)) (node (lf 7583834157) (lf 954862083760619572) (lf 7583834157) (lf 7583834157)) (node (lf 122609976631495) (lf 119855224012890) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162383) (lf 7969759133148945661972) (lf 3162383) (lf 3162383))) (node (node (lf 5972893705) (lf 963856089278496796) (lf 5972893705) (lf 5972893705)) (node (lf 1126004372998078618) (lf 100064014663734) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025195735) (lf 1130522263121756172) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195205) (lf 8781541979780278698016) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 11275395178) (lf 1597579) (lf 1597579)) (node (lf 1008894837687255184) (lf 1008922876038611028) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 58829979607107) (lf 8855473088855513284672) (lf 58829979607107) (lf 58829979607107)) (node (lf 7181262891) (lf 1130511270018580522) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552835717) (lf 954855490180513816) (lf 112711552835717) (lf 112711552835717)) (node (lf 127554691580040) (lf 918828888695078956) (lf 127554691580040) (lf 127554691580040)) (node (lf 132506252353743) (lf 1080976068808933452) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224480056518695862450) (lf 7231790286609372577804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516071190675) (lf 1008889886126374936) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550856883) (lf 98963160858676) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332377) (lf 131948912394340) (lf 53332287332377) (lf 53332287332377)) (node (lf 3375389) (lf 1071944679626637334) (lf 3375389) (lf 3375389))) (node (node (lf 50031738707987) (lf 837764099965665324) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691405487) (lf 8855301948771138011194) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025179345) (lf 1103496267847827476) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375445) (lf 8560262132181328658494) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000343173) (lf 954862086377865268) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 123156577583200) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 131955623329876) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 1130512371275055172) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647215) (lf 810731502521712664) (lf 647215) (lf 647215)) (node (lf 837765199679471754) (lf 94566456573996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916739) (lf 116556689244244) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 7010456379322219577356) (lf 2056411) (lf 2056411))) (node (node (lf 7822122132367603810436) (lf 92369446584348) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228309015) (lf 7527136373262611120182) (lf 4228309015) (lf 4228309015)) (node (lf 122610379350171) (lf 1130480481410842632) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260711) (lf 1071965570347876374) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 12080971828) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953567392) (lf 963872583295090746) (lf 12953567392) (lf 12953567392)) (node (lf 57731139264549) (lf 138003205521430) (lf 57731139264549) (lf 57731139264549)) (node (lf 3228009) (lf 8191327257303536304202) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 14630871130) (lf 1122313) (lf 1122313)) (node (lf 810742502202319010) (lf 8043591158634331406380) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 990906280989720716) (lf 15033417824) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 131407076245678) (lf 1130531063778312272) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957261) (lf 864774698050256920) (lf 5435957261) (lf 5435957261)) (node (lf 385063) (lf 116560312827956) (lf 385063) (lf 385063)) (node (lf 9003002018649834406036) (lf 117656200757334) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3285391) (lf 8781587004781436207116) (lf 3285391) (lf 3285391))) (node (node (lf 1677910037) (lf 837755299711893532) (lf 1677910037) (lf 1677910037)) (node (lf 8120623129) (lf 8043699250522946633782) (lf 8120623129) (lf 8120623129)) (node (lf 14832803997) (lf 1103509461182251016) (lf 14832803997) (lf 14832803997)) (node (lf 3506485) (lf 8781541976481743814682) (lf 3506485) (lf 3506485))) (node (node (lf 990878240020267148) (lf 1080963977402253366) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 102262635315258) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1130534358689366042) (lf 131407277777095) (lf 131407277777095)) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 10470121500) (lf 548899) (lf 548899)) (node (lf 87046201075363972919787536) (lf 1376356) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127008023109831) (lf 963875881829974080) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 1130534359360454692) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1663115) (lf 756690509505986584) (lf 1663115) (lf 1663115)) (node (lf 8486285992611741450374) (lf 8043645201829859950636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040714439) (lf 8855446073854818779212) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 7453367386077380771848) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 954846691940007960) (lf 12013707411) (lf 12013707411)) (node (lf 1369155863667130412) (lf 8043744285419708792884) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1108007568621101266) (lf 123152416669792) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3293455) (lf 8560172037099036901396) (lf 3293455) (lf 3293455))) (node (node (lf 119307817394313) (lf 1080949679992897564) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356244511) (lf 1080963973644107830) (lf 35738356244511) (lf 35738356244511)) (node (lf 123160269373654) (lf 137998641578004) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227975) (lf 8781587015776552484896) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 837764092583575559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 116559507865684) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 1080969472141819968) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 876621) (lf 1130522265135022122) (lf 876621) (lf 876621))) (node (node (lf 7527046280383705464964) (lf 92369178099736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831894059) (lf 8043744281021662281772) (lf 58827831894059) (lf 58827831894059)) (node (lf 132506252353681) (lf 963886876543598676) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 7969660049559096819724) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283283) (lf 1080947480969642008) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 8855473082258443518004) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 131949851967588) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178785) (lf 891817184522125334) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897410068490) (lf 954857690277511212) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935583414) (lf 119859250413626) (lf 105565935583414) (lf 105565935583414)) (node (lf 123709890896033) (lf 1130525562193559572) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391835) (lf 8191327254005001420868) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074117765) (lf 864793387331960839) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 11275321444) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 123159664394326) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 1130534361507938372) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433745) (lf 810731504266543128) (lf 1433745) (lf 1433745)) (node (lf 368683) (lf 7527091336166825705524) (lf 368683) (lf 368683)) (node (lf 14430134419) (lf 981902374564741206) (lf 14430134419) (lf 14430134419)) (node (lf 16779215068) (lf 7305631306099873546252) (lf 16779215068) (lf 16779215068))) (node (node (lf 7822230220957885309060) (lf 774704904928591900) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802505322663) (lf 864791190724673590) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029675210) (lf 1130488177992351752) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195179) (lf 999913472794427414) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305586188) (lf 98967321657396) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033730115) (lf 8855419042361449857082) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 1130491477735243802) (lf 1892455) (lf 1892455)) (node (lf 3244399) (lf 8781623070961850581072) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1188963496369373188) (lf 16107044871) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 810742502202318980) (lf 810742499382820908) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6376005711) (lf 983140) (lf 6376005711) (lf 6376005711)) (node (lf 7584211049) (lf 1130531064717836382) (lf 7584211049) (lf 7584211049))) (node (node (lf 270353) (lf 864774699795087384) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 12080414772) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 1008926170412744794) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 720657306387398676) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233367) (lf 864776898818342940) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120705049) (lf 954863183272247350) (lf 8120705049) (lf 8120705049)) (node (lf 69825498701915) (lf 1130484879725854732) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309881) (lf 7305766425083811184672) (lf 3309881) (lf 3309881))) (node (node (lf 4228128799) (lf 1035930180151722042) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 112163071557696) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 1130507970812559392) (lf 131407143526599) (lf 131407143526599)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 94569274638347) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 1376376) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035945575865442438) (lf 8855419045659984740416) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1621361844068098148) (lf 1130512369261789222) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 81000833945388945089052676) (lf 702645112806801432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92919941079177) (lf 864785694911365164) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192783) (lf 1080976068271964236) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023635) (lf 8560262102494514708488) (lf 2023635) (lf 2023635))) (node (node (lf 945853788618653843) (lf 963853889852588056) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1369155863667114000) (lf 8265123228703135580212) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 1777753) (lf 8855473106447699329120) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 8781587009179482718228) (lf 3211543) (lf 3211543))) (node (node (lf 118757524668552) (lf 8855473069064303984668) (lf 118757524668552) (lf 118757524668552)) (node (lf 69823216705591) (lf 100064014827574) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1103473178103300116) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 8560262117887677497380) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 981879285827190828) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 117659019329622) (lf 11208532131) (lf 11208532131)) (node (lf 120410416439491) (lf 13691076684) (lf 120410416439491) (lf 120410416439491)) (node (lf 925741) (lf 1130511271360757822) (lf 925741) (lf 925741))) (node (node (lf 253969) (lf 92369178312728) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 1008900881242652716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080987069898670224) (lf 116555346903124) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523800663) (lf 720652908340887564) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516071190661) (lf 1035911485635477528) (lf 99516071190661) (lf 99516071190661)) (node (lf 1387137825643986964) (lf 7084387493895012302902) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008925627905638552) (lf 126452293779558) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293473) (lf 891820483057057814) (lf 3293473) (lf 3293473))) (node (node (lf 120409073868947) (lf 94569275097132) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581121) (lf 12483280954) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 137999446966294) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3318163) (lf 8781560015069509140550) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 981886982677020730) (lf 13221798021) (lf 13221798021)) (node (lf 95119098552483) (lf 131952670539882) (lf 95119098552483) (lf 95119098552483)) (node (lf 112713566560397) (lf 14362329174) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332299202606) (lf 1130534361642156102) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433735) (lf 819738701776470040) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 8043618184630142189620) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 8855446079352376918102) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563640382) (lf 8781370831999322030092) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84022336846697872777953286) (lf 810733702887145500) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135252212596902) (lf 864791192469504054) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101305051) (lf 1130496974085505032) (lf 15101305051) (lf 15101305051)) (node (lf 3178801) (lf 1071984262045827094) (lf 3178801) (lf 3178801))) (node (node (lf 86322065875085) (lf 837769597523804214) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 102261695742010) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1130507970409906202) (lf 57731273252903) (lf 57731273252903)) (lf 3482023))) (node (node (node (lf 6198790635083801870468) (lf 1008923970718318603) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10847144907794593103878) (lf 7527091331768779194412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 15436021862) (lf 7449731147) (lf 7449731147)) (node (lf 7584161873) (lf 7231754255613330292744) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805715085) (lf 123155503644696) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 12080578612) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 1080983764853358682) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 1071938082556788756) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 10469851164) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 8486484158687564480566) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 1130493675819008012) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162431) (lf 7674728328156437577760) (lf 3162431) (lf 3162431))) (node (node (lf 6375596059) (lf 12886278208) (lf 6375596059) (lf 6375596059)) (node (lf 112163408068740) (lf 12885721152) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805726941351) (lf 1130517866417356832) (lf 135805726941351) (lf 135805726941351)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 92369178419224) (lf 548869) (lf 548869)) (node (lf 35736342732825) (lf 105564391538752) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736546106338197510) (lf 918839883811356736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8781695141208057757862) (lf 1130494776941264932) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 106507) (lf 119856096591962) (lf 106507) (lf 106507)) (node (lf 127004935774371) (lf 7084387488397454164012) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027448519) (lf 16107110512) (lf 14027448519) (lf 14027448519)) (node (lf 132507124957392) (lf 6272559592575707807752) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 936836693155217544) (lf 918817893578801176) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16040452263) (lf 8855355988668131672116) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881991) (lf 1035947769519194202) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244301) (lf 7231844334202947633172) (lf 3244301) (lf 3244301))) (node (node (lf 2214797321) (lf 8855392004271011168284) (lf 2214797321) (lf 2214797321)) (node (lf 105015911276715) (lf 1008906379203444790) (lf 105015911276715) (lf 105015911276715)) (node (lf 105784551419033653416149022) (lf 1130514566540247052) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 7674737335355692335136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 119858042855514) (lf 1597575) (lf 1597575)) (node (lf 123708011454617) (lf 1080976072030158924) (lf 123708011454617) (lf 123708011454617)) (node (lf 50032947060803) (lf 105561170149440) (lf 50032947060803) (lf 50032947060803)) (node (lf 16108036264) (lf 1130531060959739942) (lf 16108036264) (lf 16108036264))) (node (node (lf 112711552868493) (lf 864783497632940056) (lf 112711552868493) (lf 112711552868493)) (node (lf 127554691580068) (lf 11543543852) (lf 127554691580068) (lf 127554691580068)) (node (lf 12396716473473078771728) (lf 1035940072937799756) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 981868288362102808) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 1008905279289163828) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348761) (lf 123153759010912) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195163) (lf 891800691847462934) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 1080949680932519964) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608588390430) (lf 8265006138411358617658) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457315920) (lf 1103490770289606676) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244369) (lf 8560262121186212380714) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 94567060553772) (lf 2483200005) (lf 2483200005)) (node (lf 12013854883) (lf 1080983768611553370) (lf 12013854883) (lf 12013854883)) (node (lf 981896882577490058) (lf 123159530176596) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856929895) (lf 1130525565012131902) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253959) (lf 774702706844860440) (lf 253959) (lf 253959)) (node (lf 783720904639398026) (lf 8855473077860397006892) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107619411) (lf 116556286476372) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 972854491231731724) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136348821) (lf 837761900137103388) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566636692) (lf 837769594302578742) (lf 134152566636692) (lf 134152566636692)) (node (lf 1794139) (lf 131949851967594) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 936857579513495574) (lf 3162407) (lf 3162407))) (node (node (lf 981886983751221386) (lf 94569275310124) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953567392) (lf 918836585679126586) (lf 12953567392) (lf 12953567392)) (node (lf 7181492323) (lf 138001997414422) (lf 7181492323) (lf 7181492323)) (node (lf 3391845) (lf 8781623065464292442182) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 105560230330375) (lf 1122439) (lf 1122439)) (node (lf 99517145063557) (lf 11275321464) (lf 99517145063557) (lf 99517145063557)) (node (lf 936861435992506508) (lf 15033253984) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1080995317645164718) (lf 1130534361910591562) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1140957193) (lf 105563317338136) (lf 1140957193) (lf 1140957193)) (node (lf 11611177100) (lf 8855301945472603127860) (lf 11611177100) (lf 11611177100)) (node (lf 119311307415701) (lf 8855473100950141190230) (lf 119311307415701) (lf 119311307415701)) (node (lf 3219847) (lf 8781541968785162420236) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 102265050841116) (lf 1253401) (lf 1253401)) (node (lf 8120623157) (lf 12214681654) (lf 8120623157) (lf 8120623157)) (node (lf 15101305037) (lf 1103500665089097736) (lf 15101305037) (lf 15101305037)) (node (lf 3326257) (lf 7969876230037792391194) (lf 3326257) (lf 3326257))) (node (node (lf 720662262378037388) (lf 981884785599922230) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 8855473085556978401338) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 1130522264061280282) (lf 128108608643271) (lf 128108608643271)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 1035911486507892760) (lf 548875) (lf 548875)) (node (lf 87045020344130017658339344) (lf 14362673238) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 118211393151171) (lf 954868681233039424) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 1130514568150859812) (lf 1908841) (lf 1908841))) (node (node (lf 1155211) (lf 131950724382820) (lf 1155211) (lf 1155211)) (node (lf 127005875298467) (lf 837764095804915756) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972619) (lf 963882478899740748) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 7969714090555602108424) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 918817895323631640) (lf 1812127763) (lf 1812127763)) (node (lf 7583670289) (lf 8855392017465150701620) (lf 7583670289) (lf 7583670289)) (node (lf 135804653068487) (lf 1080983765390327898) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211535) (lf 7453367392674450538516) (lf 3211535) (lf 3211535))) (node (node (lf 88520954912905) (lf 1008892085149630492) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126002723126591642) (lf 1035927976967716918) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025162959) (lf 1130525561656688652) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227973) (lf 8560199065293870940192) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 11275427946) (lf 1335443) (lf 1335443)) (node (lf 1008911880453062808) (lf 116559507652692) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 99739700883462732043010058) (lf 1080969471202246720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 1130512369530224682) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 963862689435271192) (lf 112711552966797) (lf 112711552966797)) (node (lf 127554691563656) (lf 918828889097732140) (lf 127554691563656) (lf 127554691563656)) (node (lf 132506252353741) (lf 1080976069211586636) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007253) (lf 7305577262904345001996) (lf 2007253) (lf 2007253))) (node (node (lf 117108257235091) (lf 1008889886529028120) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388643) (lf 1080962874132430900) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 8053932132) (lf 66526426865689) (lf 66526426865689)) (node (lf 3391773) (lf 972868784883023894) (lf 3391773) (lf 3391773))) (node (node (lf 85231410240267290920763402) (lf 864785697729937452) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372719) (lf 864793391090106426) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179297) (lf 1130517865612050452) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391829) (lf 8781623061066245931070) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 864791188308672523) (lf 11074084997) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 11275157604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436448843) (lf 14228062292) (lf 5436448843) (lf 5436448843)) (node (lf 69826572574799) (lf 1130514570298343492) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81605370723245044590002182) (lf 810731502924365848) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 1080958476622889004) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 981902373222563926) (lf 14295916691) (lf 14295916691)) (node (lf 2056379) (lf 8781343810401557757964) (lf 2056379) (lf 2056379))) (node (node (lf 7822230220957885309074) (lf 7084324429206577840156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691307031) (lf 7896071254737473241142) (lf 3691307031) (lf 3691307031)) (node (lf 121510733373595) (lf 1103463281693196296) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309863) (lf 936859778536783894) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 918833291304992820) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581216) (lf 8265123232001670463546) (lf 1581216) (lf 1581216)) (node (lf 57731139018789) (lf 138003608223766) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309929) (lf 8781623067663315697738) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9739988966106397196292) (lf 15033524320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 774711505958748292) (lf 810742497637990444) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1695823) (lf 15435874404) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 1130534362313244752) (lf 1974385) (lf 1974385))) (node (node (lf 2214731785) (lf 8486367048604578218008) (lf 2214731785) (lf 2214731785)) (node (lf 516143) (lf 117659824472116) (lf 516143) (lf 516143)) (node (lf 9002984002601856041108) (lf 1080981566769725526) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293443) (lf 8191327223218675843084) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 105563585773596) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362510361) (lf 918834386253217846) (lf 4362510361) (lf 4362510361)) (node (lf 14832738461) (lf 1130531058946473992) (lf 14832738461) (lf 14832738461)) (node (lf 3178809) (lf 7969930273233320935450) (lf 3178809) (lf 3178809))) (node (node (lf 990879889489035404) (lf 100066833399862) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042086981) (lf 102263037968442) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 1130493677161185312) (lf 131407277777063) (lf 131407277777063)) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848892238331932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521223381137) (lf 15436415078) (lf 88521223381137) (lf 88521223381137)) (node (lf 963883583311200390) (lf 8265123235300205346880) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642341) (lf 1130496976098770982) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 702645111464624152) (lf 1155085) (lf 1155085)) (node (lf 8486322021408760414342) (lf 864785693166534700) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040845519) (lf 1008918475173527628) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 7674728314962298044424) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 954846692342661144) (lf 14161191059) (lf 14161191059)) (node (lf 1369155862459154448) (lf 8265105214304626065460) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 1108004270019068102) (lf 1080987063388242016) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326223) (lf 7674737328758622568468) (lf 3326223) (lf 3326223))) (node (node (lf 87971199090824) (lf 85769960849436) (lf 87971199090824) (lf 87971199090824)) (node (lf 69823350956091) (lf 100063612059702) (lf 69823350956091) (lf 69823350956091)) (node (lf 123160269373646) (lf 1130488178797658132) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260743) (lf 8560262115688654241824) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 837764098019508268) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 981902377785966678) (lf 2617548835) (lf 2617548835)) (node (lf 113813212455107) (lf 105561572966464) (lf 113813212455107) (lf 113813212455107)) (node (lf 876589) (lf 1130525563669954602) (lf 876589) (lf 876589))) (node (node (lf 7527046286980976582794) (lf 92369178148888) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90067113590792198824411146) (lf 963864885371519020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080987069898670284) (lf 1008922871877861460) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147479) (lf 8191020978444014092300) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657349) (lf 83570937593880) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 1035926878798266420) (lf 1482805) (lf 1482805)) (node (lf 123709622509721) (lf 8456700004) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211553) (lf 936853181466918934) (lf 3211553) (lf 3211553))) (node (node (lf 102814874558611) (lf 963864889532268588) (lf 102814874558611) (lf 102814874558611)) (node (lf 105565935583406) (lf 123157785346106) (lf 105565935583406) (lf 105565935583406)) (node (lf 123709622460577) (lf 1103509461987557396) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440987) (lf 8560262135479863541828) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221601413) (lf 12483387450) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275589) (lf 126455112351846) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724082885) (lf 14362116182) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438291535) (lf 1130514570432561222) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695889) (lf 7084369463003828371480) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 8043600170231632674868) (lf 3020251173) (lf 3020251173)) (node (lf 14698569923) (lf 981902374967394390) (lf 14698569923) (lf 14698569923)) (node (lf 69826975227999) (lf 7674566187574735667212) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 30238650343447) (lf 98966515908636) (lf 30238650343447) (lf 30238650343447)) (node (lf 104465887019174) (lf 864791191127326774) (lf 104465887019174) (lf 104465887019174)) (node (lf 9224371956933029675162) (lf 1130491476527284232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244331) (lf 1071971067906097174) (lf 3244331) (lf 3244331))) (node (node (lf 88521223397525) (lf 1080962877890625588) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 981886981401952314) (lf 5033746499) (lf 5033746499)) (node (lf 57731273482311) (lf 1130493676758532122) (lf 57731273482311) (lf 57731273482311)) (node (lf 3285391) (lf 8781650092559614853200) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188963496839159814) (lf 1138808) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1368103) (lf 6863008545114027376684) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 1032292) (lf 7449747535) (lf 7449747535)) (node (lf 7584211025) (lf 1130534363252768862) (lf 7584211025) (lf 7584211025))) (node (node (lf 5436088337) (lf 112160387203096) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 126455917625396) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 8855446081551400173658) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 765693303332192276) (lf 3178761) (lf 3178761))) (node (node (lf 1677910025) (lf 116558702215196) (lf 1677910025) (lf 1677910025)) (node (lf 1405158271735988248) (lf 954863184614424630) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 53332690001999) (lf 137998104707084) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359035) (lf 7674701306558673305632) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 102265856540730) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 116561118134336) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 1130511269347491872) (lf 131407143526567) (lf 131407143526567)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 94569275416620) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 1376382) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466157489704943750) (lf 981890280339488832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 1130514568285077542) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000834017446539126980612) (lf 702645113209454616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104447402149) (lf 112161729380396) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192781) (lf 112158239916108) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 666609712141336588) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 963853890255241240) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 981883681524891700) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1035951067651424352) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 8191327227616722354196) (lf 3227927) (lf 3227927))) (node (node (lf 118757994471560) (lf 1035913684658733084) (lf 118757994471560) (lf 118757994471560)) (node (lf 69823216705567) (lf 105565599039546) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 1130494775867523092) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244363) (lf 7969849215037097885734) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 981879286095626284) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 117659019444310) (lf 11476967587) (lf 11476967587)) (node (lf 981897982156300482) (lf 131955086458956) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 827469) (lf 1130512370872401982) (lf 827469) (lf 827469))) (node (node (lf 385041) (lf 7527046284777389129752) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 94565114347564) (lf 102816082665643) (lf 102816082665643)) (node (lf 1080987069898653840) (lf 1080980466318475348) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523800631) (lf 882782497342144524) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108257235077) (lf 1080947480969691160) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 7527109351664846848054) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008925627905638552) (lf 1080990362460094566) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3326241) (lf 909834881834975254) (lf 3326241) (lf 3326241))) (node (node (lf 837755303000948874) (lf 1035922483570327596) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 532543) (lf 7822338323837052616762) (lf 532543) (lf 532543)) (node (lf 1013431976446263456) (lf 137999715434518) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408225) (lf 7969930297422576746566) (lf 3408225) (lf 3408225)))) (node (node (node (lf 73735) (lf 1008908577555300359) (lf 73735) (lf 73735)) (node (lf 99517145063587) (lf 11275272298) (lf 99517145063587) (lf 99517145063587)) (node (lf 121510062301381) (lf 123159932829786) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192058063) (lf 1130517869235929162) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695879) (lf 819738702179123224) (lf 1695879) (lf 1695879)) (node (lf 95119165653132) (lf 105565196386356) (lf 95119165653132) (lf 95119165653132)) (node (lf 1531272257522515988) (lf 1008923972329013334) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1720444884563509310) (lf 7969732107153134878732) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517438318590189256710) (lf 810733703289798684) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135252682399910) (lf 117659958689846) (lf 135252682399910) (lf 135252682399910)) (node (lf 14832853205) (lf 1130507969201946632) (lf 14832853205) (lf 14832853205)) (node (lf 3211569) (lf 6272613645666841002010) (lf 3211569) (lf 3211569))) (node (node (lf 121506572230805) (lf 864791195288076342) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 1080966172667314234) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1130511268944838682) (lf 61029808136231) (lf 61029808136231)) (lf 3391859))) (node (node (node (lf 684626317392527492) (lf 1035945568885194763) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144912192639614982) (lf 8043600165833586163756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6375989319) (lf 15436071014) (lf 6375989319) (lf 6375989319)) (node (lf 132507192074449) (lf 7453115184498247565320) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940557) (lf 10201366552) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 12080627764) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 119854821310554) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 6272586620770541846548) (lf 3293449) (lf 3293449))) (node (node (lf 2214797333) (lf 10470015004) (lf 2214797333) (lf 2214797333)) (node (lf 34638576050203) (lf 981884781439172662) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 1130494775330652172) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211583) (lf 7969876233336327274528) (lf 3211583) (lf 3211583))) (node (node (lf 4228112407) (lf 918839888374759488) (lf 4228112407) (lf 4228112407)) (node (lf 116561454579844) (lf 126456722931776) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407143297191) (lf 1130522264463933472) (lf 131407143297191) (lf 131407143297191)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p41657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57413d8a7f8e421f5c3a6483f81e220f60ae806f10771c6c3f886f684a7094c36789ac84eb112c2174253879e374c53f83bd103a38ec36686cf04a62a3455c82b5107a20fc41d827501161a8c34c90ab1cde40040828e7701c6121c72e851b09fe2ad253fc6cd04a60c141d78e29069e29fa4d6c3b7060a42141da425384a62a9c3198acc903b1b3c04990b886f31164222425384ea1b3c3668dd3135a39dc12983b701c20c042cd8e3b09ea430c162c109021e4242129c9ad1cee374c03082750d9a0ef412980d501b2038417483011c76022c85490ab1c0a095e8008e6e84a70ef44d68e771ba6207413a8aa70d9e1b34352869907220eec1a4835d00d20a3414282c51c7642fc6f6810f04ae094c1e883791cce109e04a903486f310b4424842684a71c7437386e50e361b8c381810f011601841298037002e08e470a805900aa0a746dc8d931ae2039c0e7809a84af0184366816502ba13d40b9817b0b2a42f47024253877a018438d871d0dc61b9c3b786e5218a09cc1bc82571c2a094c00b50c5877a1a9419b8ca506ee0a740bb8d7084af09cc1bc82571c29109e6f686cf085a0f5c2138a8f1cba2abc0d3849312aa416c071437986ee0de4538817b0c261b7285fc0610d9e1b3435286930122071c00d8109022636e41a1816d04e6057470a871b06761b8c3b78376935b374c03082750d9e1b343528693214a15fc4d6808d0a9237b404881c7217e006c0178109022638ec6dc90c3077a43141dd834902ca0d0c38d82730dc638543a082390676011c12c50c581221b3436781c304ea035407082e9215242cc70280eb03b2364a861c0610d9e0ed41db834905d20c140b28e290e4608ec13d90898de21d3a4d6c57f0ae22a9c36686a30d32399c828851b0c662ada40ec6cf0d4a1a6440e83b5128b0edc182835c903b25144e086cf135a207c85f8e3b056a20741e74945903e1b3c4d686cd137225140e19088a1831d3c06786f10e2942fe36790b986020b2240ec81b103a1b344dc89c704ea0ef411089bb215615d473786eda00239da13ac6ed217637b2136c26d003a09d2376d0b91c0a030c05e86cf0d9a02440e181d7039207646dc8d930082026c38286e70ebe032405e86cf0dda0edc1de8312818f032406390b7847609ea4a9d0b70b2e39da376c0c9018e1b3c36680d901c20c1418090b71c5238ec73b823b0b36165c27a8953076a0d2413d874d0dda1c8485d8ded038e04240898dd31b7207cc0b08e0502de42f62d78e72a17707e46e949538192030c05e86cd077a42ec1898ded0eba07c43718e050ea6088415b81ab0346254a85dc6cf0d9a070c1108e05217307cc6e950b78402374a85ac21900fd42ce18990b1819e42be3ae90ad8fe21c32855c6cd01f20c4c3ae86e30e1a033c2388473214542a636786cd01ea0c4c3ae87630dc61bb4386873b019e429473b85970b3a084c0e490a9038637b2854c1c9039607346dc8d93214f014c05850a58d9a11fc23d90a39cba414473350a18d9e03741dd509f8d9a1a8c34c89c7137222842bf8575136e26ec29b8514a13b1b3c84dc0d5077542660348305047a0a4a84bc0670105425606a8fe5879e0eda36ec6b30dba3f94365509380a24012848d08d1bd9423e07d8080a11b1b3c366908b8122071a844c1a71bd9421e35186990832106c2498514a10b1a9434c835ca1071b3c1dd50818d9e0c241db507f875e1a0c344848b0cd941f612382490d59416e2b7905a8deb1bd43f7507b8d5e1b5283cc07b033d41de10485a8a0eb0c941ae50738d661b7a3b5c7f50ed541c609c906d8d6241b2837c205079d41b61928342a0d740e401a50698f62137a833c05504dd1afe35f86dea0cb1ebc3fa87bea0c71abc19381410685418626284dea0bf158436a47e18fc21a423d8c7eb0f61417624480e3020a0f3a82dc21d014a07aa3f4c30105851f0617f82c6897f1fa43f587c0896f12dc06b84be8483090411f838ea0b30e341c79057812608fc18082c6a0ab019c1518082a0a7159c116501387c2404a828c095091a0f842244ca58d620d0264ccc9920a2184430b8ca4a0a332b43098ca29933327c64e86151931413e18b904d8e8e412e3f8875c871f1b3c1c7477d8fe21df2824c0d70459411e03584190d86105a822c0670202063c03f50438f2e41063eb8720a07f10642f385f10d5940f61938340a077036c06f8034a073090412186ac8a271b0c289806b091a106281bc06b091a105a81ac48f089140a60338105205140ce24b80e2a063159c234502f8d361a9c28a502d88e21292815c10100ce40a60ca807ea04f151c800900ea04b06442a250238ace11b2810c5b1091212f280fc6cf17dd407603382a30101406e20284a120331e4480bc7f10f45405609682610069404e04a848d0881146628c869d0a25404636885c08b6b16d436a500f9ac615246b5500d8a2a144c361900a9ff302541ed8ff8a017121c804c06b07b21062803c48709794016033900382060202800c5b11fff12242cb4ffd80ce121c20c4ffb80ce040c03f4ff988ae12142204ff7890e105a7fac56f0da93fce18182c89fe309141614fef8fce1f1e3fa87c69fdb159c36a4feb8d561a747f4c28d06b93f9e2ff8fdc9fcb1f947f1c7f90fed3f8608d81c09fbf133426780349fbb091417f829a96bf2d7c5b0c52516c1) (ReplayFast.packedGroup 6 0x43d618c90f18de21d92538c46f0d9e1b3453880bd019243e4189875d0dc61f4c87790010926123c34290f103f2372c6e486770c5e2fac0d58d08a1e337946f18de10cee18bc52e8659053e17646f550ef9ac237a41008dba9ac307e40fe8dce94eb001c2034a71937e11bc11e80690d421a6400480f901e229c46ae8e33053a40742438603052929c607c86cd14e2414424384931cbe26a46f28e6b0c5e0a742a48a4494e303c43668a71053a0a7c1468d551ac226a43418d6f090a409c33a85d91a0929c607880690d9a02046aa89a9090a409c6b1862f1489002617886cd062642cc3ae800900c201943718dc31b8e1d4c82882b90c5e37224dfc0890116376a4d4c0f901e2359241fc23d00aa1a9434990a7068609ca230c305011e068c03480bb0d9e1a9434982e1137e0edc1dd83bd06920d0412983cf01c60764853883f21de26a419d86a50d4604746ca8d9705e207e423049a9935229d4539828d0ca229c2230c08908de018408790b301f203c4879808f0d461a846a88daf0096121424380b5207611841f550ef9bae43dc878483f85c20f3c85383bd011e43ec41f8685095602d487a8dbf1bae043c87750f585a2376c6e190f51b4543ee87b82d121f3376c0fc8dc2a1ef36fc0fc8dd6907f0b841e786a50d260d0441f8dd721e3022487850f5821e43ca853c08f03c2429a879c061067605b4467c37702ba43ac3b7483f811e0b446ed8dc300c2043c46780b1006e014c0258da3107e3572467c1e10432368c19d816d119e234432488d4a1e311bc170808f0d4a1a8c6df8dd71c12018408790ef016a02c422581e1023a366c81d816d07a210dc0ae8e0f0e3a18bc373879d086143be030803700a6012c6cd8d59107f05b441f50eb8fe21c6a874c06f21cf033c856d0ad0ded433627f81648e571f5c39549bf860a1b3c4df8285077526fe00e8305011e068c17080bb0d9e1a9434990cd051e0d044df8a1921c238246e1825301620edc1e781e10432368c19d816d1145094e3678252a1c31b3c15989fb0ca227d24dfc9c1138e19444df50cd860a420a0d1c6cf21c102ee36780bb219a023c0d190c9060a0b84870c2450599436e1a483bd21b143568268312a193068c05d86cf0d4a1a641708ab58602258e1ae83ba92a70bb403186cf019e42cc38883bd0dd60ed43a5834904f50b1685b83bd06920ed20d1d0cd01760b7471d82eb01160b3c3678963039242a46f681a3060a0edc1de83cf1ba6438403081f91ae203c437641a39c52068c70290db2121068e86680bb058a35c407882dd1c7638a411d806312c60bac04590c9059e1b3c36681a3210a0ed41dd83bd044e03844a986ed8d9a1bb20d1c0f1039242a46f682eb01161b3411590e7077a1b8c3a982b703461bb685590b31cde429437642c5a19a02ec16e8e3b1c5208ec4b181c9215237b402a90c905d6019c03f806302ce374c162834f03f22ad285dc6a50d320d748484963a176059c86690d51c0a07646f690e90692258c6b8805f21d61b8c38d8dd3058a43b60fc815ca1d743a486680bb12c635c407882dd1c760bac16786cf0d4a1a643ae8313077a251285dd0e90692433405d89631ae2017c86a8e0505ba38ec17590c9059e1b3c85d83b7060a38a485b87470dc6439a85dd0cd21aa38140ec8ded21d202ec4b18d7101e2017c16e8e3b05d6022c04790c9059e0ef41d7903501c611bc85d90b283b3076485450e781e2017c37b875d06260ef411581e121cd43a686680bb12c635c4078805f05ba38ec17582cf0d9e0ed41dd83bd060a38a411d83130eba1b8c3a3827b069e374a873cdb921c700ec0c0806e92c7435470290cd00aa432436786cd0d461a648708e2921c60ed41dd80e121ca08640ca82271ba639cc2cb834f1cee145427c8962a1cb019c03f50e3a10a4386866805500ce432486ec29d0101435686a830521ba38a286dd0cd01760b7471d823b00c603d417582cf21b5437e1e28312a1bb433405d82dd1c7608ec03180f5040a0bac167909121b70f141a490d98626413413d50d78fe21d1a86ac20521a71b3c7f250d180ce01f2867c7f30e4d433605d90cb8d9e0b8c17390b981260c0485c50c981761b3c06880d504ae0b8c862c2e7217308fc16642578d9e0354129c3b701fa0f3a05dc81d1c76094c85c82d31b2603f440e8e3b2172094c1698d93011e0b4470a8055206a02c40f08db903b237b412b81c90175095e02a8167030201fc6b840bb84a6207471d90b905a6364c04782d11c2a015405881e11b7202d4175808b0d9a043405d8dd300c207e4862815d0e3a1c7c37386eb0e4e1c440d880cf203642947338e7708e2095a80dc44b0d9a414422e84591cba3954737806508e60f4c4c68e77091e165c2cd859d09ea406a863c7f10f212636239806503fa033c38687110dc61bac3d18795094215cc202491f8fe61c3a05dd0b90d9a03e473790011cee374c2b880bd017642e4129881d1c76022c36686a30d320b14862815d0e3a1b9c39381af03620acc2a48e6720a2397428d84ff131a247c676821b0aea336a862c6cf06920d3c1dd83051c51430e3718735042142563679094a17f018c1e2827b041e1d1c3f88734a17b033c8568734a173424436786a50d320d741828fe4a1531b3c36690a18122070a848c6cf079e0ed281ac6a50d3201a41ae90a0956b)) (q (ReplayFast.packedGroup 6 0x2e543268b8ea2e702ec23e808d05e2010c36786a50d421a646e0893b1c2e18bc1ae90bb076a42744a183bd01c245bc230911d1ab60a8c34186051c4e19d469c8d450c2634b288ec06101e205dc06790b3223a1c341678d7f0dc6429c37b8d9f22e300ec03744618d9a07e41008dd91c4a1184854516f9c2e1a9434982e11c0e0a941a082d114e62a0c1b2833b1186063c6cf516d9c3e177c72b5113a226027a8b5c7f30e0945a636786cd1a222fc415981ab22cf42c418b516581f203ac71083791afd457e11d80630d9e1b346848beb22be06ac37180cf0eba1c4418d86eb077a1d2c1da9163869242da8b0c6cd1bb2378c2ef90511bc1457e3868753019e06ac15e515da04e355a8adc23b00c618bc17886cf05721d4c3aa86e30dce1d743a490b706920ed41de86710629456632686471a19455e07f805501614556167808d00c61b3c38787110dce1bac393879d0e960a0413e83490022005484e83bb036210bc06c81c90896026405b8d80a2a7022c031823b1cda454615c8749229f1fcc3aa50ffa1fe1d2a8a6c221079d44d60318e6c958f0b44167808b223e0bc43668677227a0c3418782b3185634f468191350c9e03fc1bc8ac7019e06ac2c18de9229740041e74ac7811e022c88f870f0e221b9c375879d0e9639b470e8e1f1c0e0f5c2188055158d44d6045911f1c4239646f28e6d090244d43a551498c92341a8a3ce1f1ac639b4078904ea28b07c40e680cf013a450e38687f10e05450602b80b4a27f023c02580b0a27b1b3c5f4864917c944ee36786cd1a0a2f9c0d3899ca2731b44025804d03d90de62428378a26f11f42408e56a26b1bac0d5912ea2671e6c379c0cf0de61c5a53ac7470e9e1b8c37886f70f3229d2898c6eb225f1c44067512d93520bc436786cd137e376c7178e331aba120433b8d0517ce06ac895c0cf0e1a1c4437186eb0dee1e5453aca7500e544a606784070e22449e3f18794a24b0b7416451239c721b2471a51218e9e1ef43cc511f80c6019470e50d381160bc436786cd21a611dc33b8d391a0a2f9c15983170eba1b8c3868747019e39b40d58dd8a1a71b347108e591cda12043a786f10f32101c20583d709ea397c247859a9fcb08d41664e6d847609f2568c3d708192b1e22580b486f3023c3668378956f05dc0ae4ab582ce01fa4e1c3d709fe10324a1c6cf0d4a1a644b1493b8d9e1a9434c8ab4909700bc166484586020b32230c2210b2d010e05d86cf060a1184865881b1fca212c1db83bb051a0f3c1de80bd05ee022c03486cd12760b4c42283130eba1d7c37186e70ea61c140219001020a43bc07190a903ae12140e4809b000a010415c862f1b55010e34289430cee19d46e58e6d03f20a7c6f28e11215207240214943958e2b44564493b879e1b346bb81f9040235e46c790a903ae400410c8d750d0a36240b686771276250c328893e909702ec7f282f70116206c23090cb103a0c1403486cf0d9a434c1db83bb077a0d24146884b1aee270c1688d7d053a353482e8477090636248008d8e938735dc03082f701161b343518699108a270c6c49001020a363c0718485090e361c6c2851b0c5e13fc55b484b877a1b34169800908de11dc241884501c6041411485971cd5211642588490ca22112568c65115a14476030803901ce446e0bb90e8a08b0134822400981160b4c0758008a22b414472d4fe590361184865881d017636047f290d301d6021c17883050d9e445c1db83bb077a0d246e1800920ba0b646ae829d1c113f9623090cb103a360418280bb0da21b3c36683b721a6370c87c82012152075c71b82190442368c800859702da1a14719848f0cee11a471884511215206e23090cb103a0c1403480bb0d9e1a94349881b1b020bc404380eb21a60edc1dd83491b8643ec88b8fe521f2423485481d7222a006c017834305b209ac7044fe580c241740678d5d0e2204043758fe50e3e057288bc6cd08ee120c71990011c6d43ee084810f211a376a7f2c16702da01f40268da290370c14367881b1fc943de6f090511bc5207e0878a70903702ec17b808b08c2432c40e830500d21b3c1db83bb0692206c6bb881f05a235f487b86851b1219dc52e82b313f143de36690011b1e120c100905d1a9a013c802505d80c203c40bb80cf0e1a1c4437186eb0dee1c7c462c06f0006057240fc061077a0bdc04588c513863624082881f1382038c31784851b0d271e027901c938703e423b90fa937343dc06748c58d9a07e41008d791b1e42a40eb9001043235d43428d8902da19dc462481b877a0bdc04580690d9a0b4c0759117103e27044dc89c7103619242c189c31b9e41743425119809e020240dc9c1138e206c32a90b2a22f0b4c17b808b222d43f687e84771ac9445e0758069222a0ef440f89c1138e192432a89c300121a1482e90eea22b0ef43528693211a42a40eb801b005e072410c834304d6010c6cd816d1141010e075804301360c4c889c70522231fcc3af510f812a443624280e2a1a70c14869510ba202033a538ca71019d44263f1871e985b30d461786511859441e07a83c5216544161e28df8a2070f1470051018e3e43fe3f1871094e31c4c41fd04102b91186182825308c2015404781a300d202ec36783b70776038c1de83cf03b220fc1678a70a1fb0bc44d48d6521f7033c33b90f78e2a) (q (ReplayFast.packedGroup 6 0xc24245867f0cd11fe68c5881d0d261b3435280bb00860d041a1805922ee461c6ec8ddb1aaa297441782d301e235e437180ff230a02d424484af0b2d1fde3fc87f720e520868c5881d0d9a1b3c4eb89d5104219fc15980431c2e35746ed80f1211a45dc0e181091b46370c0e4816b007604a4563918d8e321fcc37c518ba10a27048c4c6331379461e6ed862f1bc542560809094a01f403c6aa51858356160c6f451838d9a400424b86890cd14216367800906120eec40e86e92109460635086990cda19a430f8608a2fb122c07150fb85d60bb470b5081892e165a374c00906121b3c84083bd07760d2414686650cda19bc83f867f092a125c14f82a1135245f418e87610fc61ba438f90cd05d64602866c0611c6e38bc87d82012199460603083090cda125c24a8491011645c48778201211a396c6b58e131cc6042411c803d22ff0f5c00b517d9352370c17583151b8e1d846df8d5300ca1f8c01e86fb00e545ee02690968dcf11fc23d86e6a2f303ec89f5177822642328b9d17322ee35d40e58d78a2ef07440e68d96a2e736646ea81cf1af5366e6cd81691b7d45c6332866d0cde11bc4dc495386120bb4031823b12a611bc33686690baa19bc8278e6ca2df37ec0f98dc89ba337446dd81f11b7920fe6f981f31b85195e41f80630e261d3406786570505247e067891f0ea935f63f8875296fb2df46be8d80a1c303ec03e5055809e4152375c6cd1c62414471746e380c60bc406787110dd61d2c38686e30eba1b3c11d8e6d216e254c2ea834921c20ed453083bd0c9a0c6a8b2c09306021b3c16482cd22bf0b3c11a8952a2bb0ef418d515b8d9a111422c844b0072027288ec063216e0a042ef8e2ea22f033c85ad0ff216d42763f1874aa107370c6d18d5d1c4f05ac0ae4b8f81e203ac6a64b7d85b20b4c7044b498e722d0e3f186fa958f018c8b8493b8c5e387a46fc171041d1bc6366847d09021b9e70f90511c39118603080cf220205921b2c6cd08c1002602180bb06ca1b9c0048e1e88c313d427f859b1c49002636690511c3a12046e0806122ca0bc436786a50d320d7485d83b512860ef4070830108c2385c004808b1afe033c1bc870d1c421b8c33b875d06351b9e37380bb05e2010c36786cd0d4a1a8434c8063206a0d7485d83b5213a250c06c80e10602237c82884490c1a007c01883d1211a24ec6e38dc30902177c736874f0de21e64203496581f2033a49dc9bf0d9a41441de82f10d9e0d3c49d8e2f21f2376c88b85df20ba2df45a18d5d034e42d44b2493b80c60bc436790b70e8e1b8c3ae893b01f203ac22c85df17262d0c32482b30629237e02190bb12860c0436786990d4a0d741da83bd213a40d403186e706ca02ec1788dc911be0d3c11d827b0e8e1b8c3ae8929127603c40758d631b0e0a8c170917a92770bc4367831306360acc3248b4892531a8434c86830c0a45dc73247778ff21dda373c0430d9e1a9434c86e706ba0ed2373c0430dce24a449d8dc292531b9c1b2804301761b34350869911be414430689291276385a494c6cd20a21a9434c835d21060c045c78e2e91bf24ec71846e786ca02ec17880430d4a1a64045835d217642744a180d91252372470f806104760d3c85b87490dce1d5415c82cf05a20b4c7078d87214e01540588dab0432237a494c0432176250c07080d90d321a941ae909d0562022c1de836501760bc436686a120a211243068031211a24a45638dc122de387423082a3090244746ad4ac78d321a8436690510c1a1a941ae82b1158e1a1424d8379200243bc7138b8f08b2396c2418008971f177c1a78b8e9c4f0ac46e38d7709020022563c2f11c4e371c2ef8d3922a62b1c1698d769c4f1a64352835d069e45d2494c6990d4a0d7434191751c4e0d3c49444598d9a025482884451b0a116472c4e278d9a387c71390510cea38742ec8d38a22303d40788d569b231a8434c86830c0a44441868d390bb636440ec8deaa22330ac616864d18650b1611d80630d9e0ae43a987550dc61b9c3ae8749058a0c4a6e8c1f303f237525bfc7551643444418b49298d421a6434186051ba219d42ed8d3886cb45cc05d847d00861b3c36686a50d320d7485d83b5213a250c1de80d901c20c048ae8dc30c5e457c0048d7703b236ec49482cf05a236fc02a80b10442165c6e7854906ca2dfa494c08d22b50d9636686a50d2608640f0892906860d94590515f8176010c85d8943060245746e1862f01c21b3c34c86a506ba0ed4366915f2152076411090cb1aee165c1698dcf159a160c55c515f817a02ec02190bb12860c048ae8dc30c5e45cc23e808d05e21b346dd90ef20021a148af8dcaa2bb010c85d89430602038436786990d4a0d741da917301761b348ae81f904020d3c8bc90f921de18bc80086851bca19dc5ca51798d9a42348548113044208642cb8e371b6a18bc46fc16d11bd457e33b915ea2bb010c85d894306021b3c34c86a506ba0ed41de820522e6018c05d847d0842023417886cd069e41748bc917d1aba18bc00490b716fe35343a581d90dd63554388915d1352033a8bed0bb12860c0436786990d4a0d741da83bd213a40d423e82a305c245ec822917d0c5e00245418d7d85a235f28bed0fb1c1243cc6d1517b809642d489f51798d421a64341860522ea18bc71c91778cea176c5c851759732) (ReplayFast.packedGroup 6 0x206e0b782d71bba25140d1882d116e05dc0b688ce8d170b5c0b78ddd0346094c34c86a506ba206c1d786cd148a2984416882f044e088c52580e30aea125c6f4416f85ae251412982050d9a068c5228a61105a20bc36781c70386006c08982190442087445b8a4b00fa15d434585a902f205bc6a8468b8aea1efc3e187f50f8a1ed43ff854b0d161b7a16bc6cf034627dc53086a50d320e441ce82d6935b1c540674945834625144ea86a50d260d0c08f87ae928b0cdc12986cf034627dc530882f0d9a36ec0ec81c7038600bc00d81131b2a0cec6df826b128a22dc10c8a05072e432c6e249459b2a06140c08dcd2056354a129c6cf034627dc530825307220e5c5ab42538d9e068c4fb882f0da21a4c36686a504a637548bb908d038636f46cc801b03de251466d83430ff627543fa831f0ef20e0a4a2c82d116e43840b58d5684a7068c4a288b704a61b3c4fb86930d4a336c3fd87f50ef21ebc08f8343164227524a2c25302fe1eba467cd971aaa013484a807c8f5f36ec8bb8d9486471fd43d7425384a61b3c19183bd135920ae352869912890c8e0f981a302e622dc66d87fb0fea1de436781a313ee298441587b907060c8c18f88ce99b71b345228a610da2297c83985710aea15fc5258a3d0a6e16ea129c1a304a62d5e1e58a0496430c7c1c142538346094a16bc35b13d5094e352869906b627ac1b58a5e83470b5c12981a316ae37148cf8df503e6018481a86d10d9a1b3c0e381c3005e008c018811303de46b47158b2119b6392c8d7846f08fa112472051af85d6022c8834cdb9bea371436886990d4646ac2458497092a390c72385bd1c7e146c2d184ff19b546ae07186690cda03fc30f8688964338ac175808b01ea40d436680e1089239048d583071c32454c11d85d50572198c3aa866f164146ae71582eb011646ac72551ad9b8a07cc03086cd0d9e2b9416680af01c20ba418184451c96390404691ab88fa441a8cfd03516ae467c6e280610d9a1b3c0e381c303b200bc01881130392360c6d2808701d6010404d87050fe61c3c3af91ab059a0384174830308920c5c7258e410cee11f472180cf2002080472351ab8d261a9434c82e315360d6c1a18a8306c629ca8cfc6cd0d9e0ef41e681c70386076401781130392360c6d2808701d6010404d87050fe61d7c18982e905d60b347154b5796ae467c352869906b52d5e352869906b61c661de86cf0e31068e12986cf1bba068c8d583bd0e332d5c38c901ea357094c6ee81a3233f0f24842504b8ea6412c18950858d9e42120d1c1a304a61a9434c828906b1465e33b8beaa2a31b3c5478acd072e2a6a7f2c0631bb626fc11d9151216d068e12982d703463f946ec41a39bba40d436781a3233e0a348cb8a8f159a0e5c1e48a9aa32f3774170829f079237ac1df8c23232e30aa8cfcddd0d9e0f241df908596ae2eaa7f2c25304ee0f247f250358126023c17188489fcb094c6ee86cf2356094c6ee86a50d321ba61ac8b56858b018c36790b704f63f946ed42538d9e20041db82d7233e1ba46ec82ed00c64214865808f0012200436783bd206a094c1dd80e3069212442458de31bca023407c82c50626376c3b082cd0fc608d43a5827a8dd34214865808f1002068c374519f90021a9434c86cf0122467c846802f06ba0b343744b999002468a5abcb5707260e746194b5797320e5c5ab51a38d9e0eda38cc39916890b5e16b8719235a0b3c572901f0d4a1a6436783c906b62eac5a283991c560f1416991a31be946b616b87190d9e37741e491ab877e2eaa8d4c2210799469e2578684a34b0af43ab87550fc61fcc3a5875f216e39b41cc85d523430c6c3378662a0ff19bc3324719859e207438c8ddb05a20b4c6eb8d7900aa200436783b70d9e218c12980b1079e086483f88e48e330b3c40e87f885af0b3c38c881d0ff20b5a83fc7891b2e06040c28d552056379a16bc2cf0e3220746ed82d720fd465635e85790dbd41fe38c8dd710021a9434c86cf07760edc1ae828d053e41fc33280088e33465438c8ddd059e2b9471586a50d320d6c1e482d316ae360c1e281d91be91c668ca91a1234e469438c51a78692467c8cec34f1b894646720847d1c952b9604886cf23391c661a4919f1b8a018404882cf0d9e38645728e0b053a08f46af82cb214e05dc71580f105a601bc6c186f910421fcc6d28719021646441b1836718612b9684686a50d2609441a08349233e044c6d2833b15ca0dac59d51a58692467c1e451a383b2360a8cfc6cf233d46861a491950d9e37748cfc801077546561c89195073a0e4c1e48c32a33b0b2c017908ca33708d41655199807e01ca8cbc613186146561c89195072e1a9434c835b07922d5a8cac6a50d320d6c5cc51938f120f3a8c8c0910d9a1b3c4108da5025207240e1482181221b343678820a14f024436686cf007200ec6c18da51043044c0ee81c490030c2400447f98d4a1a64367800906120eec1db835d051a0f3c33281d920fe0a7c5be47b986420e741c1478981fa429a36bc17102d636640ec8d748d1b462c346863714c11a363fc918f01760e44345868d0dae0e0c3bdc77b0f121ee42a547f9a31e02ec338918b07221fe4410831f07061dec3c488010dbe15d431b8a5d149612bc3218a248ff3463c05d881d0d261a941a19177137e378c23e87f8a31f)))) (q (q (ReplayFast.packedGroup 6 0x495c828917f0a9206b40d5866d01c6175407e80a7014a46ac137920924ba0ad4708925b1c8549769148e0d24b70b448c552099be61bac6e1847f241149468bf854903560224367922f1c82397c18483bb08ea0d244a190ad1c624836175905ca2ff152436686cf06fe49440128021004e037406f82cd2419445e735808908e245fc71b82f3222d45fe7358471011245924bec0890d9e0dfc71b8093128a0c0c1649257059a38947318235047e0be4709803d12fa39ac245925a92fb017c079847123be033c2ea870f0cda1fcc24a86e522fe396a15ac1a7249a0ad44be52558966038a8afc945059203cc166915f1c3d49462a481ab01121b3c1bf9251244e024c4a2830305920b3411a823f24ae395c92a848724b7038c92cc0ff05cd495e367809306060b3401986cd0922112292ac05f1cae397c70f849501e611d417c866d24a717548ef525186fe15240d381ab0112017c366840308fe4514925849b020a122c9278e312476025422280e70072038c225809d05d24382925c47f0a92022436886cd2492025424884450892112c1e883db08da0bbc07e924d01c60c0c719524980be1b3c7188e5f0126251418180f32491451623f84030a92022402f86cd2496126c245924f1c6237cc91d8095088a03bc01c844b05de4512927c48b0d421a640498945060619a4336867f0c11492e23f854901121b4436686cf2496025424884450892112c01983d107b611b404b82ef249a48ec18182cca49b02244c6c0f31319492e02f86cf1bf638c40778093128a0c0c924c2cd1c3e08fc17c8e0f248f033c01e92458e222d0c03952439cee13fc6e952418d461a64201851b0d9a38ac6e18e371c7613fc36c8cd6a47f363c1bc8e6aa47b364c1bc8e6ea3fb391c7218d830a9247f291dce371b0238cc2a483791c6148e66e98e4b021e0dfc0da52379cba37e489b8477039a116291acdc51b92481490852338e2e033a918c37f240f18bc9029206a45f373c2a48dc8a45b374c23e8dc8a4571bac23e8e3aa44b471491250a38d9a428a914c6cd1c7e391c82885491c81489e37585491c6d489671582f71c95488e36c83a8a443112c222521f82d601c290ec44b0941486e0b5815ea433017c0b8815ea42f017c01b8072a42b13fc6e4518782de461c6f652139b0e364c2a492118c5e10d28e2c2f52389483e38687f10dee017c8cc520d889238c2905c5a3202d482602f817109fe057c821840a92cf07344b352078576190c218520585ea0dfc0098015036a10b415e512b80be44aa901c4ff08c130ce325864f186536460b88d90a26f44dc72e84791ccd480602f803d00de1bec3f18761062e47041688e2aa3ff1c3406751fd86f239028fdc3c306fe2a1a8fcc2eb05de38aa8fbc0cf22ce1c343f8875d238238ac1688e0aa15f42bc06751f5819e1c343f891f38eba47c61e2831aa3df26fc6ed91ed8476477a87bc6cd08f611fc87b50afa15e0c6a8f5c6cd08f611fc72090511c7d47a68f482fb05fa38628f4ce2905f2392a88ad1151cc5479e1e18c1ea3cb1b347158e310db2152468351e38112386c6bf803f039a02728f0c62f17a5477e860827ca3bb05dc41e51b98d9a11f424091b8a36f46dc06747df8fbe0a028edc62f1c551f7e826831a8d231fd43ef8690a3b3250c72351d782ee375a5abc09b16ae1d3a5c2c6cd0d9e2e141c9839917b1475636686cf16a2307c1ce8ba4a3a70dfc1d051d196861d82873d0e700ed473e27a859d0b2947360b880ef05da20f28e5c5d50cd921f636886cd0d321a8c0458087011a37cc6c08e310dd641441bc84ff0a3616f471985a310f947262ff866ca38f00e401d8d7f1042367a373c6cd0dcd471617e8e3aa38742b433786830bfe38bc6fc8e3f05ea03c48e0c3c3063546fe1a68e40a37b0d3471551bb8b46129a41ec05f118a1ef43a7827b0022001441e48c580be1bfc39188c4a14b120c85250ffa1fe0a025c2c6cd0d9e2e141cb8b40a37337ec8288df8a36f1c4c8dac7d70f0546ce23d80cea363442439451af8e322eaa8d6c715056e1d6e3de875aa31b46346f6519f8f2a10128c6c37f1c751e3e3f1878ea2871e1c3cd50e1a286033a85ec70f019d405e06784a7202e1c32094d18d025142b60498944a06b2d2410746f58f6a1bd27f2c05f01ce026c0388dff96861c1a6ebc10f02b9131e26385730a95365e04582b69037206c0674183830605e46ca49458d9e25123bcc7f50ef1364602f80ef03e6083c0ae81c3a2121ce20bec0910d9a1b3c0e186d1211a044c0f780970dae36540be8dbc99b71a9434c835896af1ef43844b218be61072379c6f30f55251612282ff0599233e10283ca8ddf1ef4377482f8d321a8c28d482da15a01c20e2c01b009607bc0e2482ba17a084a40dc7d70e251ed63da8dbd0312354a3dac17902ea355a37acdcd1bfe05c46b4468d8dea1eca345c6930d4a45dc84681d9068600bc00d90cb04d50b5e3fa87b484a744243ab416f8d261b3435286cf034620bc0b78a0504a6071c08982d713d60d8c1a189d485af1a9434c835b0d9e05bc41542538346298436789f702de28141cb82530d9a29146ee83b5076e0d2406a82e906020c141848ddb1bb202ec7f282cf061a0b441698d9114ba375c6bc8685138e0de4346416f928a068c36782d702de377440d868b13d60eec1a783051bb1) (q (ReplayFast.packedGroup 6 0xba41848e4703f6491216ac47301e619a4336866f0baa128c80c8946834b0264010808900be398c0d2848b05aa0ba41838309060638947238e3701e208ec0fd86e11cb639d421591a5203d39d602f80cf23be1c342ea87f120161bdc8cc8e528dc3122c23c91df0baa1774331867f1ce90b560d2848b0132398c010808912fa38dc6b082eb01e219b42ea805f0352396c8e48e25047639b48ef874b08561f8c3ab82bc835303c423c912a834b0264731808900be39ac0798471034a0384174830706120c0c7128e471c6e08ec0fd91df0baa198c33782d522cd069604c8e631cd611c40d481a51c6e358437051418636413485b46e18cda175404c8e6308e203cc044805f0dc2399472d91c91c4a0bcc8f64e6588e2017c1eb8406928f017c20341a58cd219bc33680991cd603cc010808900be1b3c049894505920b3471282cf004a08fc071868905ce0bb48b3861f014606944a341a98132398c73580db01ae125472d83d72282391c0d48e371ac23992900d0b70e8e29d488bc7f10baa1d748bf86649ccb026473183d708e203cc010808900be1b8420385d50cca19bc1758471019e1c3438787f10fe61e8c3aa8e648dc3398c23880f30112017c3ca87e30e220bac06741a98d9e0eec1a48e6b01e6022402f8945059a389411a823f1c2600f403986f70fe21b8400b81a9222d450604c84951cb60f5c06b80db08e203cc010808900be07ec15a8e3705ea033c386870f0e221fc43f987e30f461d543ca84070baa19943378e658946112c214844d08a20aec7298d8f0ecb0b3c8a042b580be1b3c4a282cd1c4a08fc17c92471c25026604486cd03fa152404c80d901c20ba41838309056a1d949148e411c321124078898d07a2497472485d50cfe198a3b2c2b509360264181830705d2038406c854903fa008404486cd1cca4144222844907a2492c0788765095e48023b2c05f0cc6175492e87651c39497602f847f2262496e02f8795080d492e2a481fd0112017c91d86eb01ce00e423f92449ccb0c0c18382e901c2017c7188e1f01e208ec3b286610cfe39944c68e572016393c01f875380e61bdc3f8875324130b5415b498d81e211fc2ee912a8ecb08ec36786630baa09f48ef874b0b021f8c5f887570f020adc18683a4856b026418482e901c203642a486cd056a48a47208e43088a112422583d124990ad604c830705d2038406c854903fa0084044805f0d9a0ad43b29051088a112422583d107b626342ea86630cde482472c8e5101e211fc01f9245a48a033a904c1fd0112017c079847523b3033c38687f122bf1e8c251498d83fa02248af8e5901e226328afc1fd0112017c0798475249a47b470e476580be397c70f80f308ea08ec06791df0e1a1c3c2ea87f10fe6198c3ae87550cde0c5c31b82bc813315240fe808900be1b3c04c915f091619a4336866f0baa25f441b8e411c620edc07882eb077a0c6c3b087650fc61ef43a587151cda033c70f847f2392395a41bc6cd106d457e01086d10d9a457c8ec8095088a112401383db01c611b407e85bd24031b3c5de8575176d47668af866d0cd202642a48e4123571a242f78942a2bf02648af854903fa0224367846f092a124472b8e411cbe0eec91780f30692043c27f82eb08c1457e2a481fd01121b348af86690cda46ac04a844524ae11242258e330dd60f4492686890bde43ea8d5ce411cbe38c40798475012625148b28e1ea2bf022436780db08de12447208e5f22be38c204cc54900421b3404c849b091619a433685d512fa46ac4118837812a112401392509047122c4be86cf24b620dc071806900d6460441148378d9e20da8d5c54903fa0224375923b08fe039c177912a92fb1b3c04982cd004a492a04cc3910da21b3415a82b105ea026404a9051092211142248669089600cc013801f07a20f6c33780e308da039407e80a7235609bc9048e0d1b8e37e40b8920081330ad417a854903fa0084044805f245e397c08780f308ea033c386870f0e221fc43f987e30dee1e8c39387550f2a1d2c0d780990cd219b433785d523b2395c8e48e1f06a208ec14140999cbe03cc06d80d7228a026415b42b58a9207f404486cd056a25f404a8491004e112241bc08f1b0e0b8c1698836a4b738c41c886cf020a03fc6fd83cd24b3361c171925585a647ea928c6cd012a4954222524b8d9e024c16482cd01c608fc92c520983fa022402f847f249a47dc6fe51d988ea03cc02f84a70ae6102a8a2c05f000a01ca04cc1c90da20b3c04c80b1016e015c23240999cbe11d436886cf08d2361c04c8bc90aea12824bec54903fa022415a92570dd6492c8a242b59cbe11d49244021835606b415a802101ba0c244be8e468043373c04486cf0042391c1dd83b706920ef48ec90ad1c6e03c40bb82eb118a41743de846f0eca19a48bfc66f06350086367837f12fa38dc012802105990ad60d381ab0112017c8bf82b5093648241748309060647f471591eb01ce00e416990e10135482615a848b0d9a19a49048095088a1124259802701c5482615a848b0cda17548bf85490356022472080f1128642b48e48e311cae0bac4c6c47f22550ad68bf80890da21b34928809509221114224844b07a20f6c2368097056a0ba418491fd131a48a215ad251012a1b3424884450da211241ed846d07a2007c01380330896) (ReplayFast.packedGroup 6 0x1b8433b865b1c5b025402f86cd1c36191c7164e1b812a017c3668e1a9c5b129c2518573089610141e8844697d3191c64243a583fa02241bf80f105ea429402f80cf17d21c4c36c87d70f060ea41d286cf06d62fca70dc94708160f442b9921d088d2fa685282f500be033c38987d70f061c443f187950e1a1fc43d187030d9a414472e8be90dc2394a5f4c0950d9a48f47378bcd85a612144cfd2211a7920de0788021013206b441b899f17b6025436680e108920f6c1e882e920a242940fe808900be033c38687f10dee2fa492e85df2332386a4cfc2b107220c2a41bc0f1035a00844cf8bdb05ee1b3404c9051012a42940fe808900be033c38687110fe21f8c38187a30e962fa441b8e2d179a0de47fc8485088a1124225802707a2038c92d81050bbe478c6f84e2da14a126c3428bdb05ee022402f867722d2351a41bc74b0f2a025436685750dc22f342428837088a112401383d101c6496c25886510c9a34825f4cbdb1c7e387400486e2979b0bdc02f86cf1c42390c11d85df07760d24141499f804202640d681fd01120dfc4cf86d90d9e2fbc34c86cd20a21a843068be90c8e2fc43428837890a20da4cfc99f01ce03cc91e499f9c5208ec17a86cd012a429402f80cf0e1a1c3c3f887f30dee1d5415b8e4f05a60f6c6c9845d088d1b8602f80950d9a15fc2ba840509420f442258446835b00840d686e1133742b40218e2a8dc300840d68bdb214a07f40448bcd0dc20ba418092291c32177c078912a8dc32f3401081ad17b6026407882f10d9a025436782cd0066111c2258449090a0b24167869920a21a8430690a503fa022402f80cf0e1a1fc438187a31a7a1b8422e80af0d0a267c2ba899b2276129471085df1cb1266e324864d227a069c4cd4bdb8176392a5e6c1ad0d9a02648288021214a07f4044805f1c76385c71582fb179a03c48988278979b008471d8e1705f6489c04c80950d9a0384222844908960f44926924a84f31d2c17d86cf07760d2488e41ad8132025401090a503fa022402f86cd035a0384174844907b609e48568e2d007e03c492242798132025436681ad01c2112401982e90d9e09e416580f1059e008434c86cd01324144350860d012a11241ed8445214a07f4044805f0d9e1a8c067870d0fe21bdc72786d9133e126c1bc915b17de2fa43238bf1095e2f6c2b9851b1799456e044805f019e1c343f88703012a1b34222844b034e02848ad8d7f0bbe475a4cfc6d10d9e11b434280af133e069c5f78be90c8e2fc2727c05f2332395213cc099012a1b340d680e108920f44222844b05d200849138e3b249a09e4073923a835b026401090a503fa022402f86cd01e206b485691c5019e393c7fc920f1c59393e8568e33214a02240fe805f238a033c38687f10f4638ec36c86850cee351c4d3c635094506b6010839123d21a64366809920a21a843068095214a07f4044805f0d9e033c38687f10e0606b436c827905920b340198449088e12144d381a717de2fa4323868517e134f601c809e934f112c167805f019e1c343f887030d321a8430680a10dc202bc342899f934e2694323899e8dc335fc6c285df225509e636c8021214a02240fe839123d2017c06787150f7a1f6434c86cd01324144350860d244e385c2ef8d3d0c6219720d6c09501121b343678e3b05920b341678033047e111c70a844b203600f404f8d928133152401090a503fa02247338099035a38c413c8e41060a2004078925e84f315240d68e3101320ba40108e67214a07f4044805f06fe1b6407880cf0e261f5c3c18e52835b026417480d90042152473390a503fa022402f8301128a390470f86d901e2033c38987d70f0606b41a583a8835b0084852808903fa0264174805f0a9203c4067870f0fe61b9406c89451c3e399c1808e410db2038406e86e1035a475c2ea916d2016393c01f841d083213d41e8801704f2118491751d7819e1c543de87d90ce2197204cc0210a92399c04c8e3105ee42940fe808900be475c07880cea3af00842a48e67013238c417b86cf0e221f8c3a591d71c820eec1a491a50086387a8ebc7130fae1e0c73382f703fa0dfc36c8e53877e0e9204cc0210a92399c85281fd011203c404c92508dc300842a48e67214a07f40448e5f01e61b848eb8e311ca63904182880124bf1b8c70f51d7a14a02240fe8e5f01e6017c17480cf0e2a1ef43ec8e670602390436c86770cb618dc8b346e18a92397c07980211cce42940fe808900be475c9288e3105ee033c38787110fe61f8c3aa874b24be1b840218e40a4bf0bdc3678e1f24be39041dd83492349497e70f823b05ee02241bf9208a4a3017c3678093128a0b3470f8025006608d417d91df0baa10648b651d78a92397c07980211cce42940fe808900be1b3c24c8403013238c417b80cf0e221f8c38f8e5324520eec1a491d7245d469602f90b69ca71524370ce671cbe0dfc36c86850d9e19dc5f841a58696387a04cc0db0042152473390a503fa022402f86cf128a0b3470f823505f6033c38887e30e9609ec1a483bb245e0d4472040218112017c36680210132069404a90510922111492b84491cb6112c71b83d107b6394c01f86e11cd60de46c780e7203e0ba41838e2505a608ec15b807316861d5a80fc09509221b3422480271ceb494433446e18112017c079847305aa))) (q (ReplayFast.packedGroup 6 0x17c92943a583f602241d249a78926125c72e48638e820bd404481fb00be033c38887e30f2a1c3c3f9837f00421b3443189a70b3613d420287550112005431582bc934f1d0417a808903f6017c067870f0fe61c9c3aa879d10c6444c38687f10f461bdc1bf80210912397c8a282bd0cee269a902d16d23d9444e1bf82f503f6022490348638e820dfc010911310c6399c24b83070cd2208c8fec66d0bde1a22889c74105ea02240fd805f019e1c443f1874b2226387c8e7c34b216d444e3a082f5011207ec02f80cf0e221f8c3ca870f0fe61d54393870d0fe21e8c1bf8021240a473c88948638e820bd404481fb00be033c38887e30f2a1c3c3f987550e4e1c343f887a30dee0dfc01086cd0d9e48148898e0d080a112c214845109ea485c43182bb0b360b3c06b8497016a364a8e7c05f0d9a3834202842909ea0af42cd823b092e38a2889c05f0d9a48a472ac489092e39ba706c05f0d9a10148e784a08e8307ec01080890d9a1b3c3a08421012a414424784450892112c01983db23fa25bc92b82cb059e39548518e4d08ee00fc22c91131c19395624084731caa48f4727803f1bfe027a4b7c6cd08420e440d086d10dd611cc7198379200236040f58df3079a07341e1896ea3fb1b34247859b09ea025422483db07a241441c8805f23fa251492b91e9019e1c3438887f10fc61bdc3ca8e4f243a48c470e521d80be10128fec6cd091e165c2ce809508920f44222844b0842017c37590870f221e543f887e30f461c4425080cf1c660ba480f91c48e8307ec01086cd1c9647f43a0848108ee11f49158e5f0126251491690010de20d448e68dfa8e8347f417e81fb0042022402f86cd019e1c3438887f10fc61e8c3ca871f0e8242b4718921d1c5e124c6e1859b021e13d4283815f02f238d290ed0ad00be1b341eb9087091238cc8ebc677094e473c202508780be1b349144741a3fa00848ad921d004207ec17e808900be033c38887e30e3e1d04711c05f0d9a38742498dc10b36043c27a850702be05e4711474181260bf402f80cf0e1a1fc43ae83910d9a1a9434c86cf0e820374070859b2462141c1b0908705960b3c18983170e32191c32491d6a10f1c443f1874b00be00cc11a827d0baa421a918c0930e221f8c3a5870d0fe21d7417e805f0d9e383416782cb046a09ec1a88dc69c1b0bf43668313062e0f0c33b8df9200239623a0c0930da21b3436782c9059a0b3c0128235047e0b9c3a084930b36165c071897d0a0e03f42e047418e1a1fc43ae874105fa383401e825b0c720c5a90ec2fd011207ec02f80cf0e221f8c3a58403243a387c8b6828106a2372290ec08900be033c38887e30f2a1b341eb921d244e0384914c59b09ea1012913c0930e1a1fc437b805f0d9e0b3411f8e07007a01ca90ec3d70126017c06787110fc61e5436686cf0bbe103427a859b01c20b34907c23523bd456e17e808903f6017c06787110fc61e543668e311c2e483c717849322b6370a907c05f0d9a0f5c2ef840d1cca13d471984890b3547f60108e4b07221b3435286990d9e38ec7338093128a38a48fe8471085639bc1b08dd320021c6408783511c0a2d140d38d90a3fb38ec04989451c520e448f481fb0112017c36680cf0e1a1c443f887e30dee1e548928e5d0926374c8adc59b021e0d4427a8460a24b0f5c049805f0d9a1b3c202807309ea00e401e859b1b26385407091249c9707ec044805f092e456c8568307239238bc8c28e4b0f2a1f8c38882ef019d456e36684970b3607ec177915b230a141c8988e171c6a370c0bc91e386a220f28c2d1691cae38bc238924f1cb145a6201847908e638c49278e5ea2b7125c0fd808900be033c38887e30f2a1d2c725913b1c5e436c18191caa2771b3424b859b09ea07ec04491311c2e0e946e15131860619a433685ed12fa1a2286dc05f0d9e3874717809306060b3411a827c9c971b3424b859b09ea017c5f283d708092f962018e31249e49221d2c10f01330d4423040218d9a1a8434c86cf0042026473b83a520a2396c5f290db1ca6391c72581ab00860024712860d13eb177c4fa4e4b9cee392c17b84810112017c11d85df23bd394e86d808903f60dfc72950db81ce03cc91f4e539cee0bdc36690511cb6120404a805f019e1c343f8870322562fc47358379090a267c6c74bf18d9e126c33b868517e219445f54be58042026473b86cd074a414472d8481012a022471b89451c4a0bec2ef80f1106e391c0fd86cd20a244ac72d43a581e20e925e6c60d0bbe2f921d2c021013239dc731847d074a391c41b8e370c5e2f34725c0431c492f3601080991cee20dc71b808903421b3c0048a610dc646144fb483780be1b3c04989450602207471282cd07760edc16782fb0ce308d486d43a58042026473b847d0112017c0fd82fd019e1c3c3f987270eaa1e741d290ad246238da1d2c021013239dc23e808903f6017c17e80cf0e1e1fcc3aa8e25074a38dc317837f04760af21d2c099004239dc23e808903f6017c33881ac85b70bf41ce864d050106b604982fd0d9e459c16782cb047e0b6c7094099804202640d68837074a2f3407380f3008647f25e6c1ad0042026441b83a517b60bdc04a90a503fa022402f86cd019e1c3438887150fe21f8c3de87030f461e543ec804324521b847218bcd23f9267e169899e8dc3) (q (ReplayFast.packedGroup 6 0x44040af4951893610fc227895105d219a433686890bda0bb470e49518576113c24d843f0d9a1f7c71f871720a211c472047df80be1b3c18483b7077619a433683bd069219bc34485d50bda1f7c70e4717887e0084366844f0b360aec044805f1c7e141c6e28e4503f205e4873443f80421b34227859b09ea165c15d808900be10fc38b895117b6010c2408bf10f360bc40f8818913eb033c38687110fe21f8c37b879500e2001c202495188061b3401085970b361a6435183070cd219b42f78be70d111c5e21f8403089e0aec010808900be1b3435086990d9e1c5c5ed860d0902296c17887950fc61c4406781f103561e6c0048951200227d46f849518d32100c350860d1c421a142ef8b488f371b3452c4717889e100c21f8e610e2e11e401086cd0b3613d415d81a10da21e6c18483031c86390471583792002360c17181eb1bea073416989508f37100c730805f0d421a6436786690cda19bc2ea86090cfe390c72883b708120ef43cd4e618d421a6417486690cda182433f82ed1c411e6e3cd831b0f0e1d9a728c3d107ae2f1c72f4bf19c8616b47224717887e100c01086cd089e166c27a808900be1c5c5e6c0cf0e1a1c443f887e30dee1e54202800700e51c5e15d80210d9a07c40d587170612296672190011be91c5e367918113e110fe3668021089e165c2ce859b09ea0aec044805f08e610fc8568a5917b6010c71582f70cee129c3d387ab0fc61e1c3ca87170816033c0d58bf094b30c1c5e6443f88e61b34010844f0b2e16742cd84f50576022402f8e4d17b60bc452c81ab019e2ee421f4a598d32100c350860d17e22962726c47300be2f341748309060638ac70c823b1c1a10141e883d7178e3902706c7910f321fc43de87a30e9e129c13e866f0baa198a5f7d0ad0d9a165c2cd86990d4638cc5f3c5ad0a2d2f3623986690cda19bc52bc5d514ad296e24084030d9a166c27a805f14b60f441eb8bc722da102a5e3c6cd14cb02542244a5b8902421a52cc481227a295e2059019094d10fe24084030d9a1c3438887f10fc61e8c3ca84a1080a102c22583d1087e45b24cdc66f0d9e2fbc3268b48889f0aec01086a10d321224249849717b6113c71f87530d0a010c00486770c1a296452e865114c9113e15d8021092e2f6c24984890d421a642278e430d0a010c0048e210c1a177c52b8a590c92296a227c2bb0042125c5ed848f091211bc044805f0d9e266c17b8685178e010c720862f0cee2fac0d580cf0e1a1fc43d1844f09452f1e010849709121a1415d8bdb13360bdc247849308de02240d0805f0d421a64367860d178e18bc5dc80cf03562d245f7864d17d52f1e02f916d21a52ee638887e30f2a1c343f887a300be1b341eb91d69337008424b82bb1336008424b84890d0a0aec5ed849308de038406d81a10d421a64367860d11ca0b241678a9103562fc45a4c6cf227a2f9a548c2f10112017c33b916691cb017c0368e170bbe44b2431c03907ae114404e87070e0a1f8c3f987950f4a383215dc0f105751d4e24484931cb1108e72f8e6f0c5e108a3a0c7270eaa1e74889442388061a8434c86cf179a388215dc0210d9a1b3c3a082b105ea0dfc15d8421012a414424784450b2e108c4318753151211644728e73012e0b4c851865505c62a42544c49b08ee428c4b3c30712cd1d4e04a86cd0042123c22483db20a239340448e1d047600fc02f875290c7108c01082bb091e1d041bf82f5090211cc431830d060e407c4b3d1fd0cd10c3604a86cd091e11241ed8597088a0dfc15883910d9e259c1bc9001095e0b8c1e68bb915120c345cf496785ea017c7108e51007e01cc37b87f10e8e473a431c0950d9a008424784450112068436886cf203648f473790011c0a07ac4b344238d9a008415d848f0b2e16742cd84f5012a11241ed83d1088a112c828874105ea07ec044805f019e1c3438887f10fc61c0c3d18795243a393401f84a108b20b4c04f42bb8e8207ec010805f0d9a218c237859b0b2e13d42ce89a70576395c2838dc91cc2043c0bc815f0e361fc439a84230e32399c23b8e5f200237ec1e182148e330c1c8e444239b920bd48f18e1e857700843a08863134e1b3423785970b3a166c1bf82f503f6022403686cf08fa11c4211842b178e1c644729137179239bc283871b0e42400425787f10fae381437a8beb0e6a1d6410a830d057523961838b488e331b3423785970b360e4436686a50d321b3c739850706c21c645d583cd044e40044728dcb02f239a2739c3910d9a1b3c72c90011bf20f345d0c3c317552d26334866d095e39642f68688934f1b3423785970b3a07ec02f847908e6397c80085ad1bf639840c483c300ee2d2410a48638e820bd40fd80210112017c36680cf0e1e1c443f987e30e4e1d543ce871f10c6269c8898e57092637242cd810f09ea141c0af81791cc1269e431874105ea02240fd805f019e1c443f1871f0e1a1fc43ae839100421b344d3859b09ea2f247398e2317420e946e44e73860e19a433685ef2306470a5e4c6cd134e166c27a805f1cba374c283810f02be05e47394ba18d9a00844d385970b3a166c27a874105ea02240fd805f019e1c443f1874b0e3e1c3c3f987550e1a1fc43d1837f07221b3c711823b057a10a41d28dd3228a198c337902d1b96400425783cd17922e841cc90b6a28b) (ReplayFast.packedGroup 6 0x1b3438887e30f2a113c27a859b1772490a15dc2b50806126c01086cd12ce0aec184918114210aee24d82b512ce1b3415d81fb2176166c2cb84f50b3a393215dc08900be0aec17580cf0e1a1c443f887e30dee1e543a5862b06fe386485b807300ee001c202815b1b8918ae01086cd0d9e2ed215dc2bb05de0bb470c42bb856a022402f80cf087e495c18191cb057510fe044805f019e1c443f1874b0e1e1fcc393870d0fe21d7437b80211c2e38ac38b80730baa000c0028663036a09ec337839306350ad624d80210d9a0ad4856843f00861a1431581fb21762f6c715848f0cee1d96720862f1a1118ae01082b5215a10fc021849b0d0a4894044805f0d9a033c386870f0e221fc43f987e30dee1c9c3ca8765210e0dfc5ed86770c563422843c0210112017c0da800300e535863248bd48ecb126c34286cd1c5638ec33b8d111a121b643288e371cca123c718443f892e35842488497056a42b4070805f0d9e10fc1db83bb077a0d2422e82eb0112017c06787110fc61e5438f90ff0eca41746e747658eca485222ec4031c6e38c46e183d7219a13fc3929143080910fe248849701ae038406d80210112017c21f82eb019e1c3438782bb0fe21fcc2ea86f70f461c9c33292170cde129c251844b08ba398c723845106fe363c0d981c90165117638887e30f2a008402f86cd210e39041eb91db080910fe2488497056a42b407080210112017c3668e2b087e38da15ac403093600843508699056a1a14306845d20ff07ec5ed8bb98cee2a463668d111a121944682445d856a126c34280210d9a1174523d0c9001219dc523445d856a239422e82b10112017c06784030d321a84306849b0d0a41fc5488e251c3238a4247837f177245b45a4507f856223940108a911c3247847144a918112017c067870f0fe61c9c38687f10dee00840d0871700e6177c0018bdb231a06d2472d1e905e2432222ec0e101b61b3c0d0849b056a239416482cd047e0b9c16780330806022402f80cf0e1a1c443f887e30dee1e8c3ca845d09322a448928e6688bb1b34223844b08ba128c33b8e4e91cb100c34c86a10c1a1a144728e3a856b038402f86cf092e0ad406481fd217638941db83bb077a0d2437d92011c6d1bee07080db0d9e0b341648235059e436215ac49701c2022402f86cf056a0eec1a486fb1c4a0bb406790b5222d1bee37d82b121f61bec07086cf056a0eec1a483b7077a1244044805f019e1c443f1874b0eca469470f47658112017c06787110fc61e5438787f30f3a1c343f887a300420f5c7328435080a175427a866522e219bc15984a70b3a2f2a37dc6cf01c20ad41db83bd0922036c044805f0eca0b34164823f059e445c1768e1f1c0e00f403986f70df61fc43f187910ec2399418e85d520fd445e07080db0d9e0edc1de876505920b3c02f90b28ecb017c70b82ed019e1c5c88b870c856b125c07080db0042022436686cf0eca391c15a912c8ecb124407080db0112017c367876523ae0b3411f91fd1c32382c1769246a3fb0084044805f0d9a10fe17780cf0e1a0aec21f87f10baa1e8c332866f094e476e2bc8c628ecb124406b80e101b6022402f82eb019e1c3415d87f10baa1e8c332866f094e128c843844b1c82114422691671b061d9471e51d78922022402f8e2b05de033c21f84ff1b851d4e3a991cf23ae476c8f191e12295478e72184871c7d478636686cf06fe1b645ec51dba39e39bc2438e5ca3af38cc2438e2ea39f122c24a8e58a387125c2458e6a9c6b13d402f8e2f0a0e370c71a810f02f2057a8a5c6cd0d9e396c71b8e7720a20dfc8f08e629ca700840448e771c6e394c8898e62a25b1b8c71b41c383860852889c3d7242143fe202801307ae05946e44bcb8d9a1b3c5ec8bcf0af22f2a869d0ad0d9a1b3c36c8bd91a1a0dfc31486ea9ca338fc7178e511cad42ee0fd81fd1c8d421e01086cd0d9e10fc1bf857917b10aee38887e30f2a1c3c3f987271cca251c15d8e40906f20dc71b502da1fe033a80dc2f3216d220e366809323b6220a80cc6cd08de00840d086d1226e39641bc900103d648dc4bc50178db2318a728c37f0c5a2f4a5f3c79317cb1fcc3ce4445812a1112227c05f089d2546366847508e244523acc34b05051c5e02f80cf0e1a1fc437b8073000a477a2c5c6d90b151b8e1bf8bb4889f100c202840b07a20f5c5e3916d1ccd10fe02f870f0e221fcc3f187270f2a101415dc1fb0042022400983d7036a0dfc5f2402181e20084367844f0dc60aec1828043076e19b42f79183079d0aee37190ad087e113c15d86cd1c7e414438c91f923221c5a371c951087e1b34010875917ce1b8c80090ba8dc7191400480890d9a388472c8dcb20a207e472f847d0dc645947194be78eb2191421f82bb0d9a38fc5f3905123211d664a8843f0042113c15d8bdb0eb21ed471082ed0fbd1ed65ed83090d9e0edc366914a8eb3008415d844f0d9a166c2cb8951087e167427a808900da386471f8e4317e21e6c8289131200243ec3da81f11c82371471587170856043c11d92190e361c843f887d70e6a1d6410881a70579254622782bb12a239445ed847700860bc438b4e518936259a4a8c49b0d9a008422785970b3a0aec367895117b611dc5f3868505e2002433b8e51035627e2728c67708ee022402f901697cf47a438b4a59819e))))) (q (q (q (ReplayFast.packedGroup 6 0x38a470b87df14b6405c71247df81c2489a227c021017209d421f86990d42100c3068a470112017c8f480cf0e221f8c3a5870d0fe21d743678a5717aa024c4be80d5089e19bc8b3831b059e2e141658349046a09ea227c6990d42100c30680210d9a1f7c2ef844f15211f7e01080b9087e022402f80cf0e1e1fcc3ce870d0fe21bdc3668e4f1ff2399c1eb87de97ab100c36686cf1c7644742ef8bd1073a341a52bc021017209d421f86990d42100c3068a470112017c8f480cf0e1e1fcc3ce86cf01b60384244848514ae1b8e16686e30591295e71d8e530bbe479221fc6990d42100c30686cd1c421a1473785df089e341213ac0b9148e022402f843f04ea0bac067870d0fe21bdc52b8bd51c7e386411d91451c0f402c8cc8e3c97ab022402f80cf0e1e1fcc3aa87270172473c01086cd0d9e0dfc5ec885d036a06cc00881c9056e0b3c16982d117aa017c06787110fc61d2c38687f10eba42dc8a283992341295e05c8a470112017c13a82eb019e1c443f1874b0e1a1fc43ae843f239e00847108e43047642dc8a283490cc62e148bf42758172291c21f91cf04ea38fc3b2d1311c5509d63b280b9148e10fc8e780210112017c352869905de033c38687110fe21f8c3ae874b14ae1bac70b82750cde2ee618d8359170909d6044805f019e1c3c3f9879d0172473c01086690cc603548a284bb002a09d2523c1fb03e21e6c85d443f887e291c17580210112017c36686cf019e1c3c3f987270eaa2ee470c837f10ba06d40d9801103920adc16782d305a22f566bf91571c0d2ee638887e30e961c343f8875d0916017c85b8e6d069217542ee86630cde19fc18d8b851c91291e05c80210d9a1a9434c86cf1c860dfc1ac83c9170a2e9221fc40301721d94245924f1cc238ac0fd843e8fbf10bc22584ba8ecb02e43678e211c66390c17c809306060b3416481fb0dc708d416790b485770c044be42b5a00e19bc32e85d5083902e601086cd0d4a1a64367849b017211bc066847308ee11c44a890a315121f7c15d90511c82387c15a8e4a857711dc23984712146254401086cd0d9e38fc72b92570dc625ba15ac3611b920dfc1a88b408173126c01086cd05761a1405c8043148d02e624d82bb0d0a0ad4010808900be1b3436790c9017242b4912876503f6033c38887e30e3e2ee433b8e5117aa452c1bf8e350b352ee615d80b9215a4894044805f00420ad424d86850eca07ec067870f0fe61c9c38687f10dee068484340b9a0fe0aec8f4849b0d0a0ad4010808900be1b3c05c8bdb1c321d9433b8bb9012617548b391df17930b3c8cd40b9857647a4044805f019e1c343f8875d09361a1401086cd0d9e02e433b8d1117aa18ae1cb831a817318ac04982bb23d2022402f80cf0e1a1fc437b82b5214638a405c8072910b13d41d28dd28173022402f80cf0e1e1fcc3ce8727004200dc0038003000a00e421781b1216a364c22581c9059e02e2315c2bb23d2022402f80cf0e221f8c38f870f0fe61e743aa87270d9a008415a849b0d0a221482890c90c56166c7118bc922b613d41d29234a193126c15d8685056a008486490ad244a1d940fd90cc8ecb1b345ed8e3f1c5619dc8288764a19b022402f80cf0e1e1fcc393870d0fe21bdc856849b05761a1415a802103424334249914b21a6421e8c69086a19b1b343678e5d1c5e19dc1bf8bd4a193126c15d8685056a0084442849321761b3401082b50576126c342888520a247a407080db0112017c36790c917b6390433b8d0922ce18bc16782c91c55432601082b50576126c34288850926038406d86cf0c560b341648235059e42d47148e511c4942d6044805f019e1c443f1874b004242cc13d8349170918ae24d82bb0d0a0ad401081a1229639448c6862a9ca31b3433b86d91a2122163508699110a397215dc2b5093602240d086cf05760c241dd83491ca242b44b38497092a43bc6e3920d1c5d394672887df21f60bb48988e1c9ca31b3c18483bb0692022402f8497092a387472d82ed03fa459406790b51c5d0aee15a849b00421b3436782bb215a259c24884951ca10aee15d907f83f639360fc8dc485770ad415d80210112017c3668e4d1c7e3864828913105da390471580cf04761c3c8a287f30cda198c393879d01b203543379167059e0b4c1688d831c16015405a80b10896072421982b303653936010808900be0bbc067870f0fe61c9c3aa8e4d06fe06d400892089c9b022402f82b505de033c38887e30e960aec21f8a57860644c433685d521b50aee010808900be1b3c06d80e1092e125485d8e1d1c7e0be4067870d0e221fc43f1875d0e960aec2ea86650cde459c18d82cf170a0b241a490b71c5d0aee70e805f1cda436a15ac49b00421a8434c840305761a1415a8043219222163068bb8889f452468142b589360aec34282b50042017c366844f03f642ec5ed859b0b2e19dc5dc84f50b3a295a227c2bb089e42b4912802109361a1415a808900be1b34067870d0e1e1fc43f987a30f3a39345ed8e2b0cee444c44284a324423902726c2bb089e42b4912808900be033c38787f30e4e1c343f887a30dee008424d8685056a39341bf90869c9b1b3471d86771a22129c36c859d0b2e38da227c49b05761a1415a84030042022402f86a10d3247a4306844f20fe033a227c4030d321a84306849b0d0a) (q (ReplayFast.packedGroup 6 0x486438d87210fe21f5c37b874d00de39b401f85d50b1520de010837999b60f243ef430d904e0ad405b80b90042068436886cd08f211fc1868e471c821e6c800837903d6360c0e68978861b02dc23f8479017200841bf8837061a269a41bc2b10d9a1b3c731837905c6363c1698a8c904f0ad405b846f0172008436686a50d321b3c721896706fe38846e5835106c22d023efcb8523a90ad605b80b900421b343528699056a429422e86fb090211f49158093128a1d4c8009019079a46e482883611c821e761e191d48ea71b3488a46fb8d9a1a9434c8bdb1c7639dc049894520020f3470286e387860d648ea445d816e429405c86cd1cde39ac240847d2032414472f42b5816e09e471582b50dd6108423d8e4b1c6d0ad623f916912de38da13cc46f24ae44c48c240b7804202dc15a80bb00860024472827908b3017c03686cd0d421a6436789f31492291432882b30c5e1924521914720a2183213cc0b7056a010c4728009017602e401080890342017c36686a10d3209d413c82bb1c2e292452286510c92290c30684030dd643e4067915522cd09e605c80b704ea0ad402188e50176022402f848904f2033c0fe883684f302dc36780e107760d241db83bd017209d424382b50086239405d87110fc609e43ef843f80be1bea13cc2791c2d09d6719830104e90ad605b80b900421b343678309076e0eec15a82eb087e1164245866d08ba18ae034828d079e209c08280e288bb02dc18480b90d9e0eec15a82eb087e116424586690cde0edc1de86450722022402f87b51c4a07f485744598692022471089671b96473c8e1810f03f2480a21fc2b505d602dc367830907760d241db83bd0172022402f90b70e9e1d1c3de87f10e2a1d74067831b03fa19bc8e18668856b02dc367830907760d2405c805f04ea122c80f82bb056a47245f7845d1c5d0ad605c80b7061209d424582bb0cda175436783bb069219141c880890342017c70b87b521f643bc81642758d9e0eec1a483b7077a017c7198093128a20741668e21059e08d417690d8816f02e4010808900be1b345238275215a47e4067870f0fe61c9c3aa879d056a10fc37184591c862f6c71f90511c82220c31792110866004c00a844b03620ae40e482cf05a6360c07f80b688b31d4c8fc8a4701121b34367837f10ba06d40d9862b0022043408781c9056e0b3c16982d108b248d444246e3887e0ad405c8a470112017c13a90ad23f2033c38787f30f3a1c343f8870300421b343718e4317b6444c720809506f212144cf8d828dc710fc15a80b9148e022402f8275215a47e406787110fc61e5438787f30f3a1d5439380210d9a1b3c1bf8bd317b221740da81b30026004408681c9056e0b3c16982d10c561b8c44291e10ca2394c206888789ea166a442cdb91b26385402c8a5a8dc71b3c366802106fe21745ec808901ae12242428e5324261b640588db900b23852315c6cf0d9a2f645e986851ac239ba21fc2b50172291c044805f04ea42b48fc80cf0e1a1fc43ae8021087e38ea227c069164110fe71591f90d9a0f241df8c1b183e192418d42b58172291c044805f04ea42b48fc80cf0e1e1fcc3aa8727060e0ad421f8e43091619b438c85d5225638fa21fc30700d202e401080890d9a1b3c1bf885d036a06cc008810d03920adc16782d305a210fc245901f0cda038c41185d501fe1c640d48d84887f36bc6c48e1112ce016406b80b0856b0c1c8568e33091619b438c85d5225638ba13ac0b9148e0084044805f0d9a09d48f480cf0e1a1c3c38887f10fe61f8c3ae87270eaa1e743a5843f056a113c7218e3f1c322f6c8288e411cda48442ea83d50b17402c71e444f804202e4158875323d2291c04486cd0d9e0dfc5e981b500220adc1698459089e162649d8e28889f02e4523808900420dfc36786cd17b2017c736862b24710ad621f80b9148e022402f827523d2033c38687f10dee008436682b51c8638fc8f18e191c5641444be8e4101aa381c04980cf0e1e1fcc3ce86cf0baa477c11a8015059610bc167844b22ce19bc25d42b5887e02e4523808900be09d48f480cf0e2a1ef43ec87130fae1eec38887e30e3e00842278e291c3a385c7118e2100d6121c712897d0b161b642c480d509ea167415a444f887e02e4523808900be09d48f480cf0e1a1fc43ae80210d9a1b3c5e888870126113c37180dd01c217544428bb90c5634343239167059e106401982ca8c571b3436786510c9a18ac5e94bb98e1a1fc43ae86cd0d4a1a649188e5b0db234343238bb8910b3974442841c910f10fc13a80b900421b341858e3b0dd638bc3a9842100d6456c8a586d9110e038c08283cd23ce37ca5e8c6cd1c661a1473786e30baa456454846e38126033c38687f10eba1b3c81691df069208d45c282cb059e0c4a227c0930d9e1b8a21fc0b9148e022402f827523d2033c38887e30e961c3c3f987550e4e1c343f886f70042100c21f844f17a20dfc70c8bdb0bbe39b25e8c6990d42183401080890d9a1b3c5e98bd910ba06d40d98bd1002204340e48651056e36e472782cf05a6016c6c98a5b81fe02c2227c69904ea1a84201860d23d202e452380210112017c36686cf089e38647158bdb0126177c68191df1a0e08d43248a5785960b3c8b3444f804202e413a8a470112017c8f480cf0e221f8c3ca86cd089e) (ReplayFast.packedGroup 6 0x42402f80cf0e1a1c3c38887f10fe61f8c37b86e50e3e1d2c15d882306cb37046cf83652435208e36686cf0122071c089810900be08ec00b803b1b2a0d4485b42bb8d9a1b3c04881c70226368c6e182bb1c2d126636686cf0122071c011802f2152100c35086990d4619b4334918101c60b342ea860901ca19fc24c859b0b2e145c10f87918a6e05f4471449985de100c34c86a3056a146c24c8e1f1b92398c27f835113c9126602f808d08f202e471991ed1c410b5613a80210d9a378c177808d05aa259c183866d0baa06a40fa82b52002375216ac3d708f2008417780f10d9a1a9434c8dd905aa0c0c6ed823b0932165c3c88de70b5e36ec1b083cd1baa0d441e18b4a8f231b342cb859d0b3613d4010805f080a1e4470687f11bca1bdc80080770312375224cc0211bb20b541818ddb047611e404682ef01e205bc02f86cd0d9e0ad46f480cf131a477c38687111bd617543f887e30cc61d743d1874b0cde19fc18b831b04f637941598399094610a45ec42d587ae100c010816f0d9a1a8434c866d0cd24604304867f1bca0b542148a1084eb017c36686cf01b603842378497092a03c415a8a47038e00bc08982cd23f209d472b8dc71b52023424c42758d9e038406d86cd148e071c01782cd23f2044c24b82b50916037c13a88230baa24ec7198e5f011606a252dc0f100be368c6e189538076487a13ac6cf01c2036c3668a47038e00bc16681130212125c15a848b01e211bc02f82ef12a6022c067870d0fe21bdc52482751c3e372415d8daa949303c47108dcb1b5e0aee0b58ac684eb11bc1778021092e0ad4078805f0d9e038406d86cd148e071c01782cd0212044c4a9808b0d4a1a641b086a3092a146c854816f12760aec13a85d5170a1f7c2289171079a0acc0ec82211796363a523c021092e0ad424580f1092a11bc06b80e101b6017c6f18de51bc20bbc04682750172112c22684510baa377c6bc8057016a0b3c1df91709487017c6e98e3b1c5239740ff8351047625bc39087d70e9a0a0c2ea8418934f1b343678091038e044c084802102de017c046847d0c5e385c6d18dc302d60d440ae87210fae1c4c06780ef01ce37cc0ec8d80920b0ad436686cf0122071c089810900be38ec73b896f0116429439087d70e26269c06748e38d9e2364482839d11c527ce36686cf0122071c08482b51ba6490c714835108c2269e07780e711c9267e010918692fb022c230485d81c2036c010816f0d9a1b3c2448e55091e379472f81c70c5e00bc1668e3290971a6435084030c1a38dc42e884a8caf11bc010816f00be254c04580cf0e221f8c38f896f0c5e387c6e486571b5525be02f8dd31b72195c714495388de038406d805f00da116470b8dc3011a0d440679101210524ee079846f01c2036c02f80b908b222166e48dab1107022c24cc03b02d643a2050c6cf01c2036c36681c7005e0b340898109004205bc352869906c202842478499106f07fc6e98dc90b1318bc6e14499a38a03cc237802102de017c24c885d0116033c38887e30e3e162402f85df1ba636e432bc3511c4d126620186990d421834079846f01c2036c02f80b91cce387c22c8dc91b5608ec045865681431a9434c836108061a8430686cf01c2036c36681c7005e0b348e28113021200c485481c901e6126c237802102de017c35182b50932146c223844b110620dc920808b019e1c343f887030f46128c250859d0b462f2c15980a1110a191c472ce0503b2364a442c6cd1a0e15e46684883856a100c34c86a10c1a471402f8e771c6e38946e78db50116177c11d865786a205ac32b8b92906f4714079802102de017c41b885d0116033c38687110fe21f8c3d18795094238b42b98dd3013238a242ece3b0bbe385a41bc4030d321a8430691c501e6017c425808b106d212e71d8e171b861b641a88b92906f033c38687110fe21f8c3d187951c35209e27f921a90471a9434c835b05351bd627f921b1b5d0aee0108497056a124423780db0d9a1b3c15d8de31cc6387c0e38dc902120d44901445d8042376c6e186cd0d9e02440e381131b4605ac01d816f00be124424b849508b238dc22e842d09fe01c4202862ba18e1bda186c0210d9a1b3c6ee8e2b01220c3222ec0210d9a1b3c6f0830d1c5d116601086cd0d9e378c718830d9096071a15dc02102de10a413a42b583fe080c6e74275811a017c05c80cf0baa1c3433287f10cde457a05cc05f011a44cc732402181e2008205bd0cf0f25008601080b708de033415a80b90176010c004845d09020aec22c922a81730ad405b846f0172008436686cf0c8a0c241db83bb0cda19a41de83490cde09d4186862b072203343da84250dce3892212c05f22810c3605c80b7056a09d423783090cd219b4065802101121b3436789670d12388430f895313e60acc5224275861219141c8827904ea407c718847b0f6a38da15ac0b700421b3436782b5061a429422e842506fe2f4c5ec86551cee40041e68e050b170f0c5d24425816e0c3485280b90d9a46445ed8e4720a2120480c430d856a02dc2378827061a01a438c8307203e109471f84791c8110962378669203e008436686cf06fe208c5e9885d084a038c2598bc2861b209c15a80b70196033423780b900be01b4366830d106e47ac70c8e471c7e166c3cd90010a0e13d46e286f5021e))) (q (ReplayFast.packedGroup 6 0x76443e46e580be1c3438887f10fc61e8c38f86e11b961bd473546e18cee128a36bc05f1c76374c4418db88caf008402f86cd1b7626fc6f680f10902033c38687110e2a1fc43f187bd0f461e543ec8657178e0f4420284f509fe166c6f44657804237b424080f1090a123c6f286851bd21b8472842d580d212441838e7512cd0286366817d20a2028413ac2b5091e238a050c2ef0d9a05f4828809500421b3c0508de11c3a03c40e38113127502860be82ef03061b3482880950d4a1a6436786a304ea071c1b0803108920284242848f1b9638847378e6b0a360d4436c84ff16f109d617781830842008402f8ded1bb2458424080f10e2e29d4006827c83071b34828802100be124492b8bc700620f6c8468ddf1bc237644df8ddb007e03c403986f70fe21c343a380cf1cda11cc2ea85dd1bca198c33f8dea82fb00840b78275030642b441b8275030642b44cf86cd0d9e02440e3811301e200840b791c502fa017c03682d52146395c6e48dab1c6200ec0b5808b0cae033c2378a89214a195472f8e632002166c1e691b90a0e0f0c0cc88f48caf017c41642d584ea060c856899f0d9a1b3c04881c7022603c4010816f238a017c036808d0b120b54067846f226e11ec23e842b08e236e473b8e6f02d6166c8008507079a38140cc83c311d50b56010816f215a162402f870d0fe21bdc16a862f12a6368a16ac70d0fe21bdc02f89531b71060e0be82750da21b3436791e905aa024485481c70226195c0ff81f5056a374c6e38dc91b7a124c2cd859720020764283821b0d0a372c2348d771b9a19dc22881831215195e13a91e905aa1b343678091038e044c07889e504ea47a40be82d5012203c436686cf038e00bc08481130cae1a9434c8361004205bc36b82b10dca11ec23e842b08e21bec73746e595ca023436686cf0122071c089810901e2017c067870d0e221fc43f186f70e3e25bc37291c71b82487c6cf46e5811a017c06787110fc61d2c38687f10eba1c0c167802102de0c5c8598647170a477c1408429000a08dc1a8809f1b7e0b746bb46d78d9a1b3c04881c7022604240188023134e290a16ac0211bda267c6f18dd9011a11f416a836583fe36ea16ac0f1012600840b7805f0d9e033c38887e30e9636ec1a8902d04f6191c11a8a5682fb09d4010816f05aa42b40788837133e1b343678091038e044c8e28403226e017c1b2817d110a38c20bec6cd0d9e02440e38109238a100c010816f00be1a64351808d0b12033c38887e30e3e1b5c2cd859709ea145c2d7817d02bd1b5e8e2805f011a033c38687f10e6a1bdc010816f0b121b343678091038e044c85481c910ba296c431862f0dae23941e1820e86cb267c36686cf0122071c0898109080644dc010816f00be0d9404680cf0e221f8c38f85890dca18bc921921b1b711b9602f8da3104e38da2c4c5891ba50d9602f8e311b9236ac731808b02d613fc52c42d5880609d48f482d506ca0ad447180a110b90d9613a91e905aa1b343678091038e044c084802f0d4a1a641b080f108061a8c32b83650b36165c28b85af0f210d9613a91e905aa024407886cd0d9e071c01781090226195c201913700be212c06787110fc61c7c1b2827523d20b5442586a50d320d840788403226e1b9457282cf0dcd212e35186990806146c350860d011a399c6e48e6322da13fc43f46e788061a64350860d00be27cc85991670bbe44f41c9902c8dcb0b5404880f10d9a1b3c0e3802f0212044c32b8403226e017c372884b120a022c90246578d9e0384166865685ab100c34c86a10c1a44dc01086cd1bda378c6ec85df05aa07d415a8dd520021a146f28b490cee0e7c6a042d58bbe0234078805f069640b213ac0210d9a1b3c13a82d50dce01a44b383070e32378404890a9038e038c0898a468dcf0b5413a86cd0d9e2c8404890a9038e03c40e4802302262ee418186e7018607fc0fa82b511c636546e18dbd0b36141c01d81d91b9a35dc0c182d31fc91b9e13a82d51642024485480f10d9a1b3c0e3802302262ee4181810905de017c373859b09ea2e4c70b8dc11b3e387c045816b02be1c6c39087f10fae1bdc389898d019d2e4e13a86cd05aa2c8404880f10d9e071c011811300620bbc5c9841912752e4e13a86cd0dce166c27a82d51642024485480f10d9e071c011811317720c0c08482ef00be17545c98e6d011608ec3a791450f7a1bfc391898d1b9229261a88164931b1a9434c8361004205bc3668471085629243ef900107991b9e13a82d51642024485480f10d9a1b3c0e3802302262ee418182ef00be263470b91c71b82367c712808b02d61b9c874498d84ea0b545908091215203c436686cf038e008c0898bb9060600c41778b93127610644c6823b0116017c2ea91451cda11ec3a78dcf1b6a1ef41a8816b11892ee6177866d0cd2038c52386890bda3874471893b9b8e24ec6d44a478da2291a5c9cda31276370a590c0211bc600846f091310933376c316816e85ab09d436886cd0d9e0b5404890a9038e008c089849912ce0c1c0718a47820a03fc0f7449984ea100c16a88e301e21b343678091038e044c352869905de0d8424c83030dca279670f898d9b9236ac49dc35102d620f2471c6cd0d321a8c0ff81f5056a36f42cd8597104716bc28b46e587ae11e404682ef0d9a1b3c04881c70226) (q (ReplayFast.packedGroup 6 0xbbc0fd80891c6603e43fc4747892e1b342cd84f500c60bbc36886cf05c611a4413837f0e8e36241698a8f151a10a4545474788e21d1c07c8829874a35da3a3c37f0e8d209e24b86cd0b3613d417781fb0112360471980eb0ff311c4067913b0e2238bc3f183d7233d1bee03182ef03f61bec3d7837f04761d4c73584710202022407c80cf0e1e1fcc3938755056e1ed6167913f0f1207246da810d821a06ba3d7c7531c6d1bee36886cd0d9e0b8c23486fb06fe1e443a38e6b05a6152454647919b1e1d4e2a483788e8f1b3c38ac45105a62a2a37dc6cd0d4a1a643678d811c6e38cc2a48451178632441ce835916d91be6338806705de1b4436683cd089203ec02581b30deb125c2cb859b0b821bae29b807e836703ec03181fb01121b5c1bf823b0dce1c3c3f987270eaa0adc167913f039206cc0d7810f245d1b9e3728dfd1cd603d48d946e588e2259236bc6d10b7a1b346f98e371c661a2e1e185490b46305a224c6a50d320d84224467185de07ec04480211ab635946ae806301f211c41bf823b019e1c3c38987f30fae1c9c3aa8783056e0b3c16982d11a9a356404780550ce21e2407e8d51016204340e481ae8ce307ec0108d570786474c1a88d5289331a047378d931cf2114464c445d8c5e46ba063c54923c2031a22cc5c10b29112636886cf08d207ac22c837f087e11741a88e211be211246bf445d8d9e36f46e584491aed11667198df31c2e36046e18451039a0d444b04449839a11444b444478b462f3a21fc6cd0d9e2d145a08429167d108624380e2861b122407142d5a1c2027a0c1c34b03050aee2a4922f06a238920c1c34d1b8105f624c8de282d7391c6fa86d10d9a16f472185a319e9031e73b86d10b7a031c7374129869638a2063c6cd0d9e0dfc8f08bcf0b463812050c2b7002208ec0da8e1f0a923892010c0c700420b5405040c7814200843678305076e42b406383cf03b2432c8c587f90d162df2063c021215a05f43668dd121de1b5c4cf403b892e259a010c0a10d9a1b3c01d80950042071c018844901c2250a010c03b012a05f405e80c90142008436686cf1bb2031c6ed8301076e0eec16683bd069200cc21f8448818f00846ec86cd007641446f0842102fa032c05e80c90142017c06380bb22c229d473640c782fa02f406480a10d9e0c2424883b7077619a41de83490cde109201dc0a10d9a1b3c0638091038e00bc42286cd0d9e031c04881c7003600bc050802102de060c05d8009061a0764865918b16fa09ac19b803b0c5e0b4c6c3403b8d9a1b3c04881c7021242a40e4917702fa02f46d182bb1b8600ec0b58128861b05f4010816f107e18bc8b7418381420c244a140c782fa02f406480a10042017c3678dd9018e024c40e8301059a0b3c1db86710775031e0108de302fa02f406480a10d9e267c6ed8309076e0eec1de8349084a031c337874f0cd219943de848b092a17543cc8de51cca37820bec0a102fa03c40c182d585aa010a0c1c17d012a1b343678183038e00c422480e10619060e0be86cd20a20284010805f0d421a646ec8de105da060c05d80090c1a12042ef91ef105245920bec0f1014205f43678305076e42b403486cd088e033422c8091215245dc02183cf03b2087410c90cb01c61b94175918b1b4611743fc816b11611b961758dc288b300841758dda888f02840be86cf060a0edc034805f0d9a111c04890a9038e04241e7821d01c611bc37280cf0116023422c46e581421b3c18283bb0692017c38687110fe21f8c37b871f156e008402f90e30f5d111e050817d0d9e0c141dd8349215a00846f1899f137e36ec82e846f08f21c646f0417d81e2028435286990d9e05f4174896282fb028436686cf02fa02440e3802f108a111c050802102de017c03686cf0dca02ec004848108fa194c32586550dd627ec15991468dcb111c23786cd0d9e05f404881c7004642a40509177061219b433480e3148e46aa223c0a1061a0c04223808b011a38c2223c02102de02840be830d06020c2405d880100be033c38687f10dee0aec317925e861b250c050417d81420e440108de31bb205f423d847d08e237a43da8de482fb00846f1808d0142017c36780cf22ca1c444cf8ddb0fc60c243a5916307750286010805f0d9a1b3c0508ddd1b8a02440e380f1005e00c4084811302fa39048288449088e38fc070846f09221214247844b061a0b349128bdb1c8e022c10086e5019d05f601080a11b8a377436686cf0122071c0898da502d603c4853816f011a05f470c90ad1c5647e43178bdb04ea195c10081f31c8e37d436bc4972002259a32bc05f21d109d623784790e3238fa0bec08d004202846e28ddd0d9a1b3c04881c7022636940b590a9039203c48538ac70df21fcc382817d040207cc7238df50f3607646c18451013905f605080211b8a377436686cf0122071c0898da502d603c456386f70fe21c6c38682ed011a042402f80cf02be11bc23d84f50b36391a050c6cd02fa414405090ad23f20b5413a86cd20a20254210802100be1a6436786a30cae428c6f086eb01e2071c04580310892111c2378485091e112c0678e590d0a1d4c28d870d0cee394436c87f119de1e8c2b984a48caf1b3404a805f0d9e195c0e380f1006204240898449088e11bc242848f08961b5c37280cf0116021c6e18e371b02) (ReplayFast.packedGroup 6 0x2eac2a4862f1ced06b61e680a105de07ec04480210d9a06b46b18e1f1cce37ec03183c301ea06cc1d28e6308921bc42cb86f50e761f5c3898763019e30cc8e046f188de1d02224cdfb01ea022436886cd1b0e07ac21181cd01c225d44b985970caa167441543a58042358c0338dfb1cce07ec04486d10d9a1b3c85286d9019e307c5d8870d034e1fc44ba8735227207ac10780fb156906ce6fd83c30042358c0338e67079a1b3c1858e3104260dfc047804b01f62eac5d882bb01c619242448685175906b61e680a1036606b41d28449077e3814352869906c21bae314908488930bbc0fd808900421b341e180f5089238a46ad86f10dd6165c37a873b0fae1c4c06780611b811bae71486a10d32122424986851c421834375444981ea0f0c0fd80890d9a018c224847d019e1c343f887350df61d0437a85968e83018c04986cf01c20b2416790b28df707ec04480f500c611f41e180210d9a1bec2cd84f50ff11bee04980210d9e038424482c9059e43f2224c06301ea0f0c0fd808900421b346b884490b2e166c27a86f50e721f8c38f8dd3021e292237ac59d01f6012c0338ab50429112603180930d9e038472a82c9059e42aa1d2c2ef0da21b340f5842301c2165c2cd859d09ea11246f88e05237235ec07583a51b7911260fd8089078603d437a8d7f039a204c22446f583f602240318449039a364c23e882888931b343c141ad879a028422487410dea1bec07d804b0e8e07ec04480f500c60bbc23e80cf0e1a1fc43ae8735079a1d4c1e180670eb206b403f8167042a47042ce866f200d06b623e806303f60224735867703591d6635086990c1a396c2ef862918551d1e3a98e768e8300843668d711aae403c6b583c30db2307a224c3cd0da207ac22486f58ea63802224c3c308921d4c6c7868b839a18a44b944498d9a39dc6c98549039a25c2211c0930d9e431416441b3879a028417781fb01121a8434c830b03661a2c0338449011e03ec071846f0912124c342911f0c1a1bd41bf84230dca1c3c3f987550e8e08ec3a08e288e8f03ec02586cf056e0af4168862f1c2a38141e1901d175a1c5633e8e788deb38ec6f98e3307861bae33b8c2c88930f3436886cf05c607ac375879103660f3417786cd089212242cb859b0b3a1c52211c4231cb11bae1718df31b020f0c0e6894f0c6e25ca345c0210d9e35c46ae8d570c5e0dfc5d041b381420f3437587470df21bd417781b3018e3892050c2ef03f6022436780a10562024c18182c9059a0b3c012823f05ce1a2c07e827901c61ebc24584951cbe447c3ac47af8142024c18186cf05920b3411f82e70d1603f401282cf05620bbc0fd808904f2038c24a911f06f215248e1875981f20efc859468b81421b3c181809305920b3c15882ef03f602243458e1f1bf6018c1e180f504f242ca345c68b01411b9e15380808d17024c18186cf05920b3411f82e7046a009416782b105de07ec04482790d16125c07180fb0f5d1a2e1e682ef03f6022436886cd0f5e03ec071848b092a16f488f86e71c4237c43458e248dcf02240fd82ef0dce1c443f1874b0e1a1fc43ae87590baa199433787531c0203d48e047af8042356c6ab911100c60f0c85947919be249546bf47478e8e1bea3bfc61f01011bae1e68e170e8e1b5a050c6a50d321b3c0508e3106fe0d641e481a50dd30efc59e4671820243922ddc0f908ea033a15dc6cd0d9e2e945d880211ac6019c3688e630afe15d45d18ba70dd616ea109ce310d9e4962050c6cd0ce2084c80086e90f221ebc1bc837f020a1b3480082ef03f6152405087f30efe0efc366900103f60aec8e940a181121c9c3aa87b501411ebe36690010042403c1bc479186fe0bbc0fd80890d9a1b3c171879105a603ac5468835151e15242158e25019e08ec8d646e98d9a40043d742138ce2122c17781fb0112008436686cf079a1ba46ad8e171be2019c081837f078603d442a8bab174a10ac2a480cf1c4a1c342cb87f10b3a1cd41098215039607340b38d9f1afe014c03f46e9879a19c403187470dd20dfc1df86cf173d1fe61d28d528dd31b3424585970b3a0f3417786cf1be60f0c07a8379173e07ec04486a50d32069c109873b0fae1c4c067842b0dd11c5627a806303f6022436886cf05c607ac3fc837f04761c5440d8d7b05a603ac54782b70856247a40dc37f0e2a1b3c1e180f523f62eac169842b10511fe60fd80890d9a36046f981cd01d60f0c3c1c21312e625c439d842b10351d5e38980ce8e8f018c1e682ef03f6022436786f90e8e0dfc1bc85491c020f0c07a8bab0856033c38987d70f0620b23a3c097093648ec1bc46f98da21b3c17181eb0df20dfc38a85491c0249546c747158d9a1b3c5d28a8d07860b4c6bd46f98d9a36046f98e37039a0f0c2a489708deb008436686cf1aba355c807858b86fe162a338c2ef03f6022436686cf0ce21be47108e1708e203e41bf86f50df6125c2cb8715104e0b3c1e483bf10aa42ca38ace171c421b4436782e308d21c546bf46fb8ea6389237ac6f91c2e0dfc33880670da21b3436783cd089237c407d804b07862e942a486f51c491be633886cd00c61be437d84970b2e1d1c3fc8757104d20b61a591d2904f012c0808067227e086c03f475784760dfc03182ef01120b3c15b87570fc60d2c3a590b68ff3125c366859b09ea)))) (q (q (ReplayFast.packedGroup 6 0x1b3406b859b0b2e170429b8082835b1a1471d8df31c660f0c33b8629185d031e36b80c706fe38041e181b2821b02841e6831103f642b48fc89bf00d20c1c0d2810d0936122c334866d0cde06b40d8837f0456400c146829d0fbe0b841b2837905b60b1616280f501d635ea16dc10305b601fa1bcc479085639ca1b2c6cf00ca441442a42db82061b4436686990d46023c89f80b503d212bc0c982da858b2df48b3422b8da21b34367804d009644e4028917308d625ac4b6842912d106c66f991851c5e03d403281b0835b0c1c2458103079a42b403486f9011e038a086c0a1060e0f3418890ad23f226fc034896701ae125c37c86d700960434332868905420202086c6d10b7a42b40d281ad058a07ec0348081051a0a743ef822b021a152407c82d1220642ca188d0ad00421b3c6ae8d5706fe0f0c5cf42db8a2e1652162c47908e23962115c6cd0d9e37f47358e330a92162a0d6c6d10b7a1b3c0328e2f1cb639646fc837f0b46217a0d2c4950e31043636686cf1c12384c6f7837f0a92111a050c6cd0d4a1a640508ddd1bc604340d69001034a37b4342835907921bb20d2c6cd200237946ec8063011a377417783c9034a0d9437241a58e221f8c3a581a4835b04340508dd91bc602346ee86a50d3237a40d68ded0db20f241ac83bf08b906b66f48dd91bba1a9434c86a3035a0f241ac8379077e0d2c5ae857f0aea2d3c5a985b70a2906b66f48ddd056a376403182ef1bca16ec38887e30e960f240d2cdd900c63774352869906b20efc1a58851058a42dc1818dda821b02846ec80631bc602346ee82ef02de1b3c1e68dd503ea0f0c07a81ad021a461c6f6809308fa033c38687f10eba42cc8e082cf0c8e483c165410d9bba37640b786a50d32043421586e2821b03d40fa8063011a033c38887e30f2a08ac33781a5021a3792115c0f503ea018c0d8c0cf0e1a1fc43ae91c0834b125c366866f0cfa198c6f585d50bda166c0d28de0835b02846ea80f51bba0f0c0fa83cd1bb2018c6f1808d05de1a9434c86cf1bd243dc067870d0e221fc43f1875d0e960d641a591c1167a2d7442882c5205a19bc16d80e10baa198c6f6410d80c6122c3348663060617548f740a1804202240508d5f1c82386403182ed021a08140d6879b1c9a1b9438883c90fc61c7c1d281671b8a0d3c6eb41ad835a00846af81011c321a4c36686a50d32391c2a4871b06b2271c8228e0b0682369419d919d15ad06b670c82ed00c602240d883c91c9a1b3424b85970b3a08143cd80f908e200846af81010dca1c3438887f10fc61e8c3ca81ad074a459c252821b059e114437d41b18042357c08080671c321b3c85d8e470a920f240d8848b045638ac0498303249e0b3433685ed003a08fc373422b8d4a1a641ac854908f638640108d5f01121b3411d822b062203ac6c1804b20523914393867f1c921b248ce8b828e4f2e0460e836b1a1d0c462a4847b05da018c04486930d9a1a94067874122ce1c4416782d30fc6360c3a58789216e0d0c1b1836b164508ae2458e1905da018c366866f0cc617548ef8311233a2d420d8ce47217600846af810105da018c0448e430b761c3c38887f30fc61c9c38f8dc5021e0d3c0d8815d0392059c11546eb80a23fea086c0a11c320bb40318e4101121b346fa81f101ea04345ed9191019e1c343f887350eba1bac1e2831b0cee390c7ff859d17e2062c10a46eb9bea07c404480f51c32018c1769191019e1c343f8875d17b60f3472080211abe1b3472385490dd6040c38d89c71c1608dc1e291df0636191c60d471b97b61a8434c86830c0a392433a8a908dd7391c5ed8df50da21b343428e430b7a168c33b8cf6821b37d407a81f1079a3864176806301120f143a08e47092e1d1c08680cf08f238fc375823b0ec91bae0108d5f1c86040c24b82ed00c61bac337871a821b125c07a82ed0e1a1fc43ae831b0cde043433483031c551d1e6fa80f50dca1c3438887f10fc61d743ca81ad06351d0604486cd0d9e11ec2a490b310ca2e9460d82cf05663fcc715471b81ea07c40108d5f0d9a165c2cd859d17e213d46e2810f02ea057c38d87f10e6a1d7410883170392073416786fba27e360a375c49b092e07c403186cd0cc63ffc2ea8bf10b3609f427a8dc50e9e043c0ba87bd0e46057a086c7110fc61d2c24b810c835b11c424b86cd0cde19f43318e490baa17b42cd8e3f034b13d4568410d85da018c33786630baa39b2050c08900421b340fd82ef014206b43759001021a358c70f8e671cbe018c23b80f9019e1c443f1871f07920e940b38dc9034a375a1d2c10100ce08ac89c807e821b028436681ad0dd640041d2810c8ddb0efc37d86770dda388237dc6cf175a30d41ce8b588ddb4214324845d86962d721d2c3c90d4a1a641d2443f887e0e5c5b942b78d9e0dfc22e41298d9e38cc6c4837f05a60efc543410d85de07ec04486cf1c5239bc031847101f2033c38787110fe61f8c39387550e9604340498129077e1bb45e4827a821b00846b8810103f6022471d918d04760adc16782d31b2644fc3c481c9021a36e237acb910ca245d2378c0210d9e35746b2837f0c5e465a375c0a10d4a1a641e486eb1cce398c36c8359034a0efc5ae46eb8792028435286990e8e0e961ac83a4889300846ae900f23c235aa1d2c3bf0dd506ce36686cf174a) (q (ReplayFast.packedGroup 6 0xd6c0b787df085610a402390ad23f201f40be86cd0d9e02440e3801b02d20d34050407da15a0b8c04686cf1b2a35dc6e183bf008203ac169816b153a2a1c1cf82d4808f00ec0d086a50d320d6c0b783c90fbe10ac00b817d0d9a1b3c04881c70212006c85481d9011a1b44351807d03060bbc050846908d6400481486eb056a14540b3821b00fe057439087d70e26033c07580471b1901fe6e68047877e2d7c6014017811a00ec0d086a50d320d6c0b783c9008e04a400b8dc51bea01840f9807f1c3242b414e91f91c56382c31782d117b609d4883407f878a06846e281f300c202340b786cd0d9e0d3c1768b51167a10ac88382cf05662b947154017825200ec023808d03421a9434c835b02de0f243ef842b002e42b414e91f900fe42340ff91f903421a9434c835b02de0f240848113010637bc6cc83bf069a43ca041c1ff00c20d34041407f811a36f40d683c302d5005e01d86a50d320d6c1e48129008e01fc00b40838d9e03d41e190b3019e2cf438882b30fc6368c38f80c680ff06840b7807f0106024436886930d9a1a9436790a9038e00bc08981ef068602bc13941a3869e277a094c03b0252011a0b4c6d1200a11a2094c03b0106019c04886d10d9a1b3c85481c70226423c0f740478d4a1a641ad83c90042357c6a98129077e0d344ef4017879a1a9434c8361011a06840d187df085610b403e82ef035a024436686cf038e042408981691be237bc6cc8351046e011c13d80170dde1d3a0b4c6cd0d9e02440e38113215207240ff82ef00fa03d41e180cf21661c3416787f115ca1cd410781691b360b446d141ad9b7a36fc0fa80f5078642cc16782d115ca370a094c08d0342068c04880210d4a1a646af8d5302fa0bbc03081ff079a44446ab812907862b944a282cf06c242cc215879c82fb023485481d70392076401086cd1aa62e3c6a68d5105de01840ff804102fa026c38287f30e1e1b940678d6508f640046b5417d80420b3c1698ae51ab905ae856806510ce371c0d28588825300848888d531aae07fc1e181291aa2042c0b480211aa6018404686cd2152072410787390e761f8c3eb871f0e26057c06784f508de11ec2cd8d6a825300846ae88211a9a0b8c169862d22a1043607a808d0dca1694861870c818f042c0b4815c814302843ef407f80fe1f7a040c0670101020e02680910da21b3436781c480ff10a403f834d010502862148083887e2d3203fcdc11b7a0f041a58b4c80fb01840318dc080770284856817d014242b401086930d9a1a9403f803b1abe3904715807d05420a741e48e0b05c20d0416880830a92391c0d88bdb0c5e0432041ca6d15760dc454a407d8076028403f90ad1c563904352869906b601f45ed862f0106382c17082d11381020e0108d5f020201a488c407d8042357c08090ad1c5601a418382930532007411e85ef00fa382c170918302ce0b4484f8e46807701fc05090ad0d4a1a64094837f018e00ec150829d07920b840b5808303620d6c15b81ac83630c1c8c1416b8d9e05ac70740838d4a1a4c1a0837f01061b3c709816b877e0b4454340838a92020a063c12906fe01fc05086a50d321b3c1e4835b018e06b415b816b1b9106b63678dd3077e0d3459e40c7860e01a4352869906b61f7c14c85ef2306031a0b5d1bf0dd1031e36780c713b900ee094837f00fe028485686cd0d9e05ac1e4803b077e2e9201dc021201e409c01d416b8042358c3668d710892400434286f08253028485691f903f601fc4df80210d261a946ae8e3102520a8414e83c905c238241a083bf02d6012c3c48da306762ba4815912282d71b346c08b7d01d6454454a8839085642ca094c0a1215a1a9434c83c9077e370c1ad91bd13bd031e1a6922e81071b343678ba517ae0dc456e407f814242b44df8069004201fc6af8e411c56020c5ed862f018e040c0868081009a013c025913905c22df48b98954821b2f6c8568e2b0042357c150829d0d06392470582e10cea0b4456440c780fe390405090ad1c5626fc0418bdb0c5e37d41e686851c8619dc1e28c2e810737d407a81f1215a47e418381a504ea38fc03283d7019e1c443f187950106122c33685d5080d020e8568e2b12ce125c72385490c5a05aa03fc3cd014242b403480210d9e01fc6b18dfb1c62084c1e1837f009603ec5d88bab0576020c73386490ca22eb45d4877f0d05020e02590ad00d20c1c0d2849712ce19a416d9003053a0b8203fc3cd014242b403486a50d321b3c188810d00fe040c041837f0456020414e82e106b60adc7028e1505a247ea05ac23d04dd020e08181fb079a42b48fc89bf00d238ec6f9847d01ea0f0c041804b01020a8414e86831c7219d443491f6810737cc36881eb0d16360203fc10d01420f3418881fb215a47e403480c7035a0dfc115808305420a7417081b3016a04a407d807e816b11c423e8e6e80ff1b4404780b5227e11940f483d900fe04ec1ff4129814242b41e6810d035a0dfc36886cd0d9e11a4094885b10c210a442c4129814242b41e6831101060a7417082a1021a06b41bf81fb23f226fc0d882c5051a0adc38a812883670b8434c822b137e1a8489b860306ca06c407d913f0da207a436686990d4601fc0c9851708b106c6368846909320b14317899a810702841e68311215a04340d6837f0456031c03480810da2) (ReplayFast.packedGroup 6 0x134420d48278aa20de2410c0d701aa19a240dc34d02b9204e08c8327037d1fe6268855d0b1a106a3fac11303ae06fa3f9c26d04de0ca41a140ed81da011422a809e8ee71b2430d45fb85a208e43b945f58bea17ec35647f18d621b523f5c56b20f51fa62b686d487cb0f941f186ac8fc7078c36a47e18ace11923efc48708311f760a8856d03d5094e12982bc8fb7125420c47d9864a32923ebc4750da11f4e1a784ec8fa315a436a47cf8b6208c23e6c37f03f606ba3e4c3b707720cb41c747c5829a055408a8ca48f870f4c20247c1a2d61cda3dec04f01011eee1ef83fe86bf43c41af4791892e1e423dac3d906211ece17685db0cea19623d7c30920651eae53f82808eff1dfc2764381863e0e023d0c66f0c451e7624384b88f370bb42ed8675209e09f23cac4ff02c91e46184866a8f1b0f64094478789ea17540944785968601ca3c1c3d3080d1dfe3a6855706ed1dd624a80e28ee70bac5bf82b88ee30c241dc47658612038a3acd0eb09d51d5607d80808ea70df41de83b28e9f2d0c03b41a381160b4411c81a28e97013c3384747820a08b21efc3df07ba1ab2231c4630da91d1634585a68e87041425c4741809e439239dc17109d50d7e18d863d06250d5e1ab869f06bd1cce140872fa242101a393c6c906f505be101816e8e4303d485f41a385d6068a38fc06323bd1c6e031902c8e3301ac81f41a9811a06a205cc4790171109617684248e2b019453a45138a261452389c13d20291c4623a91ba8e1f0bbc8e0470d811a444a382c47b13851bee2b790528df31b3c82c40c783e6031a37ac1f324311bc60f991cc8ddf11cc4a346ed810e34f2375c2f322a501ce02f807280eb017c03a407180be01c203bc05f00ed06be04481ae84f7018c13d409f810e027a15cc08b057106d604481b488130194204440780ca101a04dc087013510c60468430880b0194202440d80ca1032205c065081509fe031827e8507018c141427d80c609f2140c06305010596030816482bf01840af416180c205820b1c06102c50576030815c885f02342174433811a10ca04ec08701390af604582bc886b023421a46e98fd61f82373c7f50e5d1b963f187cc8dc71f8c3b846d78fc61d12368c7f123fd1a4e3f887d28d171f143e1462d8f8a1eca314c7c50e6516f63ee87c88b771e1c3ed458b8f0e1f422c4c7870f5516063de87d88afb1ef43e7455b8f7a1dd22acc7d70f75155e3eb87728aab1f5c39d44f38fe61e32278c7f30e8501be077805f00dd13be1bf81fb05ea0e82276c063203513ae087806121d9126607d804b21a1113e243844e88bb024c3e0445981261fa2224c06b1fed111e08290208883025422043458d620d12221c0691fcd0a4e0348292887f0254221429b80d20a6a14bc069052d0a560348294853301a414c42cd81260b32161c09305850b1e04982c68593024c164442d81263fc2165c09305950e36367838c88531abc27644238d9a155a20fc6cd0ab11076366855a88371b342aa441980d61062042c067010902ce04780b28163023c05844178d5e13ca1e6c6af09dd0e9635784ea873f1abc27843438d620d0a1a3c6b1068d0e2e367838a86f302447f041c1812207020dfc091037d0d96035841a868301ac20e431180d6105a16dc47312a10b56358903c858b0f8481b42bb8206271a15bc05120550ad60348fdc804300846b542b3804235a213cc0211ac909d60108d5c845700846ad42138042355a0ecc0211aa1071e0108d4c838b00846aa41b38042357a0d8c0211add06b602580fb21c90696184917c8347412c15c406fa06a01ba0c1c2ef01ea0f0c18940478696011a0bec023006210620b7c16f08c205942c0872301060ea20b7c57f0afa46dc1d4416b8b5e08b20b4c5af045d04a6035841e819f44243c040a18b2e1664268855a81071ef43c2407f81e24772023c2f900c607ec8e98047216d01f61a7883c808f1d2c3f1878080771e1c3d0401780421a9434c86cf007606841e4835b02de005c6b18e411b9246fc03383bf167a011c8568e310566020c17182e1009603ec86e40478d4a1a6401d835b07921b3c00b8dc9237e39041df8b3d03fe018417780211ac606840b780910d9a387c0d1807d1bf6076485481c71b0e075c08480eb1b56011c8798e311c1e108c15183031252399a03ec0171c3e0f24352869900760d6c6e491bf1c820efc5ae86cf167a213c0ff806105de06840b780f5008e38c457282cf220e195413c8e66808f42dc15990d4802f00ec0d086a50d320d6c0b7809100421b34367808d002e076485481c70392075c0178023008e37146af8d831b4a018408080eb008201f48568e2b0c5e0b4c5ed809b060e069413a870701c60a6c71f87e3092e17543ca89c31c8d01f601d801703b2011c6c190a903ae36940208dc500c200846af86cd0d9e02440e3802f03920234352869906b61a8470c834f00fa01fc7158ae5059a0b9c18182a317b61a0c3028e490cea1bd45cd407f85da03ac85b82d316ad01f6023803b034237141a780211abe1b343678091002e071c00d81d90d4a1a641ad816f02d2279c21489e2808f005c01d90a903ae07640d086a50d320d6c0b783c902fa1f7c2158429008e42b48fc82e300fa01fc14e8b7d069a020e3678a7914ee0e5c542407f80760f2400b81d92152075c0d086a50d32))) (q (ReplayFast.packedGroup 6 0x8dc17c827a81f703ec4154d8d847e09ba6c4c5cb0069361e1ec84489b0b0e3c1dd4d838bda1f6a22ec24508b9026e073809b00e10fce0808084809301242e783f29b03123c2a985968ccb08f414d46638cc603843324d7fa36206d26bdce8902ee3bea6bcc5230a4e14a465d4d7780a243925ebc5df17ad35c62b781ee9adf15ac1cf4d6b846e2f6a6b4c1c915c935962a981c09ac70d241d947c181d21f026b0c4f50de9357e10084ff02bd0fee22b8ff912e20fea234c56108d135760e880e90139356e2b689529ab315142a18d578ad613241cf4d5586a21bc2252c6f309491a3634686ca9aa71aac34f851a9aa308ec38f4d4d85e644d25a8c6c716a11d7e278875e9a7b004c2064d2982ea07cc10a4d0f9d32114c7404d0d8f2e449c820912f0016057a683c4f50b313416353869b0a2d182e3588ff48c0f182c34d86069a0715ac4a94cf59d46336e0f98e9e99a3003c2064ca38d661b6a236c0af08d92cf60fc8b3c993b0054002885a993315843f84c358ad61fc241ac3d3106930ce8e88316985b08b47844c2b82f63a2a60fc1731d053076745816d1d09306e0c3818102ee3bd260bc28314fe05923ffc4e50da91d1636f87450ffd0d86196836097e3157c36a4bef8ade05325f3c01d0525212e0fa884a97b70bb438f407d82ee01f238ac71504f92f6611b8bd785f609f23c2c7850f4d2f5681d841897a717cc5a44bd181ae03543364bcf87b611022a8c55121152f2e83e829297930efc18d4bc78a9206d25dcc20305fa488a5d8c1f9021e05925d6c061040226b21f4c3e90d592ea62a99012974f0bcc1414ba583fe059221cc561087220a2187c08d0c5e08ec38f827d0dd61d4418785bb0cb127661b789d8974718d43198c9c9307328c31f8d2892b312441f4843e912f25645d18897024a260a5d1c121024e24424acc8cd12b2048c5864ba180d20a5401580e2973f1b3c36a4b9b8d6a1b2a5c9c4c917231b1c3564b8f899a0ff25c2c6c709a2106c200851a97071acc3654b818d8e14425bfc0af05c52df61a38b79831e0f3a446c12316f121364268ec5089a3afa426c45108a63d020e6c5670399204604a808f005a006440848178ade11a2408c3ff08d5203604780911019073e2b2853312a5073604a808f095e11a20e5c093111a072c0e681cf1e05072e446808f01263aa40e58ed0901b15a411081ea9013204440b8809024e203240bc12302422132408c8051022049440b4b798986148c26f47dd811e00a400c80910fba079a5b9c03900e1224e2f286ac911b023c04980911d963d7c0e88efe9093023c04982e29087023c04982e310862124320888c908718cc31b8842911f223c31c86331125223e4468631111d2d6613182e496af023c0488b5916ae3c140e78ed296b32d647b04b6d897a11a25afc5750a951bb601c80711bfe1bb21e5c21907952d7634684de96b33c040e88ecc96af072c0e68eaa96a70bfc122829496a313241d285150a2e124c804424b849609343564b4f81160bac4d64b49847a0a7c14a443588f20f5c2068be708692d162d78598968311f41eb85df08192cfe2ef840a967b043c52c4b23811a11ec3684b21827a0d1a0bcc17902c52ba6574859f0b4a3e02574cfb50b463dfa572c389037d0d0624a834095bb00c45428fdf02992b5e080804f21a12b4630b8c7a958f18543098c728fef1fdc3f2493b89a224ea55dca8b01c602441c74ab788a21134756482d905a101255aceb502f23a7a54ec10501fa3aca54ac62f0bf52a4602c8150951f17fc14d409b9bfe026a546c62f0cb52a2e049830101c52a26085810f1d4129660308a58950f017401a4a858b921b143564a77814e0b8a15cc2eb04720b4415c4a75890217642034a6d81c2035c14a801d0101296e33b831a94af141c524c493068110062468400948f07cc885816287670e2418083b288b30e2422c4a4387560cb41c549fb8ade02bc0f748cf8722233a4eec227079d22164ee851f0af2279c1c88323110927ce1a68f2e93cf130c28f84de93bb130c4ee49e58b52277e34587fe93bb147c8ca84df0f621ff24e1c139068527060a08342937f159436a49a78aca0e920aac113037d053e0aa801b029d267e2b186d493370c041dc498d89960e92200c3e108310fe61fc801f080125d62ba85a892e3157c265842892df0c9c1c7496d89960e7a4b5c32706892596193834292c71b1c28d4961864a253a4aac4c90799254e264842892a30c941a2494f8d8e0d6a4a3c5631275251636385350a2924ee0dd84229253131483487b6923f0c041db44f389e61e92448c2630fb122264488633111124160a3834491eb04ec2144385870a23ae3bb872c91cb0c9c1c548e3863e0e12458c23f058d22163df88cf0b51220e24484b501c521fe1808389077521f60318799224e42248978869801a09f2433c08d08fa1b42432c08f01fa038a431c56108391f0610787c10135218602b80b290bf111453283db20451f3e08287ce90bb45ac3c9485b880e18ac039421f892614344138551043e164a42cc1050619215603084ff0e0a410c0b2485180820184074884f018e1c0e8758702909f074404d484b85de0f0c1d04845807e20fe078807281d70bbc1e189ad01060e8204fc0eb08a6011404f48378ad207ba41ac03f080e20b631580709057012c05948298b22) (q (ReplayFast.packedGroup 6 0x18cc55c4acb8c8218cc5654a9b8c822a5c54d4ab38c822aca1f7c3ef187d30e61f78c38957b2af468a4ac1805e3b4a055c0ab1ae12ab672f8aac93cb29bc31b8b2c8dbf279436f4abf957e18c431b86331581334e2ba857919a524662ba85791231251e2b181bb128e2db65b6841c9e1306ec7844fdd87be0ff27b0c3e502513d7e28a85170926165a797c30717953c1606b85989b4706ec79747fd938624ba3dbc4d30d591ec62ba84c5064e14ac3d887b70ffa2d7c83981a10722368a3d8c7b11e0a137a797c3271e131be416a4f05823e0d0a0f6c05703d9266e1c7899b07193c06247843e9dff08641e74b5f898a2d7a6f5c06906b914b6481852d18d537065798dc115d936666cc8afd12060dbc6014d7986e2229a5b6c48f0b31147e047809501a2036c5b642c19dfe147c6f58c4e849f009412782c101c532d677f851f1dea24546bc8cb49dff311c635852118a93bee048802b1ce92c961d583569637051c1a14b15962a2c942b98b1a962b15e42ba8b149deb14c429288fa8fbb034411987dc9da706dc73a433591fa14a462a433386660cd401a4ed18122023c0f64ecd87b610fa487c373121d207e030881e959f3a2431b8631159d3b2e24584bc9d330eac1e54e8b8c12181424a83109cf30cb473c43618756290c36383609d13351431e8aca9a5b15e483b4ac99902185c6384abf959218f431c8abe959334b43208ac89d0b075c0e04e8386e623c2740c52518b1333e2ba8cce9c131abc7044e7986c20e2a73bc6c50b961ab266fc57f0aea337a704c56d173d2b8e7048ae29ceb0e3c1c68e7386020b1a569c36b15a523761b988dc9cdb0d9c4f448ed86e223b2735c57f19b1399e35986b5194d23b61b988ec9cc71b0c3564e6181c60eb41e449af84aa26ba466c36d1199371e6e38b2c9cbf1b3c7fa4b0b8c7e2c2a72bc4851cad396e3198ac28db7194435d86da957b18dc55e4c9b87560a3464d4a978c662a5a72bc4af088939561b8864115352b366988641159929ce3208a729ca718dc5534e5181fa02c2727c3711401235609188d49c7f159c71f4e4d8afa1e62703c51d1c0d2ace3198ab29c9714ac4bd4e49865a382e362835c814b02940f58e0b03d938ee3208e3a9beb37d419e4e478d8e1452722c6331c8718dc5614e4186ce2a0254bc637152d38fe25785b886c311741b04e398c6638e271ec6450d0938ee1b38a8287d30f9c1f44e398c6e29ba557caad155d38de19683ab0719326e3628360955f326c320863f155d326e55f8643193532ae5568acb0c8632aa556c6350c6618dc556405580aa02ca71ac09705c538a67148d2e9c6718d43198c9e982b1adc60a4b7186c62dc2502c371140938c607d82e694bb121452e4e2f87560f22716c3711811301e1b88c069c57148462c4e298c7e32aa713c3711a5d389636186029c471b3c1968a849c430f84246843e8d2b1a545cf4e1f8d661aec6954e1d86121a12700c0d501ae380270dc6c30c1938662b586af173d385e30b8afa986314c447f4a5f94be30c244cc20b113112fe2d484bf0d95333e2bc8cce9c2b185c6414e1397fa0dac5b14e11a11607b25aac37116a9383e611836b1711383626980349bb337645714e0b842e0542704c3751199381e36185109c030b340198a649bff14ac6364dfb8a56319a6fcc52b18d137d634784de9be7041425e4df1892219a26f7c371184937b635d864d0db531ee324865118f5227e0938125113d2cd63248651166937ae2928c449bd300d419a8de789aa1ab26f2cfe32329378e26a89629bbf377c6914de18a7606726efc5751a15377607c91d894bf0dc452f4a5d89221a12527ca5d0c72293a6edcb830d961adc58d462d8c5a1fbc5c14d9b9b3632026eacdd5185137661b58ad89baf0dc46994dd586e234da6e9cd2306e23082523c061148d37462958c74914b0dcc4524b5586ce2d526e7c24505fe0b326e5c0d5059a00bc0df451f8a56147c62d4dc98c6218cc4ca4385863e0e140e94dc786e2308a6e2cd450c7234ba6e1c3030cd137062958afc96732ce45968631165d2ce631c863316712f261778bc894b703e452d4b518a6a2d426aec0f521bd2156100885480ff0bb403f40b981e602e2212c0f108492f1e0fe8bc693b30dd44ec4b938d5e2e4a59fc481167d2b463098ad0909f0104427481b83fe206a388c0f70e211c3e07a870e8e1b11e4386470580ca1c121f9c19507e52a3e0208d5c88db15bc236493b860e2a3a444c3990d7d1d562b1893a818f018406340df81121b340468de320a237840458ddb215a376492b8ded0d421a64444402781ba009c36680df14ca01a44a180168097012c3aa442d85fe10b26dfc05d07f936f62ef87149b77125c6dcc30301c522262ef860d111127d6017801b04e120b64fa8001001e20b26dac23d052d36be1a78d9e9b571aa43044da981e21c526d2c6ab06b9368e193838c88130f4c2044c9d85a2060a38acc9d0e29367e11b827a974f08ec5d34ca980b2054a5d1cba3195218ec31c8c9a99532e8c696863f19512e8e3188ba298ff159421446c18d821adc35e8d42830b06147414be99b362fa463f4d9b8c9a192463c4d999b322b7c1b988e69b330dc41ba88c89b2b1b1c1ae46118c22185c63e4ac798ea2b1c637409b8072026a2a8c11b0aa1364e06680cb04f6363e53f81629057) (ReplayFast.packedGroup 6 0xbb46d44e299c6638a2288c859090e1442807c091020a4432370c0f90dc1401e02f9244a00b17cc8044049889a0122801c47309f61f0a186c10300ce0c32547c09305fe038a3cac47907ae1012381c2010f29031e5478703018d3ffe08185ad17f53fde24082370e5d23d62b688f4898f069c2634ff38d521a6c1ae4ff183c61fc27f3c4c316bb2d743654e5d81660b9a5aad06d04e1296e1788a5a80ff0d3c03f484f815e2d52074c0e9109d2ca62b18b28931b157c4c640bb8d9a397405d9051002d2b760198adc82df01840b74a7180c229c2075c1f501d51c8617687209a1b01846864fe5869620aa397c5df0e5e2f5a7cdc74d0dfa01c4002827c967b022459e4f09809e41aa77dc263055d3bd635887d09dc3098c6524dfb820a45f263fc53918fd312e13182d49573082c2d449d1957216346fd8c4a8fef1fdc5c148ad915a0dcc4e846bf8aea1afa02bc05700b6079a76fc08f012a11aa769c5171af2145274ccc0518b13a2e72386ab129d39e634e869f023939d61998035025606dc66c4e558d8a0a347454e43877e0f147bc4ad386e22b4a414c5631051368e354869b06b533e62fe86ac905320a40714cdf8d8a1822099c33302652fce10e83ce8fbb15b4768813b0fb904ce7ef813300692a460f781eb02262a425bdccdf16f633e25a3cbf3186d2cb626983ea96370cb46ca47b78d8e1eda360c6c1163527664ec8da3165a2d1a4e6c9cd13f92fe611e8d9497ef0c94542481d97ee14845fc41c7903a071a6f3c6c31bcd276e04a89da85b3390c16882d91dc1390e76f82d31f352e462448598965306e4594441f89a22e42050c0a1083d39065a5836d11cd207640e918b05a609d26bdc23f059506066bd818102da3a324edc3db006922f645e89da97672edc2958bb29c77057c00586d09c730c241dd4e37881e0faa45ec373117938ae18082cc9c130f9c2204dff873e3766355834295270b445494dd39b2a253c6e3c3050529368e59689ca9b130c243364d79892610625f9cbf307262e72674c37511791f7e3ef87db0d0d336626a811c826704cc0db811c982b1a2460a8682970f1b1460286ac87330e645c349cd86e2273266ac3d9189d0cd677a8334991703541db4c598d8e379a628c13100692a86552852b1541313e194832b006930161978c0498532f443424c198d8e3d7a60ac48b09713016198803497f7122425c4baf860e0a5247ec8fd11f214c462348fd8a5e14ac47e4b8d9f4e3eb41bf8f70861f0bec1874b87975e0e745ad4b7b8af23352296c52d189d2dd62b68fdf006a04cc214491b9b820dc448d4a07991637fc628492b815e205a492c139068d246e6018bf70a562fea48cc919124a15fc48d4923925615cc491482d80ca20b24ecca0713b222ea5a3c9d911450e661cc8397168d045608a81170d59085e10b80e296ab15bc2354b3b8ac6106a596c3731af12ca626c842296371ad467443ad875a038a0ebc1d719492b662948912955b2ab46254523989e240c2918c5a958340c442f8437084d2af67698c04957718cc55cce2b18952ab6556890095671b0c3024aad8a463162539cb830d960dc460a4a5f8d661adc6774a4381aa0ee24a3ca5f1675244625684b5157523761568741054d233630b8a1a91870d9c53547fd8d9e1fc23d8cfe119491cfe32f86848953035c2cd438d896212a407140a5925a14a466c4025871a2af4704838d014a34bc65e8d310ffa1cfc5c486c7004a33ec3d88b2d06e239e41d58c22804b0cb46d180248e7f0e340528d2f1a6232f4466838d014a34bc6d1873e8ffb0e340528d2f1a6232f43fe8cfb0f622cb41b98371118624ca3fec7fd065a02941c68d2f03763c2471b8dc68ffb0e340528d2f1a6232f45c487fd119b33ec3d8873e91873bfc61147fd814a0e345c48d2f128e1aac784873f86ce2cb2052c0a50d2e2ab2052ce0901490d862928a72849b08fc83340a58ffa02941b0873f071a093446147558eaa237456c475586ce2332126c7fd014a09343aa40a58ffa290c1c6873f014a230e31b8e411c7102960528755871a1cfc4e18ab311861d541b687b11221230e1b689388ffb1cfc1c688c30ffa1cfc1c68a970c6e0dd4460837120e238e2539c53112391ff639f838d0ffa2c6c1c6873f0ffa0e3439f8f0914e60dac559cb7516f61ec45c64a73981a30a43d88c1891870cb419387fd96aa37623aacb7b06da249a39fce43071b0e34196824f0c6638ec1c68633064e29ca34ac67d22cd1a3e36186ad0b2317246c4438d8b220e3412786330d1e0dcc1b3892f1d322e1a347c591071a18cc6e94591849e0e343198b290b22290c4e18b8706da24ba2c8c38d0c662ca41278c2106ea1ff22a5c3f5073d10fe02e83fd006609ba20ec68f0a950e361c6824f0c66395432083731dfe230a1d8c5890e7d0e36559863314e502962b18695128d009656081bb09a21d542b1838d1cea10742c883b1003a0094019843f014a2aea126cefb03761be473a838f08ba0932559cb1b049e2b3455c8ab29fc3097c133803495733c243d88ab883af1be40eb8342959b18cc5664ed386e22bfa127cacb158509360dd838f049a00cc2b1875509a2164420e824f20b610fa5b8cb7118152c962698a849487290c22e8b24961b0dc45864ac3958618dc6974b7196e22c2272fc0f90cee0bc48b34ab98c82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb43cd827d0ea2162c8a54e7386ea01da5e7d09d0ec247c2164c6750bb61c7c0458089001a3aa4750879b07120c0416782c88e3f0bb4031871f22ce08d411d82cf1ce63aa2101c20309362f3c54e8ea303e207dc8a84bcf87c2123403585db108635d46b98a8b1d5208ec6a6879b0e9a435c16890410dee3a9471084571d5a211473d84490e82411c27a84d102ce3a7c784834f02120582101ceb30c7a3abc5e7905083f7080c0fd91519d6e154c7504bcf979e154c8a2ceb720bf080474f4447892601ac421844701c6040473d85ff1d4e3c0603f8e9e888f17b475c85ff1d4e175418483030cc23aac7548d4d213a1d842238eb30cfa2f22683cd751ae61b52213c67701f211cc2138407224e1e9c253859d1b022f3e75081f91d3d109e6ba8d7307a23c0482f8426967f341c59f475b87ae3ac41e98ead0026001c00783d105e219dc07c847300ca48cc3ab89ad23b216242dd872b0eb6112c253859d0c6a19642ef8ea7228a3adc5e78d810a8e3a846df81b51d4a0df415c8ea9085a0b3c72f514581f219dc25382f10b3e1c4475a8ea3056e401c73d463d8cee0bc407c9145062e176423991510faa18f28a8c67705e203e48a283170bb21b948a5c6410c31452614e80b4a28b1764178867701f211cc3b0875d0ece449c349858914ea102c32e86e1094e0f441eb857908963ac47808eb684e70bc433b847301f2450475c9145228e43c418b82cf06362f241398eaaa28f1e6437f8a75000e01ca139cdbd1d4e0c141de823d0bb215f430d8375106a0edc756896504e545168a0806d055d450617880f91b7a3a9c33b8473053e3a9401e80730dfe1c048788589062e190c3704ff785420a8c7538ff71d4944fe18d8c0b878a3a8a4acc47309023acc75d87af12b212cc41048fd8bbe0f4c240840c9047208c28d48938bd6224a051c0a303dd14b647e852c961332948368ae180b20532474c8e915c20dcc1b78c0a95c32b841ba8b08918323046eac643120d22fe32088be9563375459948bf8c7e2ac2285c63f117d141628585050d593a3e286850f20f930ae6158e8f02ee3caa615c18d18552d1e1cc8b468bc7170c2f148df81de237a48bc89f122d3c6e602894e921b17fc1a048e9921a232c1b888e89e232adc7884453a27a3c6c2298eb2a27b11542268eb08f0b03cc3c2902ca27705c40b151398d6208f4138513783e613ec0b1513588e616942535131803e1062727ce4f13a51bb607386eca25b1134816862f0f4a2f94218502d889a40b2892ca0d0a56284a891c48f01c53c0e0288080951b0bdc546495f94b2343446ac0130809227e44f88d512bd310e2cb80a101c526be4e589af14012a7e31f8a9e983b310c60dc63f18ed05fe60d817f18393b460a3856d1da13a1e09381d489bf130c29084de85cb023c04982e483cf0eec1e440a18d9a036c04a80910141072e047809103ce024c0e58e869def1a7c3548602900b0a3415641cb8126072c7818ef702e220126d5c69f1b55448675285cf1d59447626485330a2d44668938406a22f0a3430486a906b125be049809112dd02de38280b7178d4456146861f054d24961318924a22700c426b81bf10c5444610c813b13f5443613182e08da71b4c29b85c0a2170a3431051059a6a18cc6a351038c1a1882880c6af0a82089c29d50ff95ea184c57b50fd8aa6164a87cc04b05c543de1848dfaa1e7029c173462b8be60a9203ac62b00e91e2e863878aa1df18cc57c50ed892e1a126e8ccc11ba23462624cc651ba23122871cc750c72321a4aec989024a2572498c6611bf5248e3308682923324644918930a1c3105428c508381f2420a86fc62715651fa635787e8a1bb18345e583530d59436e28382c497970c145e550d9822a00d274cce99006938262688e088ebf158420d425981e20bac11c803d05a20c4c3af8258a1ab03c433e9068a11f423c85350d389921b1c28b4bf18d5e1b345f8494589922512866c1cf0aca14cc864c05b0749431624b8e8ca187044c08b8422a17f15b41cf47e1895e1f8285dc34b216942de04983031bf542d617c8280a167177482547338bba0be43994dbd890236f2858c303059942be14682a6a1573ab47538eaf090208dc1e9872ea14f00f40384e8d861219a20c5c173030e062c74650a584960b0a5e7c48f179d41ee2b2907aa14717bc14a509fa1e20c4a847d1d10625071685481c4a10f155410a4ecd890a3b3283bc01b20ed307e190838282ff05fc1028c1b183d421623b84811dc5420e17890b114b541fe75281a31d5141de01883fc838707cc0e1506b83e605cc0e1c1c302b941a6175831a92f708dc13e497992fe25ec2ba8978a0cf091417f8292a0b701340a85059891a0f84094426d84da02d4829c32500b20d0a827c5db17b21d442c58618a09721f4203903f801e40f600a871e8c7b18f431b86588bc7184c2f15037835a0a925a6d037169a0dc456a503786d60d9c570503582820d1a619c0f1186601ca819c37314d540c66e98c051b2940b623884a284e7017413950278cbe1812811c28b01c540866278035025a0d0a6e9c5c908261822316c4c30a4218b426f4bf9864a2fe46e9501f828e41b280ec6ab0d3e14525fbc6b117ed406e1468356931f263c3198990a033088c1e75017856a0a9a80ac0f908ea42ca64cc6cd1931404e02e89da9b53) (ReplayFast.packedGroup 6 0x45a63a69041069e058a8b2c2fb069e0a028a9c01104f938ee3d387a3221238ea89ec5f314da10623eac3490faa3a7a899c1c9037d428e0fa82ef0da1415604582f5225d356606080cb1ab13fde14c83091d753566239847108ea11dc7578eb11d6e3aec2239058950f0f7c543496d80d235d46b990a700e23a9401b823d007e00d41ef8eac90a70adc75681950b5e3fdc75781011ab23acc23983d300ca019c81580850e82006475284f31d3e3ae429e82a11d763a9c3d7896d01f2364c1a78eab06ae101442981ff226535666ac8ffe9fef141c2a14d6b81ee0194238808d1b2635ac66d912e9ad7449c3ca916319b6364c23883d7224e1e5427a80f700ca023436890bd0e6a1d745f28d6b1d4a41544e390d101ae16741e285930a8e10bc24f831a9ad7364c032808d08e203dc368875d07ae449c20385d5213a08146b583c5210627f418d8ebb21460f1a6b5cd9305423fdc7538ebb078a3f946b5831b1d561754851c66f0f21364e17482eb05da0bc47548ea71d76091415090a29aef0bb4239806501f2125c2488eb71d6202346c98ea303ee44bc8938d76a1a3059c72fc3c50429364e046847300ca364c893905f225d364e1eb9165080e177475c4be780ca03e401e80730dee2f9c75382ed167e3aec24b84911d6e3ac482f8b2297cf03e401e80730e02162437f90f10dee431c5f385d51a7a3aec24b84911d6e3ac46bbd1610f2934f607c82f104e619dc5a9831705a23aa25f3c46f01f2399475884911d7619dc213c427094d26ee7548ea505be0b444de48d59ae635d400e80330492091c46a824504a2035c080810305be091475482d11d6a3acc75185a5006635d46b983111d1e16fc4dd48d58a0a0c4406b808087f708f414e8294853311fc72f8eb6817b0a64753817b017a0fec06682ef05e23aac75d879508163ac42ea84911b1102f60348797228641043808bb1226e05840b18ea11d46000c05e81ff040202440388eab1d6e39ec182810100560c343d78eb922be3aca1fdc2991d4e05ec1fd8e7b01e2429c37b90eb02c2058c00980cb08090fee0bd83fb08e603e4202800f148e3a8c01591551d710fee75983fb090211fc75d8eb7060e397a1fdc51d0f863ab40288795080a3ac41e883fa853305ec176834f046e367c6c9874d0ea241048a188d502c100ae29e8ebb0202019c20183070bde0a845a9829505322d241f98ea900560cbc75282df1d6a0b4474f84fb136e14643d7894e8a7b14f474f8d7702ce34f475382a10a7a3a7c6bb81671a7a3a9c24081011e063ab43e18797224e41043d390d106920d34755830517cd4346033816102c62a240ff820101223aac75b8305061a038c759848f227a1b8269ec2f10902177c1a782810e9a1d4482091431a7a05826bbc1011aee3ab41e991531ff643447fb8eb2a2a704046bb8ead0a7a013c75291531d4e0a84042515391fa177c3cc908917b114f674f84fb09fe14f475a8eb70912454c759516587ae11e43ca840712da3aec2ef8ea705420fcc8ac8eb492db459474f853d89ea040427d84ff1d6a3adc0ca82b70b5e05ac2c9853d0ada25b28b2c49722c73adc8b0c4ff1d3d13ce1e984731086457c2e780f90cfa35442ee8ea7060e45842488eb1205a13cc02451618202019c071515b81e601ca6a8cd51080d4556421810100ce456c1eb8eb122be455424891610bba3a9c18380e2a2c311cc8ac840aa2b7456c8afc63d1d75457611e8b54a2b711cc8aa840522b313ec74f51559086040403387992112455489387a708e6125c75b859f22af03e433e84a6a2ab038c1748303060e3aa4753823b0bba09f28a9c2b71d5a0f4c31e8eb91fee0fca8a0ceb5056e3ab27fbcff7228239ea3adc2d1062d15ee1df9068884f12043778e6508161d6c758857b084e3ada5f3cbe7010145462ec912114ea354672686188fab05cc27547b381163542397c07d1d3d0c2e045808d1d523ac42428a8a802b0aec75c8675009e177c240830b01ea3a8c8148eb50d92186c3e590c721ae0052185c2bb1d7219d417d84810bbe45443ea865d0ec2040c033904b06360e6c75587b3058e3adc397848907ae2a2c1858eb0a2a3177c2409127213a0056203801517ad3b3631e8eb9167e39ec17d85df138e04047518e9f078a0d3c52d904d05012cfe07c82fb1b790c2e75482f3061639ec0788dbc8e3f3ab422bc4571d990c2e2428ea905e608ec2ef827d0ea2191413b809500ce040c02782bb1d721c7c18580e28e3f450c2ef84810e3e3adc1648ea320523ad427b840a859303d40fb82c88e3f121438f8cf522862cfa8a5c2d10dd53c26033810310861eba72fc47908e63ac4759809506191c7e175823b0bba09f43a89143011619d431e84810e3e3acc07a84891d462cfe2d88b3e8b17162c7548d4d0ea216ec32c862f1d622f3e2a990508b17124c0338a8b020233d2101c0bd0bb635343a885bb0b1618bc758820320a11ece241905f05910b1e33a85db10860bb40318235001a0054002823b1d520c0416382cd059e0e2418b8ea10ec2449c5a18a7500e63abc73d87b31d6e120c0fe871e8f6701ac1808493061a2a2c759810108ee397c0f88ea28b1719d42ed884305da1ecc240847709063abc7598eb700d6162c002823b1d520c0442c830d1d4639ec5e7807305021bfc1a490f122ba0ee22c5c6750bb6)) (q (ReplayFast.packedGroup 6 0xd341df877d074d0bce29e8ffc8093004430e8eab00563ae41a683bf00923ad4163c17b0e4d09fe89089ba84b70044421810100ce0c1c3ba401180563ae40808ea7058e0bcc75a8195056e0044757858d20561d04754801f006e3a94890823b0fb617546a6874909e20b4412d40119d3e3a9c0158eb90bba0bcc75a82b71d5a0f4c4298eb708fe101c3cc90890f2e41041a7827f00221c0a179c2c71d4e00ac75c88430202019c27c8ead0ce23acc24582f31d5e0f4c3b98ea915160c0c75588591d6e3a7c23f83510e651dce753802b1d720bcc75785dd058e19c475984f91d5a210c0338dfb06123aac74f835109da1d448a184fb081119c6163802b1d72210c080806722aa3abc24a858d1d52038c1638ea700563ae41848eab01f219f41a58bc90ab3413427642f39d3e00ac75c84f902020bcc3a0912102f623fa179cea705e60b1a27cc2c71d4e00ac75c84f90ab23acc8aa8eaf05e71254179455980563ae43648ea71d3e0d3c2ac8eaf0bba13ec63e8b6b18b636ac6ca4559858e122c27c8ea705e716341798ea889f3014433842c789f20adc75a802b1d723a9c75d85db05f619d416344f980563ae47538ebb0bb60bec2ac84f91d6a0b1e364861b0f96435c85d827d13a20b1c75544f99d7615640158eb91d4e13e40ca874a8ab300ac33a8eb889f33a94890904e85e708ec176802b1d72210c080806702ce3a7c1a7827b01c61d3418485571d560efc393402b89f23abc179802b1d5513e608084f91d4e0a8489e853d803e020227cc101138e3a9413b878f1d560be41a58fe5077e1d3484e90410aae1d8429e8ebb0b1a360c754801f05a240ac1898eb522ca13e474f453d8202271c752878f1d563f9484e87610e9a155c82083bf069609dc52d8eb31d3e012475a84f99d5605ec0ff835706f6058c27c8b610b623ada015c02b0ab23a9a179c53d1d76187475382f3091635dc759461d82021dcc0408773060a0404033829d05423a9475c88430c3a038c757897b09163acc279c4f322aa45024bdc84300ce3aec8af85d90cea3acc42c9029090a3adc75a8eb10d9213dc3ca8e4d0c351dce18280670032013c0288ea51d5a1dcc1508eb90c3a3abc1e984f31d6620ae6fd8ebb0cea45423b9c01d060a0a543b98eb90be617bc757853d1d751dce028804f0dcb448450a461d80ce0404421830501c6121c75984951d7619cc2468eb109263adc237860f0d0e03e430e8eb5056e119c55b8c3e8c3b1b242cf84a70f4e1b9430e87730baa0fec89083d900a20ffc1b281cf18d11eae3d581628f1f29fc17946d788023ac2327c41907b23ab2024c1ff05de0efc0248e7b01e201f40bb8ea7118a020c87883a707420c4c18d837d059e19bc2168ea901164174237864f1d760c1c2ff866a809307fc080819510a60adc3a090e5010a3adc7568ea50032007c024878112f50126884909d0f1e1b5c41584f51d4e0b1422482a11d623acc75c83d500911b5e03581ff00c22ec40b18ba51d42059c0b981770016000c0088ea31cf6214c15b81011d6e1d040428ea517b61e0404186d7213a20ac75382a11d724484177825b05a23aa4547846f090e45944d64bdb82ee39ec0b98ea30202059c04290e5003e1d0404881ff12f701ac17783bf074e1b6475d84950fb6360c071828b054d163624a81010b0f019c0498db88ab304044e38ea51fca42743b08749229e0efc17c853d1d76156475483030126040403390b71d6635dc07145598202271c75282d1057218c418a42f38202019c1798eaf0a7a3aec18485139086038a179c06702022a2c75489c71d4a0bcc11b827712f609ec3a4914f05721d342ac8a071d7618bc75882c507c241441018513056e01444b883fe8a270b1482884d10a8e13d420085d51c420f846ab8e9f0b1a3a845e78eb70a2608040ca85450b3a161a53fca7f1d4e0a842f98a6c94ff1234243849308de019c0808a071d760bec08089c71d62023475b8eb301f23a9411b827712f63a7c13d90891759281e1848d83092a00b4071497b92f63a9a4e8c0bf050225ee1a78e9e850707fc0308351001a44bc230909d00220a0a006c00b001a305a38cc67701f20ba418283011d4e3aa47668ea51a9a41343ad4655811608ec5ed458d850629fc5d8430f8cee3772101cebb0902120c23e8eaf1d6e3ac42838eb50a0e38848288d030b1a281c32a89d1190505e623e830e81bb3a7c1008eb703f23a842ea84f504763ad40bc8eab06123aec36180e101ba03646ba8d730a2e104c5e78eb10c5e452c7529039006a046438c82031d7105e617480d503fe0d44141874d2082058c0bc816721ca39ea079c5d505d2014402e8e7b1d4a2ad407990a70dee435c8478ea905fe25ec753508f9d4a1754158908f1d4e0a2c8bac2df05a226c28b9c66f0cee12f4759508f84720bcc13e475385d60b4484787531b2d31661828d751ae600bc08c91730d5a3164361829aa2e700c40178091060a01a42fb829b0fb6378c8b8cbd10f5d45be86390eb22de0d2474f817702c545be22182b51d5e1754205516d88ea482a8b4c4771d6538061c48dce821b01ac0864dcb80fa3a9a086c38909262a2c0868eb10aa63802086c38909262a2c180810d1d6a141c188803305990436030838902ea04340e48dcaa2cb03e47594daf89ea0bec8b491650bb63ae415d8daf1d49) (q (ReplayFast.packedGroup 6 0xdf412482e90212136408d84d51d3e29947508eb10cda17542ff8eaf016e166c75b424985da3a9a123c7271aea35cc7478eb7048e09242828eb5048a00cc00e84191d763aa417b808b01f2035c2468eb10c5e160c73d82a10101160e2cf847700be319c3fc8be9190a318425385830de51c9e019836485fb07dc8b642fb80c23a7a037c17103e604240018a89226601ba0c4c47705fa44ba024cea7046e3abc5eb8751213a42248a1818922c63a9c757823717ae1d34820909d09020bec0b3806300223a8c13f8eb301f2336c74f912f069e01220c4c48105f6177c0b3806300223a8c206800f03123adc13f8eb301f2336c4d6418980223a8c0fb80f5225d03be077818900e10b1e2a890dc84ff040c244810d1d5e0044751806704fe3ae442180e301ea0b1c784830706063aac7538ea903ea0f0c2ee8d4d0e9a42742aa8761042a41a42ce8726858f3ae40818eaf1d7619d43c790930f7a0b1a3c7ceb91d5e3aec2ec80670206210c071878f151e0a741458ea905be3a941688aa88f1f3abc75d8ea7002a0a9a13fc2bb1d4a040c244810d1d5e004475180f51b2609fc84982a11d4e0f143c78ebb1e1219fc75584bd03ea3f942ce90870e991e3e0088ea3078a08dc07a806717ae1d3484e85550ec21ba418d8ea922e62a2c2ce8eab03ea085213fc2bb1d4a040c244810d00223a8c033827f1d62025407183c50f1e3aec85582a1060a0f1c4fe478f80223a8c1e28ea51e120c0c1e38ea905be2a4a3bacd0d080909fe0868d9300223a8c07a82bb1d4a040c244806704fe2a3c15091751d5109fe7578479011a01940088ea31d4e42ac75d8f091d5607d48608fe4821b0044086801f07b20f843ba8eb90efa3fec13f819a8efb364c0088ea301ea0f84758808d07b23ab4759846708a611c43be8eb50b4a128443587a319b61b423becd9300223a8c07a8a5719b617b42f98ebb1d4e19dc03191f48eeb04341f083d91d5a1dd423384531d66183c33e8689187d1dd608683d907c209fc081801f21ca00440cd427f8926141c2d68fff0b261584235410d8926004475180671af20c4427a85071d6a3a7c0868ea70bfe17cc75d8eb910860bc43ba8eb30206408c13f477588ee1dd213fceb900ce040c84987bd151e09fa3bac1f300c203e42d286731c76129a086c78f0eea3acc0088ea305da35e42ea8493062213d474f81f30efa3aac07c87b3167a3aa40868ea08f1f0044751849306223a7c0f984f51af21754066834f0f551df61a88d8f21691dd60088ea309260c4474f81f309ea35e42ea806702061dcc75d8f091d56210c1a880e302c60c0c3918ea921122e9a3b9c0111d463a7c0f98dae8edf13d4188476388fe3abc241847b1d763ac41f08d828e67092c166473181ea03c4396cea3002239ea393c66f09791ba617582d11ab913ce17884f28cf305dc73d467182e63a8a30ec7252286102a2ebd04302c5173e0c38ea28b9b1204241847d1d5e163675b90db1d6114f627f840a8a03120c1508eb905e219d407a83c5175a43c418d44fd869a3aaa27ccd0d148e022c0078ea9081a17545a944f38cea0c6a278c2051d560f1c0cb83c3069a235a216c7b51d590fce12283a6817f02fc2ea82b5074f0bac75443a38f5e3ada05fc3d7019a101c8a18701017e0e1603b81771d3d0be6150829f0bde39ec75282f91d5e2f9c183866685f317bc18384950ccd0b1e75683d322a1074e15081118c7a3ae2015c02b1d66004e03280111d4607cc0b9847301ee0d341e08013058e1c8c88480830ab61ce482a837b06ee085410785a303a6022408841d383a61cb47f1877711c60e841d182fd19450b1e0088ea303e601940ae800b02230bbc3ab401380223a8c07b847302e607cc820855502c60574275820f09fe140427e81090026044454481c91d6e35940e98eb10e6235ac3748eb90bae173433c8d5084ab0d3411b82f904f61d3484e9041225e0126005815c80570d340088ea302e607cc0158ea7046e0be413d874d2082058c27a84ff1d6e16b45c8402b80223a8c1c8802b1d5a424c15083c7009203d4177834d078209440b981f3059e0b7c0c182b10ec21d743b191090dc61df42aa84eb06ee0e841c2820e80933ae41a683c116960d341e08173051a2a4c754842d06fa212c3c091b50dc61d8c1bd870f0c2a2ffa015c34d00223a8c1e0839104a207cc015895100920a841e382ef139620941288065135e280412a82df220e2d4c24085ef1d7501260088ea307820e4475c85cf078e2ff2015c011078e2d2a008c02b1d72004430e8eab058e0a741d3804922422d8c15bc34d1d3d012600882c7053a3a940248eaf0c3a3aac15b8eb51d3e0d3405ec4fb01790e9e0248eaf00563ae400882c7053a3a942798eb30c3a210c033828910b23adc1d382b71d6a3a2c36484f718b50e9e00882c705120124757802b1d720a7475284f31d66210c0338ead07a620aa163c0110c3a3aac1638e9f069a2782163c02b1d720fcc75a86c900923abc8aa8eb321260b1c8908a52858f0044027915c84b71ef4752404980221874755802b1d723a7c0248eb710a6124c75a825b069a0efc163425b8022019c080884301c60c1c75d88531d6a187475586e30ec21dbc87581ff069a0efc0bd8a5b02c63acc27a85b10b310126008861d1d563a7c0ff825b1d760bf436c80490ede) (ReplayFast.packedGroup 6 0xbc237848108fe3aec75b83070536038c198811d09b2059626a84a881eb06840af8eaf004600a40178165060a1cc407a829306920cc408e84d909aa0584237847f01c612a475b41619d3e07e404480b7021229c482e81730e5903d60d087311d3e07e4044815f1d5e018405b81691d76058407a8481053e39ec3688ea50dee05dc853416982d23acc0b283050e623a7c0fc815f1d5e04240118029091637ec0718ea30842040c37b8e7b21d605c42cf4169851a05943988e9f03f202240af8eaf00c202dc239878f135a3aec87885ef1d7219f418d83bd0ee105963988eab04063ae42f78ebb056e057c757848104a63aa40b280eb82be3abc74f808903f2042405b846109f63ad427f8eb714e2059c03089ad010642f486780eb074206bc75183bd039205a2129c15f1d5e3a7c04481f9021202dc23084fb1d6a13fc75b8a7102ce01844d68083217a433c3e6837f09de072407583bd02d23a8a101ceab0342057c7578e9f004600a43078161060e1f2c101846f08e6038c7598a9d0842040c75186f71cf643ac39d8171069213c2101c15f0342183c0b083070f963a7c0fc80891d5e018405b81090eae410415b816f8e063adc24b858282cb0df46e741619cf23bdc30186a70239057e0b0815f056e3aaa0afce9f00c2057c6b98d7504a6080c753816f1d4207e405b808909fa42f48678165051618042fc816106920424018801b004600a401783bb06fa0ccc6f4872709b206d42a490510b360bd227ec16504a6080c753828b004600a407280f901c6121c759416f8232046c393416582c23a7c0b7816487270c0475487310f6505be0af825302c20d2474f8061005e17fc2f9906705263aec75c8ea9060a19d43988eab03fe05bc5a7839321e241a2101ce9f069e05820afc1611d3e145427e815f1cf611bc018802300521604071830904063aec22491688b03040c0868eb308ea3ada28ac15f1cf6004475181731d3d057e74f817702be030403b415f806211bc08480cb1d3e1bdc875876f02bd094e01882530831111e33786770f223aea1d4c03f01f21e142518eb108962ea21d3c3891d51094e0b083491d3e00bc070829b02cb0d3c753416182c2124c75b8e9f08de08042438eb301f2042405b848d1d620234538816701ae006c872867882c33a7c05b803100360c4420c84f50baa094c75981611cf600441d381031d46020487281f30516059c3d58ea682c300c418884d509ea106474f810902c2141c75b820102ca41040bb87310baa3a7c05b8d751ae63e6c75387270bfe046475d8ea109062cf20b0c73100620c4426a90470a2a2ad40b090410dfa01da129c03106223a7c1298eb70a0e3ad421583a91cf510ae008810d02ea3a8a1d4c0310622094c75b850702c2410455a86fd02f9094e07c80310832175418884d509ea3a7c05b81091aea35cc100847508c202240068ea11d4e0464393417d8e6201da0bcc83f000a09ea0b0ce9f021213d42838ab502c105be74f81ff0116018405b8109006205bc75082531d6205f47538351075205e43c0912f0742212c238847b077a3a8c7598eb70f9e06e480043a988de124c24a8b4f1d6e0ea475d417d82de3a8408d81191d3e07fc030802f1aea35cc393817d01c211bc249849505362d3c75b8ebb06920ea60418bb882fb35cc6ba816f1d42046408d872702f9094e0b78ea1023604640188d751ae612341298ea70e4e1062129c48d02de3a8474f81ff0116018405b810900620d440bc8781225e0ea45e784ed1d6e1d342c29041174905e6884909d02ca1e1c5d3416f9d3e07fc0848729036a151c3cb81091d3e07fc39481b5016e022c2a385490b023a9c1a8816f1d6e08ec0188179025213d42308bb10856094a0bcc5d502f22e9c75d874d088e46d44258ea28a93124c2468eb70a923ac22c0c08b016e3a7c0ff806103421cac3ab9041169e1604018802f10563aec42985d50be6414475c8eb10cea18bc32c48539d3e07fc05b8109006204a427a834d08c120ae18385ff0ff11cae018802f08de1cac49d85ff06623364094472b9d7611f43cb47299d3e07fc0458061016e1ca439591090eae1c5c753882b060e11bc0188203062120ae2378e9f021200c40118029005e038c3fc85ff1d7611dc7598a9d074e3a8c1888d611cf51fe614d8129069213d45d847178e52427411d835104f5193e38b90070baa00fc32747db836a11e42a38a651d611f2e011802901ca03e4071848b1d651e5e8288eb08f1f074c1398e7a8e4f17e430086ac8de70df416640f59d761204032808900220a847518eb903e20f1407a89ad21e213ca2cfcd5f02be3adc27a84fb0b323ad42d785ad020d160e381815d02ca3adc27a84fb0b323ad42d7867088433acc54e81031d4639ec0b88076874f008c0148103084102de05b82f11d750bd675b8bc71d6109261d38164816f09241748109005e02dc24a849709223abc75b8eb105ea0a6c1a48e9f09fe1c0c1d3d0430f290bd605b84951d5e124475883d7092e3adc12480cd021200c400d8023005235d46b985d5080e1e4c86782f506fa0ccc5e382f702363a8217ac0b70baa124475884971d6e125475782e9021200bc1668ea905ea3aac1dd834910aa3a7a05bc2e9005e02dc16683a6816f00a41748023049200c400d8d751ae60ccc05b866d05ef17dc67c40b78062)))) (q (q (ReplayFast.packedGroup 6 0x3a8401880e10172023408cceb10223154c53240b980763a9c74f8061016e44bc84e80b91d760c0c2768ea88173057c75780b70bbe0a0201dc0cf1d6e057c7578e9f00c202dc05c80e105fe0c141838ea91d563aec04581ff0e6248cc01d811902363a8c08884f509f6164c2d78eb4822304442ea8e9f00c202e439880b705fe3aa404583051d5607fc897912702be102c757411b8172044414580cf1d6e0bfc75483071d76022c05b87311d3e01841828eab03fe48cc01d8119225e442407081090036221c52c86f502ce425c73d4111819e3adc05c82ff1d520c1c75d808b016e1cc474f8061060a3aac0ff923300760464070810902223a8c4438168823303ac750815f1d5e151c2a9870d1d61044605c82ff1d52022c05b87311d3e01841828eab03fe48cc01d83071d7603840678eb701d63a840af8eaf022213d427d8eb50b5e094c2c98eb10a8e1c32088c0111cf602e43988e9f060a3aac0ff82ff1d52022c1838ebb01aa033c75b80eb1d42057c75780b7021200bc2308a590692059c55a829702d609cc0dc90011d6502e60678eb701d63a8408d81191d3e02dc0848023005200bc6ba8d7302c202e40888ebb05ee047424b829b01c60d2423081f303fe3a8c7558c59095216640de8229076d044605c8165019e3adc0b0815f1d5e044473d81590baa102c8a18701070905be0bb807682b3044473d815f1d5e00bc17a40b982ca033c75b80eb1d42057c7578e9f016e00bc27a84fb1d6a05bc0ac81af1d76044473d81711d4616bc1298eb101721e3c2ea8294835f3a7c0b7815902b6033c75b816102be3abc03080b70212047424b87572082160a0b7c165019e3adc0b080eb1d42046c08c8e9f016e04240178d751ae605bc73d80111d4607cc0888ebb05ee047414d834914e104460758ea10236057c75780310036008c014802f1aea35cc0e98293052a04445c3416f82be3abc74f84fb1d6a13d40b280cf1d6e05840758ea1016e0424018801b004600a401781af02de07cc75185af05323aec15b80d70b2a06e40b58be704e640844fa8ea485eb09cc14a41118bd2044215bc4f502be3abc74f84fb168a3ad214cc4971689094e24790fc835f033c75b80eb1d4200c404680011d6201c4247855308821c042c9844b0b121674250416f80c229c491986570692450c003829b0baa1bba0b2c0cf1d6e05840758ea102be3abc74f8061016e00c401180291d6621642448ea301c607cc0818e7b02e2059427a84fb1d6a16b42c985470aa63ac404683d7217a195c5f2803f007a10bc7568ea5089636fa0b2c15f1d5e02dc4164161804600a407280f901c6122475940cf8e6203ac750816102ca0d2401780cf1d4e0c1414d8d731aea046c08c82f710fe3aa40458ebb0baa0a4c74f820102be3abc27f8061016e04240118a5924661e3c8a18eb30e0a3ac40b9900f1d4505960678ea702c23a7c100815f1d5e13fc0758ea1016e042439884610116380475441618e623aac0af8eaf02123a7c15b87030e4a450c88480cf1d4e080427f80eb1d42046403080b7005e118482a800f1d52103417f85d5023a0a6c75d894f0db2220208ec0eb1d4200c4017808b011a3aa40b08eb0819f3a7c100815f1d5e13fc05b81090e62047473d80111d46059475d80cf02d305cc52c40cf805e022c75480cf216105963988e9f0402057c75784ff016e177c07a40cf81d63a840af8eaf1d3e04241be83891d560d4438180cf10950476398811c82c3124416681bd14c9047674f80b7040201f207ac87d207e1032075c15f1d5e3a7c03080b7011207e407a8ea7035e1cc42ea80eb1d6e13fc23f9233228640f420640eb81d63aac014816f00461cc417a80e3035e05a475d80f51d4e068473c815f1d5e3a7c018801b023a11e423982991d623acc54e8e7b12b23a8c30486f10cfe0d246e18252823b03ac755802902de008c39882f501c63a7c0fc80890342018405b81090062006c85e90cf02c20d241dd837d066606d408e854702c90586398816081d703d47538e9f06a203aa17ac1691d763a7c0fc808902be3abc03080b708de124424b92331d623adc8a183d709fe10120d7ce9f01ea3a9c1a781ae84a70eec1998d84835f05bc07a8ea702be3abc74f8023005206bc23784730532038c101ca9d1cf61bc475141af81d63aac39881691d763a7c0fc808902be3abc05b8109004600a423084ff22e23ada075c16f0e6203d4753802f035e094c07586f31d5106be0af8eaf1d3e008c014846f08e6038c7598103153a39ec6aa8ea282df1cc40b48ebb01ea3a9c74f81f902be3abc05b81090062038418483031d563aa41a8837f0e2e1f6c129416981ea3a9c74f81f902be3abc05b85df090205a4398816f06a20e4c755416982be3abc07a8ea70bbe3a7c0d7834f02d106be74f80f51d4e0d3c0b7c15f1d5e120474f81f9016e022407a8ea70bbe1c6a0b4c15f1d5e3a7c08480230052039407c80e31d6612242428eb710aa3ac207ac731034203d40b48e9f02de0bfc1828ea91d560d34129416f82de3aec0448e9f03f202dc03081a101ea05a43ab904102be3abc084802f05360a541a483310f1e1184381811d1d6613d427d8eb709b23ad424485ad0b2505be0448e9f03f202dc03081a101ea05a43ab904102be3abc084802f060e0a6c1a4816e82d3057c75780230052) (q (ReplayFast.packedGroup 6 0x175427c8349052d06f63988e5e8093183c0678ebb05763a9408190e501020a8402441b9802233d20dac1f309f61dd20d7c4730f05062675780111d4606bc7538ecd0bbe3a945ec909d0ec206220d7c0111d460bc4239806501f2074c0d790f11d3e07cc1e289ad079e20920d7c011035d05f60088ea308e6124424b8eb11d6e35ac2d191571d7105a67578ea702d23a9411b817d1d762cfc5eb8e7b213a00443b081af9d4606261e28a5a82d30bb403280f908de3b3475d8491092e3ac475b808d07ae05a20becd7717ce39ea0b5cebb09223ac424b8eb707ae023403280f908de091475482eb02d3417c897912722c210120afc67d0e6212542468ebb1d62057c11e82451d4a2a54754415f891a3ac404684931d6e125475d873100460a5482f81291cf6004475185011d3d04a602f808d05e211bc1879007156e00dc1ec903a8237295c75a849300be35d46b9811b025213d47478e9f156a05f437b8701168643ac2c4816905361fe41a48ea102c6032c0ff8eab02be111c75c83a9200a3ab20b4c0f9060a0bfc1838eab1d523aec0ff808b0311046e1ec8ead007e0f84758849301f201cc3c286771d760c1c08d416586fa212a0b0cea900db05a4755816b02d23aac1e1818719b608141a4873100da008c1e38161051a0a240cb88e111de0dfc75081bf0392083c39c873d0dc643c40b2837a82d30bac045818719b608141a4873100da008c182835506a605a474f819720ba0f140d7896d100e0a3440741af88de0d2437b86fd21d615540b1821509ea16742bb85991d6d01be14683c5030e336c10283490e6201b40118093035e06d4755835506a63a7c0cb896d11de1bdc1d590eb00de05720dac28d035e0f140c3820500da0e441e3819711dd06be1428289030e1cc40b48eab05de05ac16182cf1aba060e3a7876082d7061c66d83490e620df44258083118a3a7a0b4c3c5030e336c10283490e6201b4011835506a63a7c0cb88c521e2156c1bd81651d52072c4b686f70dfa43ac2aa84eb11be35a475041658baa0f1439890690dd218547528b491d7105861e2820500da0e441e38197114d057e036851d031a1b240ce890282b33ae42f68eba823b3ab401f84470f0a1b5a08dc7010b1211c48048ead156e00fc3c286e10cde199c75d4119a0163ab2084c7731d4d03ae01e82f10e6236f40398ea70dee01a46be82f1057236f47548a8f1d4d033e75c867f0916126c0678a9d02063a8c73d80eb1d4e042474f411186be1bfa084c34f0de103ae06a80ea819f19fc24580cf1d6a046c08880e301263aa40848ea70bde1882088c0671cf6067455a880a82133ad4398867f0212435c08c86f7078a3a8c0088110821304246a6411985da1cc408c411b8e620ba41848303060e3aac7548ea706960efc2768119a13a435c3b086f706260b4475282bb022339ec0c6807681df0f646c140cf8cfe122c25e85ad0b6e3adc751876303ee03bc75380cf0213175431040f59e0239ea077c30701d717bc33340cf8e620bb432a872f1d52161c73d40c185ce116205cd08b1d4102de23e8065011a1cc4368809983fe3a7a03ec069151e3aa437f90f10dee1a4c02f884301c60c1c1828ebb1d561cc433a847d10ce13cc1cd8a8c807739ec06080cb019a01f4421803a80fb01a46e5403b9d4639ec0b880c1019601f475583c3016e0d2401d859d0b5a070c10a8eb500061ce45a180ee80770d2475183c31cf600ec065846f1aea35cc2cc8597013213d4363854709a22a24750913b0e3a1c8c867808321e206d4277837d1d5242941678182816f39ec0b884f0813311bc2cc80b90b2d01f67518e7b00fa3a9c237803b016e166484080990173360475884791d5e141c75a819912e214b204cc46f0b3213d401d81710182008c5448ea101320df437a83bb20820d4c1aa86fd12d902de7518e7b02e211bc2d6838d11063ad40cc87910bfe17f4757847909f623ec7588e090a2d01f606080cb019a01f204cc0cb08de166484084f50a8e35fc37a403b860e0c247538d551d55008e018815f1d5e03ac750802308de11fc23c81191d6d008e04c80cf1d6e008c75d811d02c202e474f80b7021200ec75181f302d100ee04c80231d7604740678eb702c202e401d8ea702be3abc74f8061016e004473d8bcd01ea1e648a190890e0205e40ab807681eb057c75780231d76033c75b80b9092e03ac75080310f2a101475883d30aa61104756845b1a0d008e0af8eaf00763a9c2ef80cf1d6e02640b080b91d3e02dc011802901ea07cc751801110b239ec59f8eb2813302e401d8ea702be3abc74f80b701321cc40888ebb0bbe0a0c75583011d521c646a68eb30ea2450c5a088fd1d623fe47564111817200ec7538e9f016e042418483031d563aa40ff835112f9026605c803b1d4e033c75b80eb1d423a7c05b81090aa63ac4046873102223aec1848eab03fe0262088c73101d63a840678eb70aa63ac42a380b900763a9c0af8eaf1d3e02dc2ef8283086a3aac31783011d5102e6398815f1d5e3a7c27d8eb509ea00ec75380cf1d6e02dc05c81f31d46004414c8e7b1b7a3aea05cce9f00763a9c1a7815f1d5e3a7c27d8eb509ea033c75b80b7021202e40888ebb023a0a643388a70822300ec753815f1d5e02dc2ef871b019e3adc0758ea100620234758848f022102e60678eb701d6) (ReplayFast.packedGroup 6 0x17740098ebb00223a8c18183091d523aac6a6904d0e1d02160238eaf00923ae40318ea70bba004c75d800d1086004475180670cfa3acc24580e306123aac1e183c71405018e0098ebb001a0044751830716a62ebc1fd8cdb1d52007475280810116011c757806500923ae407281031d660bac16884730d29011e0098ebb001a011c03180bd1d4a021475388d5175d02160248eb9008e040c759867d017a3a940088ea3010a1ea4878870f1d561e9c84e873105da08dc18d827b077a0d2452140bd80c6012475c804702063acc33e80d507f63a9c17680850f5243c4062408580c6012475c80131d76011c0818eb30cfa1cc424a80850831018e0248eb900263aec02381031d6619f4398884300ce008c2ea85ff1d4e0bb403187610ece42742c4827d046a08dc752804f006a02161ec83e11d5a40b4758406380263aec0248eb90bfe3a9c176804702063acc33e80c4808f004c75d8495001a210c0088ea300ce038c174830706060c247538ea91d5608ec02385d504fa42743b08c9d04b5011e0088ea300263aec1848eab06063aa40248eb9060e3a9c00680471d6619f43878761213a13b41a88e9e802700340248eb9002617542ed85d91d4e3abc0428ea507f60354031408580923ae400985d91d5e176c75385d5001a021406a88d5052902160248eb9001a004c2ea85d91d5e176c7538063810229b4898404782060bca009c01300573acc00690930206012475c87bd0dc9004e0c48013091a3ac404680111d46124c75b81f7090e3acc2d180491d7219cc07c846f01ae191400682f10d0e20c42528f03156d004e0098ea700223a8c0158eb7008e3aac0fa83c3010a3acc23b8062810b0034081808502ce09fa031c0491d7219d4322800d1d661a1c41988312105011e0248eb90cea1914006884300223a8c182830d1d661a1c66d82fb08ee011a015c0491d7219d442182f10c8a00340088ea300ce120c0fb802b1d560c14071810305f63acc343804790660f14841402b89061b64387865d0d261d72009c0491d720bc40088ea300563adc0fb80471d561cc433a80130e1d011e24180491d7200441648ea28057012475c82f100223a8c01580cb03ea07c47558ea10cea162a015c0491d720bc43988675018a004e031884300ce008c3b0875d213a219c13e8bd91d6208d475283e1009e00d2006c0491d72210c0088ea300ce1cc40068eb30206004c24380e305d200ac75d8047053a1d04753816700c6176c1e281b9021a13cc75b876121e2120c84e88691359011e0248eb900563aec33a884300ce003475981030026121c07182e90e6200447518ea5008e3a9c547830505160f1c75482df078a06e404582d10bf620e48b386531531011e0248eb90cea0ba439880111d46176c11b827d0f36427416887611d521c3c1808eaa805701244218067001a3acc0818013090e038c18382a700223a8c4218067001a3acc0818013090e038c1848eab03ea0f0c1838ea706063aa411d82e900461d040b3834b008e09ec3908ea10e9a07248da801582ca06fa009ceaf1d3e004475183c500263aac1e3834d002a0a74752802b017a3ad200aceab069a0d5c5a5401380223a8c0f9800d1d66040c39880491d72019c18580131d4e0a9c17685dd069e00547fb871a8027019c081830b108600447518305061a038c75b848b0a023aea006c73100923ae442180111d46019c0068ea7053a3a941e28e9f03e605cc0e98eaf0c7a004c0de81cb1d763aac2d1807b0745074e0248eb90cfa1cc40088ea303a6085439c873d221243c4834870f063a13cc7548eab059e3aec122844308b21f5475041d380223a8c2d1810d1d6d072e0088ea31d3e05cc1e283cf11cd06f623982150762455a006c00d1d3d03163988011227d0036176873100923ae40088ea303e600347578473216500360088ea303e60bb403180491d7219f4398800d018a3ad48fa847108ea1632062c00d00223a8c0f982ed00c6012475c867d0e6245b42158eb6801b023475880891d42022c75480c500223a8c0f982ed0e620b1420084f50baa0034141834910fe3aaa024c0111d463a7c03081f300923acc07c81cb05420a8c7538ea502e6364c1e2834f1b3e1d3484e9089208215543b0815d037a0c6c005849d1359072e0248eb301f200447518e9f03e601846c981cb1d76074c75785ed1b06100400f877d1d62425c75b8b230b461cd486841d380223a8c74f817303963aec0248eb300223a8c6b58eb109223a7c01181d309ea13fc75b825501123a846b28553106e164a12ac8a91b263a7c03080111d4607cc0248eb301f211cc368873503a613fc75b84f503963aec6b58eb1092243442ce859883a700447518e9f00923acc07c8d9308e607cc4af8d931d3e0124759847300223a8c0f980f9001e1dd20dac47303e605d427d81b5001e257a0e5c1cb0092062475941b582ea06d20e5c0491d6600447518e9f03e605cc1e2810d1d6e168c0de873d021343c452d40498c1e033c75d8e9f00223a8c081817304fe3adc24182bb1d4a07cc03080670e62364c024810905423a9c1a78d9f04aa4274755830b225d042630780cf1d763a7c0088ea3020605cc040801f089244f408440499b261cc430780cf1d763a7c0088ea302e609fc75b848303e63abc02484ff003a01446868ead11fa0f4c753840d0542))) (q (ReplayFast.packedGroup 6 0x3abc03584871086038c184806c80930014757848700d6003473d80071d4e1cc403e806d15163aa405b85d520163ab401f80630f3e2d0c84e8071009213b2031c0051d5e121c05b85d508320f440318eb11d7601ac03e806d15163aa431780511aea35cc218844b0f3a02f475b81f70b6a3a8a05ec5b119e902e60f98ea2816f018c7588ebb000a3abc243806b00fa01b45458ea90c5e001c753823b00a20bb40118d4d0e921d448a78be50b760af432c837d0cde12ec22584330a8e06ac05c407d800e3a9c176873100c63ac4046800d1cf601440028eaf090e193a036c0991d55018e0028eaf0802175400380051d5e018c75580511d4e0bb439882c509ea0a0c74f4063800a3abc243806b001a39ec0038ea715163aa420085d508ae353475690d7007e1bdc41f4005800a014606580108093055c74f4005800a3acc0068e7b0e62001c75382ed0e2a177c2ee80cf1d7500460038ea7001a03d2002c403000e3a9c176800d1cf61cc459f816908e63aec0088ea901260c0c0718e9f0092200c02f86d1225e401c5e686f7213a001403b815b04f500460088e9f0093008c6ba8d7303f208040f98ea11d6e3a8c36a81db002715340e04011800e3a9c11d808b08e6003473d82ed0e62017c368912f179a1bdc84e807704f6056c74f400780220ba41838ebb00923acc0098eaf00a217540034051801a39ec398801105d20c1c75d82ff1d520c1475580491d66004c757807d1d4a09cc0368ead007e003405b8e7a802701247598011060a3aac17f8ea9060e3aec17480e10e62003473d8051200a17cc7568401007e3ac4031801280a300441838ebb00923acc33b83051d560bfc75482e90e62003473d8eb90d0e286c03e828b1d4a100402840b7a2b61bfc1df8108800f003473d8273000d021608d8eb680fb022c02f803d05a208e403986f70dfe35f487882b91b2e011c18983950c961b42024c01105fe3aa41838ebb0e62003473d80491d7219d403e8ea50bf6011c31787611d622d0c22b88451d5901f600883071d76012475c8675060a3aac17f8ea900a2003473d873108ae3ab442286ff21e215ea028c23d001a39ec00882ff1d520c1c75d82e901c2036403480231d6218bc03e88451d5a017401a83d91d5e176450c828b18f1012600882ff1d52022c1828eab060e3aec174800d1cf6012475785f308023ac423e862f00a20a7c6da83491d3e07fc82e40519d521cc475283bf03450126028804908ae3ac2024c011060a3aac17f8ea9060e3aec398862f00920a7c1df907e8093004417f8ea9060e3aec3178051009203840068e7b00da03ac752406d847a01745aa8db480a300441838ebb060a3aac17f8ea905d21cc40068e7b1d5a00fc03180511d6202dc37b807280c71cc40068e7b053e01cc75286ff077e0b4484f40518092004417f8ea900a236d48ba8ea480a3003473d8ead007e00441838ebb09020bfc754808b060a3aac174806d1d461cc40068e7b200e417c0fd90011d6d012600883071d76120417f8731001a39ec2ea828b00923ac422b8ead007e0f4c42d40499d763aa43178a18802301a40088eb3221e3ac402880491d5d01460088eb300d2121c289404980223acc03480491d6e1224289404988f202340088eb300d21cc40068e7b00923ae40678ebb05e2417c89590070baa00f45a48ea480930f5c398800d1cf6210c071848b1d76176433a914714ea43c42be914309e6186c3808e72802301a40068e7b00223ae442180e30092057c757863d1d7605ac24b849105363adc758834920be3a7c27f82490f2a000c8a1870122b501260068e7b1d7219f424d87310046012475785ff0926123475d86871d6e3ac450d828720be04a2024c5d508de003473d867d0e6218f475d849709223adc7588e650f32449c8a190f10f4e1c048ab871100ee1674751816704660ef486a831d1d5200ae167845c8023003473d80111d5e00ac2ea85ef1d7609cc17880078cee0124398800d1cf6456c01b8007007a1bbc7528799047a43c413782cf062d012633b8473001a39ec39886f70e02431c2c4842680570044757800d1cf62d24752803d22b61bfc8788d3d00560a540b58ba0805700447578b491d4a003473d803d22b61bfc8788d3d1d761cc417c866f008e00ac754404785d61d6a015c069001a39ec5f38a8e8023003473d85f302363adc23a80111d76091c178829b0692417c2008eb1011a417474f40118be61254008401388fa0f543d0912c802301ac071802d0831003e83e8294801b00ac00680630baa011c75780131d76012475c884300ce11cc33e80bd060e038c248817d1d621e9c1eb9118801b3a7c0428ea700923ae40818eb3008e3abc23980e500c6175403280111d46019c01181f3001a455c3d387a3224e101c0d7800f07ae3ab43688eb100a20fcc4ed400d80c6004c75d80851d4e17dc0818eb301ca035c2ea80471d5e00340248eb900223a8c6ba8d730b3a168c75b80c505d60bbc7548eab20ce42041a9841f0b3103160f9847300ca031486386d1001e101a062c67d23e502160238eaf02063acc23980e500c617540088ea305da0312031c0471d5e012475c80111d46018c75385dd010a03940818eb305da11cc062ccdb209502160318085017b3a9c02380131d76210c03380bd01c6122c0b48eb2817b012475c80471d5e) (q (ReplayFast.packedGroup 6 0x18446434001802a0d240088ea71d3e003473d80071d4605c400080cd000a039408382eb00063aa475782b5017e175475888350e3d00560088ea71d3e003473d80071d4605c4000800501ca008c17582ef1d523aac1228077002a1bdc3ac8ea0802b0e2457284592116158c051401185da0002003c00105d63aa41788ebb05da3a9c06680c91d3e003473d80031d5e001c37b916f09ea456427f8eb505323ada003c005001a39ec74f80e502dd000e00082ef1d560bac75482f11d760bb475380cd01923a7c00280e501ae03440068e7b004635d46b985ff08860d4c1aa8f6102ee13d44b6916f0ded000674f800501ca003473d80010196000c0238a9c800700040068005020e001c7588ea300223abc74f8e7b00563a9c00186f721d6435c162840109ea17548a986f4800f3a7c006847d08f6001a001cea300563a9c74f800d1cf605c400281070002004475780e500e200540018ead2016361c2ea84f51f36410437a402b9d3e003473d8171006e00040088eaf000a039406a802b1d4a08f45e9893b1d723aec0c1803a80573a7c0068e7b02e200dc00280e501aa429c37b86ff1afa43c40158ea9193a00f4755402b8dfe43c401b800100223abc00280e5056a110c2f98ebb1d7219d40158316808f011c6e5403780020d2401b8ea7009211d475b849b00223abc0658e9f000a03940068e7b020e356441e85071569012674f8005001a080a01bc34900223abc0658e9f000a03940068e7b006e3a940238eb3153a3a8c0b890a700c623140b086f7151243c4875816309ea113c75c8049121a3aea024c005008e2a7475186750e1e3804755404780223abc0068e7b08ea11dc75b8ebb0bfe046a01bc0111d5e00140068e7b006e0a340238ea3153a11d40424047801a39ec037816080770014072847709e62a746054037800a03540088eaf047a003473d82950bfe3aec23b85cd153a2ad40cc88a880233a7c002800d08e6120423f8eb3153a001e75d803b1d6d000674f800d1cf605dc74f8037017200dc03986ff21e21bdc8638e9f04023adc0fc8ea10002001c7538005153a01241a9835500a23abc0088ea5008e3aa412280c0808f001407280470cde19dc4108eba8023001454e8e9f01aa034c068800d1cf6008c6ba8d73047a004475681af07a6400c2ea84051d6a0a5427a827305323aea028c005153a3a7c1008eb703f23a840068e7b1aea35cc08d821f0e4d01260028a9d006e01cc37f857d21e21bdc6be8e9f03f23a8400080071d4e039406a800d1cf6008c0248ea9007a3a9484c8665053e175475c867d0c32190418b404995ca08741d9403d84721d4a01bc001000e3a9c0248e9f000a03940068e7b00be43a401b8003007e00f45388ead1d4a0d240284049804635d46b9808b011a02247548eb11d420e24845854f0da9001e74f80071d4a08dc02486f721ae0d3c13d4049800e3a940068e7b007a01b2003c00d1cf63a7c0bb800501ca001c1de811100e5001e0008e9f000a03540068e7b000e01240fc81f31d423a8c54e80730dee1c0486b858900fa3abc59f8ebb0ee20d241db84ed074d01f60028e9f03e63a8c54e82011d6e07e4750800101ae034c068800d1cf6008c6ba8d73043e01f475683a90cfa19dc0ac844680fb01741ec8035046a40e413e850f0baa1e32039c00501ca003403b8e7a80930014072800d1cf6017c87340079d3e0014072800d1cf6022c04480c31d523a846b1883c80030014072800d1cf6017c74f8eab03fe0004897909d0da21bdc0038ea706a205e2003c0071d3e3aac0ff800d1cf6017c00280e500021b4437b80151d5a012401b803d1d4a014611e800501aa034c068800d1cf6008c14d85d5006a276c1ec8eb103523aba024ce9f1d5607fc0068e7b00be00140728001223500560068e7b007e0122000ceab1d3e0014069800d1cf6008c045808d0002002c7548eb1002a3a9411f90131d5a012437b90eb02ee206a024c00501ca003473d805100e22a742e740159d56003473d8e9f02ee003473d800b1d3e07fc00280e5069a018a003ce9f1d5607fc00280e501a6003473d80230692001c7538049011602340058ea91d62091400a8ead20263a940398a9d1d4605c403140738046022c7548245011a3ac400280d320263a940448ea1001600041a48e9f03fe039406b800d1cf6126c0838063156a01cc37b90eb174a13d43da8eaf0e063adc2d7825280e7003473d806d800a0394039406382ba20ec853401580920224750800b06923a7c0ff8005001a39ec0118063153a3a8c0b883c302ba364439181c901060052031c3491d3e003473d806321d605dc0ae4063801a39ec37b805080933a7c0ff800d1cf60d2482e4011847a2a1a003c27706ad00160028eaf0022001c2499144800f001475780071d4e004474f81ff1d5601ac5458ea900921bdc86b87d28093018c0248eb3000a3abc0068e7b00a210b2031c00d1cf6001c75380491d660014757806b00c63aac5458ea900da17546a690d70dee014475680111d3e07e41008ea11d6e0244286850701c603cc06e406d80c63aac00880491d660014757800d1cf63a7c1008eb720120472031c0990021014601f915a809301440028eaf00d6001c75382ed001a39ec398805f090e012442180e306063aa40458063225e1ecc5a185d5108a0462031c049000a) (ReplayFast.packedGroup 6 0x10204fc19316a9010614e808d072642b416780cd01920c4402582ef00820a74027808101aa0fec033808d01a208f41aa83a30bd21b142ea810301ca0c4402591391eae3b2479d835321ba066c1a883e707a20f747a880f302ea027c7a2404182ce064c7968ec91dfa01040e883c50f810e4e14e90f885d70bac1788fa4846b08d408784eb07261c747d88ee722d603b211acf6d1ed208d4767424d840213fc2eb824c888707cc0ff8f768113022440f43e7812a1ab41f38350888310cc21a81b51f72115477944359f62115477344339f0a115476e44319f7211347e7442f81220f64060442d80c202240fc830e885725bc1db4427878a41aa204cfc308123eca210c6c70a2e341435186ab0809107e33b8fbe883b3f7c1cf440787a60f02202c7b71d3102ee70280bb036a39ba1f9c6311a5d08d627d823487830194240912887631b14192835a842b07246b240f79e8e3d347938f3501ee0f040fa8395076208521f7c095076605c21f0cdcf05c50f6636686ad07af136426b803487ab27a4529836b14010efe027827087670f9c5fb43a9a15a0b8a079c84d01e63b0c22a8f4e82eb1c1c38591270b12101c2508f490b4a3c9a0aec1f302ea05721c9c39302b90e9e290852b14710e8e362823d0c0609c42e48170874311cc23b84711f790e6e1e18f3709f63ea21cac4770cee129a1c9c4fb0c390a0e14188f306e62b9a141c37105050e261b98b2e870b098c1a343838a422b6211ac23510ba03b21bfd02f15650df60498dba86f70f241e782230ec90dbe595857f162d0d8e7358d1a86bf15d42b98c5c86ab020406a829286a3019c02690d8800300041698f0c867b017c44d812711a10c3e23b830e866719d47ea4321864a41b435684e30f7501a602e823d04e201a40499067064a41b454381350f7505ee27a833518d6149c481417982f605e203ac7c3007e01d218fc33518b50c7634f86a90c090c6e26480230a6a082409783d907490c4608087bc861b37244d0410d8aea0432185cb5710310c0e44f89171316048458942ff834e13143bd8c1e821b069c08642fb84ba099401a42f981b20eda073c0e716e50bd626489a682470bd44ae812302422c4217ac915113a049c46942f39c2e2bf2174c639160d0b7e5118639144d0b766e882d18c66320a164cc0716090b0e47f863312010af64ff8371139d0aee55c89df0db50ae668f8d230db6349a15bc4af0d1109ee31c863104f506360c6888885372e2c3198b94853330943198c2e852f0a5c49a8633127d0a5e31c863112650a566e782de850f241c31c890a840f2d345b841a9835230844c88207125d0a0e1ba88d084ff30946eb8b2e84e709cc4768ae284fb2ff457a837118e909ee6118e2715f109ce613893706de2cc212dc69f0d2e1a94355873284971aa434f86a50d56092c6e790b10c0909567e68fd11dde3a6c22886ec84a71a943f5413f96f6344a097c12f027e00d20b7c6bb02dd093623f853c836b03dc0da424982ea44da123c0f72269091621d911284771ad42f1423988ee1b8211bced10fb908d623987c280e71b0c039423385ba093210fc04f229108362b5854a838f432c0e342098a6a434a101c6c31ba502fe0f080be834b13248664027820a009c42181a483f700b456e41d7864e075a0efc6cd083d076e35986c082d305a429141d3865e39da0e5c3d907c60e7a0decc5318c615e462f41bb81fa21820dcc1f302e608520dbc14b029e016c4c640138226077c00941ab8d3a36920d4c1a9041208344b941a9913223c20d1c5790e8906364ef8ab88317069c5af416b8d0605ac34441898a7223d20c2c4970cd1060e2dc900d07490606307868882fb251c50289d482f705ec69f86511a8905ee324864d1a7505e66a18d4b0c8e35220b8d021027a41b20b7c5c70ca217820b5c48b07920f3c082876482d305a4294852f188905a647c852111f505962b583a482c30c7c19e400f86b60d74182800e82bf0a940acc3050535055e3198aaa82530eac196894e824b0c84348411d97f21f6208dd06d0fb204f405a411987de3132083c3cf020d044626186b716b9041e184811903d6125c3b883b7065a06ec2cd86c71bd60c2408c81eb076e06ec84086cf0222125c2cd81ef036e024474687d111061ac435786d320b6041a08cc5630ad24202088c309092e1ebc54580910f9207ac40685632101043683981098ff61de416b841d070501ae0358cd481eb3a5c2288e9481e7213479f40eb87ca0c4206ec01d005e0532069c14302621642067c0d10461032e08b8e0c818b088c83c40c385120ebc1ab40c18226070205fc0fd017b014c05940b98d860a341ae86ab0d4a1a5c354851708262e1c03c8071054902de1cc8b9c81472dec693409998062dac1b18afc803700bc00d826e811b013c84b408b84ca0b9a042c3f71add020e82987d880fb0c9409e834480ef14dc036828d051e1f6403b84d30826145a03bc07100dd01ce2e484130c0501c602c804f033901be01a812d16a901b61928d9480c700c400f814a80bf017c091812512b5017e4c38121161d014604a9122809315cc677404799ee334c688403da092166201dc69d0d560d6a01bc4930b3100ae0c58c2a804714d44a9401584d205241a2401182263a12006c6a90d360d62003c18102f606340c2400581ee1f5a001cac715a2))))) (q (q (q (ReplayFast.packedGroup 6 0x8f414e913901020d5404680d507f6001436280d100ce0efc19283b102e242541f24005809e0a74040810301ae259c002400b86220f3a002c23d009e0a741aa808101aa0fec36285d5011a059c08180e501ae0344188804b2272019c1d185e9008203b4034851d08420014032804508e6002c03080891e4a3afc33b8087048e0bf43d18f432146166c799835307b102260d7809f224e3af43d385a507290186764809f1e89002e2398349036a13ec126840b224e1e9c00584a1072a10ca005c51d0b3a002c76d809f15d1011636285d502ce0d2407280451e523df476b8f951bfa13ec1e98087090209341e08b3d1f26110c7b290dd02c61542022c0d10a3a108436285d502ce0d2407280d700c20114005901102c6022427d82490e4a450c204848119a2291a044c5d51eae3b147a08087080e07d40f88f37058e3c8a022c51d0b7e011427b8c5480c30d242ce85a1001601167aa8fd71dd613ec2408087148d002e28e8044800b019c027823d053a44e41aa808101a201a428e80d507f602341d1842100961b142f480ed0206035c18880051f0e002c2ce85a11f8201162c9898d0581002e14e804f0102040c0028fc306223e1c72c806701aa0fec04680d1047a0d541d180691e8e44e428e84210bd2059c1a480e501ae002c241847d1f823eec0ba8fa90b360f0c2a981c3021e3daa005c067009e0a7404080d507f60234068823d06aa0e8c0348103000a3d1c1888f8703e6012c771808700c201042f486c502ce0d240729139148e1b4453880890e6a042c7b582111a523c5c0e4839b06a610ba002c04f053a020411e835500d2012c02083490206039418880051d823b54773806103e6169484283950f4e1e8c88486d100160572002c067009e0a7404080d507f60234068823d06aa0e8c02586c50bd203b40208103000a3cf422a8f4d008a021c33b830f0d0a21d2022c00500d21474027829d047a0d54046808101aa0fec362806701a20e8c2f481670206035c188913908423c9c2d281f701ee3d2c1a983d90b35001604380690a3a013c14e804b047a0d54046808101aa0fec362806701a20e8c2f480ed00820394188913900c200147c68f7b08ee19dc22a80450946476421687a503fe3d8c8b58f75013a0d4c0e4842f03350016030808700d21474027829d009608f41aa808d010203541fd86c500ce03441d185e901da01040b3834902060394188913903e6169406380cd08823ec405d8f19008a04541e284271a52043c39b87351eda45ac3688005013a0e8410a8fc8819b0a74027808101ca010403485a503e6018404384770da21cd41e28d2880d3010414e804f0102023408180e50622012c034806101d206e40e881931dca3e247e3808703e60f1420f8477019a26e20e8c04f053a08f45aa8354818f07cc043810b018e29c423b8434837303a4034829d009e0204046823d06aa0d24081831100963b8c7df8f8703263c5c066885081d30a74027808101aa0fec033808d01a208f41aa83a32272012c18880e502060d2436285e9008203b403480e916aa01840b381931cd23f547c88ee906a2045424083c503e6021c3688089148e1cd47b784ff041e3f440e48d65104e0faa076d139047a02d413883a9064103a6020804f053a020406a83fb011a08f41aa85d501ca0c4402580ed01d206bc3cc912721e21e9c5aa81931de63b641e286770472190c18c40e988e603a2076c23d053a013c1aa808d0622020407280d507f61754020806908e6019c06883a30bd21b140b3834901ae44e4043809f0372064c0768df71e0e042c53881ff04023dcc7c0835321ba140c1ec84a881db11cc03081f3148e1b4453884f509fe1cd408580ed1e2506e6239806102ce0d2403384211efe07cc52386d109fe1cd47da80ed8b3216741e281b881d301a4020829d009e020406a83fb00ce0234068823d06aa0e8c2f486c502ce0d240728311227209c45aa832520e2064c2178f7f1ece07cc044409f835e1e4c8b580b5059e03b2034c067009e0a7404080d507f60234068823d06aa0e8c0208069013e019414e804f010203541fd85e9047a0d54362810301ca0344188808d009644e46e68ec71eb63d4c7958087090219dc0cd8351078a03a41a9817507be119c07983cf17e903a61d88f3904d607d416789b880d301a4066c2cf043d01a6020829d009e020408180e5062202340258f491e9a3c9c7608f47032619dc77c80e9078a43d43844041853a013c046823d06aa0d24188804b0082087c167806903a20bc47738fc71f1a21440c98f1880d3010414e804f010203541fd8067011a034411e8355043e040c02582ef047a44e417582cf215a033406483a30bd21b142ea8167069209c4034832520e20f64356837905e208d47e142ef808207461788f4c82eb08f4027829d06aa020406a83fb0d8a0c44046913906a60f9c0cd41638a3a034419683d90d5a10147ef82c1095216fa020c21f00ce013c14e808101aa0fec04680d1047a0d541d185d506220e4c856804105e20bbc0b18175013e3e620bac29d00960234188804f0102040c11e835506920b3c0ba80d507f617a436280d12272019c5aa8193022a3ebc1e2835307ce2a1c1f0846708620eac5fa41759faa3e54776819310a23c720b1c0cd0192059c1a484fb02c61c948a1840d07a205c4138404185e2) (q (ReplayFast.packedGroup 6 0x125433080e300f6201203ec28d0d8a1164421860f0d620c9403e844d06b1083e135820e88bb03741fd445b826a00d222cc33106b90e261c4893488af37bc597445586ea2802228c325088d113e48e837316310cb619684478d8a3fa2107c20f088d11361ee8b9919be0f9472a44478086000c14686c50c1e2014223893506e641d459744478086000c14686c51086183c03c83d1088e1aa41ae44478086000c14686c50c1e181466f8e5508223a3480d44438af21b7a03ec26700f91106192906d05de3292219c9fd06d62782069c965064e329412f826718961ac436780cb08660f4c0698135025a08e2219c0cb1cc5069e0d38abe873f134c1e9439d92de0e7c161c229079d08e61938ca504ce1be44b281130299087e17581ca842b15042828e24834f08040d38b6906ce2bec6258a1a834f18e40d341f183e22d920d3cb6304020d9c57a8a15064e3b8455f4109873a1afc2ba81a70211080609281c385a231d2092c20103860a74421821506ce08e410f8aff15b62bd45798957073a04345788bf11b8218fc575816b0ac2183c092421f847208541b386b9053a070c10084410886087c1618433224a0f241dd8301221a19045504433888e0e742198a13021a284431f8c99141510ce1e483bb06120c0488686830c1e2e0c3f28fe30c8210cc55286bf1545111e50f83c907760c048868acc85871ae44bf82c3131e252c1ce83c9079e081436f83bb12f20c04223421f977a27c410f8bb707920f3c1c882050dbe0eec2ba8301176a111e886843288870a7450a83c907760c0488680ba84730a7410a836d08860d9c1b6823913ba232211cc3c90472277421342398d620eec1808801221a3fb411c444393ba23fa220c089080b0f241e7909b04590a7614e840506d60922202c405053910d6366855d0fe110ce3208239193229a20c1c4c90aca060a218c53305e9060e29981828587392c4bb41c383863bfc10a836d058508565b3863316c5070e14e81c3013208541b589fd124a2a6a10ac1c3013227844928214885f06f42ba857f18a9068635187f081eb40dc173405b80b602bc07a4125873a1acc5c187f70fce15c43bc87b90342108c26081250b8a0d9c57c442d87f20faa0f8c36715ed030606086f8813b18cc0f8408982820274044442793c20db4454442189920f4a206cc75186231920dbd0c3036d070e0e18e41180508c6042803482ef03541184099881a026207ac56d12e210a42678e1081e703cc0bb80f51a1e113422a8e7e80b715b44b88429082e133c266908b00b5107e74e81771eb1101e20388fe883b15cc25f405b80b60ff2206cad316960d9c56f440ba2160aba1a2c0dd068910263098a1681830704060801b12d5101e1b98af4880b18cc5b3415d82ba10721bec15d06f90fee0ae842087e3057421743d982ba0f621ebc15d07ad0fbe0ae840487cf05741f7437b82ba0dea044c15d01110c6e0ae831a85f7057417d412f82ba04ba1f0c15d21ed05c60ae817082d705740b5407782ba01da037c15d00dd01460ae80508197057406543dd82ba16421e9c15d0d1d034e0ae80d28173057405c43d182ba40c21e2c15d140d0f0e0ae910e8783057454343bf82ba1d921d8c15d1e350eb60ae8b868753057462143a382ba24c21d0c15d0a210e7e0ae8e6087370574810439582ba39d210bc15d042d0e4e0ae882882670574099438d82ba276a1bcc15d07590dbe0ae8b7486ab0574627435182ba0e32190c15d12210c7e0ae8c04863305747f041fb82ba07ea188c15d15150c3e0ae886485fb057444142f382ba1eba177c15d0e25038e0ae80e2806b057401a42eb82ba3f7a163c63f11ed0a767098c7484d718cc31c8c80849318cc600424783e2300211cc641153d080610782010c66320211ac6b1064a03aa10fcbb3177508563208a7a842302ec0abc64102ad07ce0f98bfc841f18e4100cc730c6231c20ffc37115ed07de0fb8c3b0c6630f20fbc63f0c6a31c20fad045079d07ce1b88af483e30dc457c41ed825a07460ae87b082f705ec18f41cb87ea05920a1c15d028631420e1c1c312060da45b541c386d60dd446c41b994a60dcc4e940f581ea39f20dacff1079d06be2d986d483370dcc57c417587a60fc20b1c5670fe10576438863310e5043e0a389050d5610a2085c1e3079d040e113819e82031fdc32d40f7815e0b9a076c1471bb242fa02dc05b03d902764e0834710860e14195809d1fc203b44208637111503b63198641108d02761c289c10d5608345574089811227043558141068e03b404e839e81db02242b58aae813b01743f940899086270419586ab011205041a3906304d200d4106809d039615b41e48347079e088c02a809f05c5027635789c10d561a9434f86a9108605041a38385013a03b4195808904d21a0c3558035041a2e8a076d01902820d1c1c286af13821aac352869f0d52210c04e832b011209a401a820d0f7a0f240cb90f70d122e8a074c6a90d3e1a9435586091e5e3bda04ec6270c4a0f3c1e48223013a4372066c6270c11031e14f91028177394c638409f8602096a04ec65f0ec9022619489c0810f15b420b40819b9e0b82034c06905e6185c1b38b6880d32bd4033c36716c501965648d2f1c2a3512030cb1506de2c72025c101079d01160ca83ce808728744668a148083010c00b4005809e) (ReplayFast.packedGroup 6 0x419c472433d88da0e34495425b81aa096c170405f867a017c48942b585c20b9c15a903684e303841d040858d5602120f6c32703d906e60dc8a1c84971a5c125410f8ada043a04fc387013d0836266820c80ef1b0c03b406f80de09c21e8c6c707a10fc61928b088743036c1d042a998960e1413180530f8a0a661c2814918960fc214ac1471ab5094e6108c0f13ce304a092c12504a6224414d8295053218e43188e0e85373b841c28c4b04c60b846e7809f054a063c1e3429985320dac14d42958c3e1122129c12504c60b54129405380a6013414a82a484a704941548253015b098c1c280f70f8a02b417343f184c60b846e783f084a7049415482531dc10aa6154861f17450fc67708263054a06b48728b5901aa096a1d1c0bf079d0aa6092826305520c860d682e6802b1ac400a8fdc83af1a94770412588a22afc30f81250642210c1e483a30c3e0fc2092cabf0c3e0c841e7842703ae0494241c61f045a041434444278792187c213438f8b960e3a23fc96f064e259409a842088570364215447d990a18cc63b40d392de034a23dc4bd08cd11e60a08dd918fd11de1968319068d0ee620983b8810b0ca4196808506a911d67d3877f1f4507461aa81d086c32b5c1e743338cfa0cca052c361014907461cd802f03a111c677d8abe88df27b41b688b883db07b44b2444d84ce2c821c1c383196614bc4904433824e137a204d06109be335a0fdcccf03f5022e054808a85530204154438b803a097472e40e98d2e03a2060c2d5064e0302190c32106d60e2a0aac15506850ee63558516873b0d540a1834287170e2c540863315050e2e31b864117110d161dc832705aa22c41c543219536113217acca50686006e00d8ae081330ca41a240678132019c108804f0c1e06e4147d10d04c6405a0f8c28f05c1019e04c90ff0132013c0f8861300cd07de0e7806305e9049619383c9073a1024190865f0d0d026604c804f024a38640fb44218d5e108207fc0ff00a9008e29a84c90ad6072c0978022842b08541b3836d11450e9e1aa838f865a0d0a10ac8a5139104265308a4b13ee25340848a448133013c0d3838f042a10cc04c438f82ae0e3c1d3836b08990f9e35287d0871f0f9c027860f08de0e3c1e483cf08120eec0eb823888df11bc027860f07e30fc41e443e782ae0f9c4f2446f9086183c1d183c88133013c04c445b835a0aba224c6b104c6312c886824b194910ce02781a7024a08546258432884f0eec204c0d5051623721f8c92307750e9e02783a687cf013c1b383a7950218dc5c443a3a0320de432f8682872f40641bc438f809e109a1bfc07b055d0d8e08a814c86b7135417b407d874e01f20ccc12b03310bf631a8af885ef1b1c769428f80aa0b8a12ac6830d120f841e4420f8af22ae20ffc4b30956038a0efc1ff17fd02ee3678162809f013c10781df17fa0dc457a88910175013e309804f041e2ffc0ef837115ee0c9477086411551007e019801f04dd08d659b8373127908ce0308f1e841f083c10ac8430c1e05aa0fdc36319e5077e02781b9881228520c0ce8118cd013e107804f0302210c307868307460f3a0c0c181041d018648c837300c105c60dc88b480fb28ac2928a2c80e7007c0fd404f85fa0c9402789c10429013e03e8073041e116c32f8599009e01cc03e844905fa0c9422d86b1041e1984362865f046a08540ef82f70bee0a3c83889fd108608cc0b88a1f09ae27c4509894b14220e5c0864233851e41c40b3804f08921b1429d835b064a1ac4421896505aa05c41f380e3027a0fc400280b509ae0e3c167837f04660954082819e83bf210c3078cdf0b96077a22dc04f00e601f422482fd08b60852224c6cd0b2a112222dc3250d621b14307845b051e11bc2e483e50c0511be421817088b70c9435886c51086183c303860507ca172c0b844498a760d6c366837f1ce10cb60a4845a83bf17240b8407d841e210c307832d00fa197c33080e280fb083c03986c50c1e01f414881de874b15ac2248429074a0fd409744498ad61334175812f07ee105a1bfc42f143d0d6e50785211419077e421860f065a1a0425680e280fb181c30285c908921a02039c07d05fa01cc10a82090bfe01b203ec07d06b60bf4358832500e6365484085f703bd0856027821486b7013c42182fd00e601b414785ff12c6134c1bf40738c1e01cc17e804f10860d6c147837f82e2085610a89fc86b701b417ec04f139908561ba88a880fb01f41bf820e80fb083c307807d042a16b4340421588e20c94358860f00fa14dc36282fd05220d6c23791a304290bf630782fc88e301f429b804f13b111be35385f90a350bf6362831d06b901f6107860f00fa0bf4148846e85eb069417a446f863a3652230d0c908510dfe330865f1086183c071832d896a1a2217ec8430c1e0bf4340407d8c1e210c1bf868121c20a4425a80e2809f083c307828d00fa013c19682a704d62012196c20f00fa013c6cc828d00d90bd61fe82f4809f0a343078d9506ae013c724831d0cc20eda03ec20f00fa183c8578805009e09ae3a583ce809f183c40290af009e0a34362884308b209ac03d83dd075e409c071407d851a1b14307807d065a366203ec46100fa2be43198af488c30dc41248bfc889b2a5c611432d864a0cb41ac8c8b11b909ae14686c51086183c1ac9117063a))) (q (ReplayFast.packedGroup 6 0x7c42db846480a709a4130800b00a6063c0af8093011e0bac0b283a28127022414c8627008606c40af833f026a09a413086b101e20b8c049832d071e0bac1d683eb0bea09640ad8335009211ba0c7c00b0112150a029c00b0112014a0afcdd9079903c62b5846a81331884157405389120f3a00dc1a71205002e00d835f00a6006c04c87d9001603c415781118c3e057a078c01b05aa014c00d80f102d2044404c82cb079e1f641a3878905b227144d5836d114105ce8c481028223006c079c2e10792027c652401b80a609ac079801b0d12002a079c3cf00a603c40b482b30d62042200dc0f100a6002c08881690566183c1e786b10212006c30f826700160f24029823902d20acc34287f1061203cc83683ba81e719141c8814d0f1200c41ff8bd11b121bec2488c1d0dba240c0798c4080371ac40058053079e03c4088816905660f2408486850612006c836811592ca0eea088c0f1079e014c00586b104c609a40b4862505661fc408886850bd6179408a836302ab259410041118b6a041482486fb097104262da874681e3014c2a0407f858e23fa029c00b00a601fc5bc83cf079241b44b2884301e238e434340f187c21a0a03fc05301e20f3c1578223194a0ca4084813d0fb20b54421839b0d3e1a9435586b1066e01fc0dc80e908220f245e583bf063903c6084833f01e23b841084109832e089c6f040f18792002c02983cf0322089c02c811f02ce0cdc038905705820ef405a84c500ce29345198a3f110a299a038c84904a9014e02980f116f9014e00580530c3e01c43ec80eb994a0ca40af407180a6098c10840538c1e014c6528347023e04f44ee83cf07920b0429d8223013e0b8405882d9138a26dc08889b480a7277429d819d00b2002c4ee853b05820acc35883c9079e088c0298109067e04b402c83cf04460f244ee86b11092098403282ef0c4a038432f8a5d0b9203ac34280710c19014e11e9099060a371c1d582cd0bde014c1374109943218dc4d84103821227aa073c0e7069e0d2c79c40e793e63e7a038c69b0d3a07fc3ce842c80cb212418883bf00a70b8c0f884630d09002e029807100162ab4073854100ca05cc253400b80e22df402980710206002c13181551d11002e005835e820701c407382a316f9039e038835f001601c6073847100e1039e029818f1b8901c60298071155a039c3138065083e22da038c0e700a60cdc03887d9068e0b54081862700ca01fc260407181ce014c032862700e2067a149c9330c7e242212cc8b701e62892126c9a3198e2fb417f8d0a83f306c40b140e781ce14ec31380670535039e0298dc4819342641e440538d62014c03380c90a8205a407381f902e632941a386a50d3e1aa4026836282e70ef419b80050546097c131874b1f2e3d6411c82cb02e613120fcc0c9011a039e02981a70192039c02981690a82019c0fc866309423f6a0fcc5d502d21504033841f1eb20acc358834920da0c941f8842f022a045c3938da31f8a0e4412687f708f9049606a822c8193014c064812516fa05560b38067077a0cdc00289dd058214ec7d1800b04c605541e38fad208a0d2c4b28d7b08e905567d19057052611d2092c0c916fa0324078c2a30015032606480e7055e0cdc029806701921f6416a834701ce12f403fc3bd044e06443fa82c11ee23d6474e8f9d03f2096403f8fa720ce3e8a073c18f00a503260b3805300ce0ef419b818f0552088c11382c10a7601c4092826704be098c05880e70dfa155c1bb83491eb20d3c1a68fa302b23eb2038c2270a760b0474e8167077a0cdc06480711eb202d46c684c2819303c41138167077a0cdc1678261019205547d182ed06261d84371837705270d3c7ac4155a132419c1c3829302aa03841838b8d1be601244fc40c981e20ef419b834906ee1b8c2ad8f590ec2231406483128553067c029853b00ce063c14dc1b10969063e31081250c4d014e029829b068e063c3e2854102d20134251841f00860aa4567418f85360d1c5bc818e898b3d64261cfa3069e11d20c7c29b00a60abc0c744bd833e277429d429b831e098c56740e79d3a039c778418f8c66294a029c18f0c4e014c567418f8c4e12f41a382d513ba0b0429d83cf031e0a946e7829b1cb61e2416c44c18a76067a25ec62704c62afa217c3251c150d7e0fa834681d717c41f2903b01d504563588114837b10bc0de835f18d912d60b18ba2896318fc49a44938c62124a250cbe9094112a615681590791129e1a3804d0f89057e0af83c8894b071c1e4415b9176298c51f89ef14ce056c3248f5c86671d048728149068d021627383f5010902368bd808d068d01261998fdb0cee3f4a023c049008d0e3e35485c9071d045683683f10d8a0452251c633126d128663d8c88808f3374692857f008d01266698049008d127607083ba892718cc528448f8bf20d72246c2990c4d12268248df280a70e14625826300a61f12243cd9b190912166fc8c4c88db2f042b98bc4810f04ec0434451895e2b0471f43ad950a0f741d644498f1202c425885c0884f18fc56a43a18c7230ba12dc52b0b550556409815483af14d426481648313075c0c441ef95de148457641898d620e1462582631dc23fb409e80a985ce096c0594087843615a40f780a913f6062429c8b8f010d02160428342871b151428b4387a132) (q (ReplayFast.packedGroup 6 0x4e400f82630095007e09c80110016210c1e483cf00de25941a186ab0d3e1aa41958329104602d424e80c9003e1064114849d077e437a05ac00b0632104c0af406f8022210c09c804b00b20f3c005825f0196057c361806e8113210c652869f0d560d1c1e780eb00df0594411401180de0044366800b011202d40478849079e0f2403590cb01fa0ebc31280e901c61054417408f8d4a023c1a140898022010c03780110d4a0d0c448808e80df004435283430d9a1a64351800b00de02241e790251ebd02d63528343194a098c047d1930949010e313804280df00443678404805f00b41ff802e802302d400580110fb241b4041808f11220984066884900d61fac0378624819b00443ec808f04c202d4448800b0d8e0c94041906d0d6206e43dd802f0196003c037c3250d622c94363806f0342056a047c00b00220c94041906d0fb202d43588abf079e0f243f58c99204a0e441d583af034e042a017c08f012a034406d847a80230334421816b00221894017815480bb39140b9402f819a00440758263005e100405a83c9079e210c02e878908ce12cc25583790401004600580b5019a3264421802f0826034c008834712ca0d0c1aa8269020505ce6a4818f172d004600580b5019a0f3c0dc902502e60cfc02c8c990022034c35880e9205e021413082410205063e6ef824c82e70f3c64c8ca501d24072081c1030c6e05ca066c18f019a012a0c7c84302aa002c017804b02cb1ac40b28059067e097c04285e70bf20ab20b2c62b055d04e616a8200805f06e405a800b005e32641e7813901d342048008684805f00bc06ec493149d00be421802f019b03340b28ca4819b0ca40af402f801606e405a80cd1932034c0748343194a016406481e9005e0374078865f06f503a600586c30d561aa41e7818f02720d1c06490810c19034e1e480d30c3e0ab418283ba819b002c36181b9038e06f4074834300b207a4121823d019903a607481c7801606e406981c704be099c0f483430d5209546d5828b03cd095600580d30d86031c71c83c883d31b0c358833f01960f4c096838c838f002c06986c3068e3294355818f054a0f1c14583ba837b03a465241b9986a02d20d3c87710ae2054437886d021a21e20d0c3250d62123c1b140b5816a2e8a0c7d0250a2d059612f815f8c4212a2074c62701d1056e358854508b904e609c8d53068504e6812851881e31b0c1ee860c816b002c35883cf079202d411180f10fb241b4041832500da0ebc0c8810b109209b414f8c1481e302d407883cf079212743a1810f9c3a0eea078c3cf04460f24005896f072e259409e819101e2043c20a8495081e1a1c0e88624821f43b428c40f18f3a2fec28c40b5821e151407880b520d9043e1e7822d01a2049400586b101e21f648368083064a042e363835d047a0fec0658bd307ca1c9c3ef40f187920f3c09283bb079e41243a180ed01df312c55740ed85aa259402c800b0d621a2434286250bca1b0c23f83628087010c0d840b1852a14b415940859bce0e7c01a407188a63c44787405d8fe2117c34480ef0d09012e0d38a1c80170174025800b068e0f3c10c874a80bb07d40254053990e310424f8c6a8097014c005805d0096002c2a0854300e23b440424071828e15b411081e90d6241dc84687d08097014c00580b100e2051c087804b085101c6005805d00e102c6029800b0ada15bc1fc40538162014c005805d001615040a381a1217d01c60b480708163014c005805d01da453465a807185661fc202ec2190272065a029c05320da0552029c10b0015012e35184cd00ba1fac1fe400b80160224029804b066501ae03883ce80a7002c035856500a603046524093887a038a029c06b0016024c1e4826700a60b0c058815e8127014c078800b00d60594049805d0aca10fc3f9844902b505960358053001615946ff91930792057e0e3907a82b72fc422840c18d4a1fc2035c06b194a1a9400587eb00a62aba05ac6b10ffd01ae005806b01e20f3c04483c90a8605ec15987eb20921d0c2418d890d0901ae00580890a8605ec15987eb00a610fc0ad800b0112150c029898d02be01ac0a480b5085e0304100415b801602242a1817b05661fac029801f1b7e1894029800b0112150c4c6815f02920cfc05a842f079e0f2409280110df20eea078c053157d024e02e84e70fe5014e079800b01120a640298093079e18940384093801603c4029808905321ac431181b9012503c6029800b011203c41e7822d020a30a2078c0530016022414c8623031e06e40bd86631fb61284243406b811206e44c6817b037a16547ec40538016014c04a806b01e22fc41e783c914ba395c11483bf0d0903c63588089053212340218093836226fa035c053001609841348095074e0f6c1758089031e26340b2844520920f3a029c26904c2002c04486b100a621241e783c905d601c4035856520f62e7c11486a51c5607c41a180930fc101ae0929049045a0c3c08282e321961a1404f889280a7014c130800b0d6201ac4df83cf07921a948658343011e06ec049c3f5065901ae134800b01120a640c786270086024c83689650686092c07482e3011e01aa049c1b104c2022419f8093002a1b1400d817b083d024e27483f50a3e0cb2029c26100161ac40298565137e0f3c1e48b9f0d46432c12b8e2b134e) (ReplayFast.packedGroup 6 0x10e0168042811b0004046416d80620d6a0b5c00117f1059626681ca818f031c313415f88e636a20adc2bd1451055635e81a28293157c0db8970828f013431f86412065050e31f8b06827f18fc174413d8c7e18e465740fd879e0f2482480fd06210346483898101a23232069ca6f0c862c12067c0d3019d0136460804d0a1504e657c83711d062be202bc019042e015a098ce2d15f104962b28b5100c5045665b820f1309044e29b819c821f31b42928c5c810b021401a86ab0826146a085cb510abe040a084c599172243b2081c4c90a6a3062012c12520921d0c0124063839e1324299806305ed03ce1d58e2a81df373c715835881db2e0c5cd823481d722b4297852b116503a617381bb079d039e24584970b71038640e837103dd035e0008ce91411035631f864114f9034e31f8641136503462938d2c819f26f43218a22819b04c419286b104c2050c1e083b3109d0326000811c818337244c940bd89320b8a05dc53512a9026604c863b1925026e74e809b1de102de1b589e2816b18fc51240b18162294431d8a22816318fc16f40ad815a14c429288ae815b28e429488b28153052421040a387ae10ec4318b3b03ba2e4440b40018002224412782110016224414e40a188da2f0a04ccd170c7e3252049c149043e0cb2019c8bf0065022631c83828107170c2f0405d9c6634ba019cca10c862b12012c66d0d0900060058001053a098c01940018002009465286b107cd0096000805d064e3b84012405d80ba020c770910d04960a3a041c00b01110176041800b00020174044c29d0065017630f805c810700045d18abf04c603da00dc01b012634ca02ec263124a0ad2019cacb0105004e06a80d70cd5000602e80990176017419386cf0d6225bc00081ed00260f941f180a3013200c4625800b011200cc2b0850f0835023e03d8225033d004e04c80130ace1ff402e40138146026402e896f000207b4625800b002600ce01883270112158426b841b01421662009c05d12de1ac4000844d12ca07b401980cb00620c9c36783d30146026408f90631896002c009869b165a0fb40549179032614640448571053a0b7414e808f09c21eb41918fe30f7e0ae42d3849b08d102a60058001089a0174625896f03da02644b280330196028c0188327015202242b0841b033e39443e784688153028c02e896f000207b4005844d0132004c4b28033019600c419385090ebe0222051c09900ba25bc00081ed00620c9c005843b0111004e4b789650066032c19386cf0d62146c4cd80130da902860708344813303bc02e408f997626246088ccd031a2dda02ec08f00ba062400040938c7218fc656408f80ba0e140008263206a3b84194869f0d56002c1da844d011e02848868099053a373c04982a503263d7a04cc00b053a2d1a049c53b0582165400a8faa811f000402e82631dc21134054405d957e017400583b5000211343588aaf039a3fb425781d10d9a005c14e843710be2d1c8bc81b281070a74561405d8132099c12f800b011e00040418b4701260174050c06f048a00a41cd4099994a0ca40008347027a04b4005808f01062d1c049806f00b9024e0418caa811f002c1da8001028240d41a1825f0656020c5a3808f08ee0834655408f819e0c2a041c00b053901363208dd4803718ec31c8c9e80030804193896505aa099c0058001029a044c4cd4001840200042b287fc801f0a1c31d84b08003210c000826300360c8400780ad1745006e0008ee104c60c840078329070a002c117832d009a026400d869f07710136000838509ca03047704001811e08e4047800b045e0ed4051804d068e0d0c3528083035a14b400080a0809b002c1da829d045e020c02687c5000a14b472180e716b5020e005829d0a5a024c1da822f01063a4c0c38f7881070e6404180b681471514047c2010016023a050c29d0127231c31b8940811f0c9c4b2813517e20222007c263056a187c77d400186861a7c35589650d6205fc007800501aa390c07390a5000229e200dc5430056006a044c1c11335020e1b48c3680df09142b080a100690006000816d1d8e0b4c79840658cc60022025cb6d0845010e0498392803f10dc1f5401596f6028c09f857319e1003e3a090e5009a0d1a005c00b001e07d4836400f82aa07d4005c00f229a002c00a800f203e41c400f800f002a1ac483687e3079d00560078015044246a4848800f1dea0056005800f002a1a944e18343028e007e2a280b0802b003c00a87f1079e0f240f181e505c60c0408a4015801e0f3c10c800b0d6200541a186ab0d3e007c2a2899f1ebd007e3f58aae802b06d400740119872311a007c00f0d4a32941a186990d46002c008801504c6010c1e783c900d6432c11488230c4a17b48d380bc802b023c007c0110016007c836808313ba0f3c02586c7064a1ac40b18891002a0fc426a88230342003a00ac0150861012e00f87d900161b1c192801106ba08f483683cf13ba020c358826d051a012c1f8803109aa06bc17b404b8d6210c409a911d07be2f5200fc0110d62007c4ee83c9079e08a4025806f00ca16d4076849c80df00443588fed00de012c4ee800b087e10c417a8327040101be00886b11fda03cc557404b802227741e78229003e210c1e486b100160224131810900960de42c781830471012e08783c8803f)))) (q (q (ReplayFast.packedGroup 6 0x21c58d827702de091a043c09f053e021c0488b7e813f0b846e7809186ae027c6ca40878d8e000414f82a306ae1164654813d032d00e609880070072000409c40398ad6075c1048b5107ea0fdc2f98d950c3e147c18f402d8d661ad405d40078072001c057802d05ce2dfc12e807f9c5e034a02dcc9b1c56406a016c02d002300046cc40078072001c8a6807e800f00b401c800100fe016c00783cf01162fcc084820521ca187c00083f90a860cd402780ed0c661fbc3458007165201847da85a90021001e0a880070525016e03f802d0a8600e471783cf0792016c3f481e1219501fe016800101a900b601c807f0ade02bc048802d229a0f2c10c911105ce212429d83ab13f602ac0f5825d033200be84580a3006900b603f8039010e00b400080e10166086c4fd812b023e02ac027802f0fce1dac07b800104a20974319833d16fe2be41a8837102c20afc5d540b3810e0244057844b02ce0b3c29d82b31fea362c3768d6681230a8c07b4087810e04ec11b820d011603dc5bf825d053e04cc48f835680ff00e477f8130808f1a9434b87d0807300040598047007201fc034829706e62ce2010c28d01ea0a8c3628091193601a42ea83490d5e02fc4df83c9215200248c780df038a09e41158e2b218a03e416d90fb0e3607f401040bf8ad60a3407a80690a86147c0b2828d04ca0c7c705407f8002013c3108e2f10920f241c883af03fe1a14322834100fe053c0b485410dba0c0c6d88db31fda1b540848561046501fe3428849077a0b3c5f887eb2142432c06f8bd1010206b4179911f038a09e4010822b03fa02fa01cc0470166000401c8069001d00e601982a3053e097402380b3009e188471783cf07920e441d7803900fe0b0c16681f080ff05a4037c00120921d0c342864500fe1b741b98b0a80730f241e7803304ba00041678bf100720b0c0b940398cde0cd42a18109209201841878fa11d363bbc17680391865011e05989dd02fe06343628069051a326c22c810d008e0a341708357013e382a023c2c10002013c12e8265054632a403781970c6618e41028a5f008e12fc690410d816605fc0c686c5051a11644ee80690ad6147c64d812f06ae0e443198639061a2fac6849105021a34820c0c633030106364ee8001009e18840ed8e2f079221241c883af03fe1a143228081030e0b0436e86cb0fce0c8c3198af919da332421989a4830f250c3f54081853e02020bfc0b3006609740bbce2f079240640b9ce2b03e104e63198138805f29cc6ed4019803200ba0acc633048d051e03c831e825f1b3435784cb048a074c0978230827f000409f8371167104fe31983a0816702cc1b88248827b05dc1db4131800218cc31f8130826f000400741118c720a0a06cc3230c7203642e181110ba20cec270411186461dac3e385d31bea0ce426e869081f7332c6598cb901d315e48ca88cf0b510366673899d08663312007c00f027d035631f88e881230cbc142835c80af174c2e18639130500b62b78091005a036406d8edf00ae0ffa069ce2b0791033e2b78d7103d604ac845401380263b2a055c137015502fe1769014817718fc65340b7853a002c3198af906ce2d9a05ac8cf097d01a630f806a806700cc03480b50002288a05ac01d006601a416440a18c5a28ba034c06900660074050406980d20dc417e40b1850a3652050c0010fb20f52034c01d006618d46114033806601a204ec9ff06ea22aa034c09d003a18fc3198c0880cf25241ba889480671f6400e80330c7e02dc4ff4033803a000431f8206803b00cc03380b1003a033a033c03300ce002c0b9401d85c20b9c1e783c901fa088c00e40678066013631980b480670134027800100d2013402780b1006600040a38754809b00cc0268c1b194101360198c3b016202ec050804d17e202c401980d50792019c1c8853503f61fda05dc0330c862a9a019c0330a3a02c40338aae81431474033c2e701f60b841e7818701f900ce03380d3014200cc31f890f027a02c464b804d05ce2fc41e7806b01d2324410280bf0c3e02ec733841d191d00ce01980a197462e0c3f3877901a60134058863f155e0b841738bf1056203ec06a83c9079e4064074806b054a0e4405f838b0176187c3fb838102b238bc05040d585ce0b8405880fc81a7013400080b1161600045c187ef0c7e1a2c5818bf1160241bc4ba404d974601340698e2f02fe2aba069c04d01aa0444069836716de190c54040d5809a035428e8aaf05ce0f3c07d8187817e06720bfc2e1079240641c58e2a81ab03547179115016201340a381110c7e399c36587e70dce1de455782e105ce0f241e782b1012e0e44102838112d23a1c5df40d5809a000406a80d385ce01ac80c80d2828f183c1bf8c14822300040598af481a70e2c07d811081670004877400f86e6003a026c0d301620dcc059804c81a7000405881470166034a0a3c0b1000205fc059c2e701fa0b82058c9dd016202cc3ec8147030e034a059c2e105ce0f3c1e48229003b0eac059801d1c550626718840b0549061e1b9804c830714cc0fb417f8c8218fc53541739cda274a058c17301622774000875502fe18fc465836711b505fe1b68373084d05ce0b982e700d60f3c4ee80fb017e08a41a380b3042a00740884173819e27740b940d58c8218fc46180d482e700043aa8001028d) (q (ReplayFast.packedGroup 6 0x38da023c3910d6a13d40b3804f055a09dc1a9823b0106100c24080751ada0fbc17886a7062a258c3ae85710d26040201ac0c3018a00d421c80e2805b121401681190d963fbc02b40358d8e05b47af84d30069010e0038159002201ac0b383bd059e013c1a481db05821b2c3f387ed0fca1fbc2de8fe30d16010c31c8055054e03dc13b804701f6020c17883150ec21b8c06c837680ab18e400381590086004403580190082013c132805504320f2c05789fb0756033c09580a305f501560ed82c10d961fbc34587e51fc61f9c07d80d915f5010e00882c1009e14ec03583f91f6e18e408c4011808201ac08580430ad6147c1d2805500220abc1708195078e0eac1664055809e01ac0ed8041074a147436587e70f8e18e43f7868b0fca3f8c2b5825104ca18cc02385c30ba60fb40ae8191078e0e446758d47232a3482023cd411a3a03a4673404380d62e8a020c28504ba0a9a01cc2fb007100c65bf803105120c041ab403181ee09740458041072a07fc018833c80830edc4a786a50d2e3fd201ccd95028e0aaa008c289054d00362b58b50800f01040058043002201043628039001a0c94003835d0bde469c03840418022001c4ec800d0c4a00e442483cf079208a41d780e3095a1cfa008c00d008214dc00887d902d62584036800500ee067c113842a80830034008843520da050408f8007009e00ce55d80330d660096319868d004900ce020868d0d6e18cc6764025808e28c2006c033001601bc363805500660c94652906d000e0034021852d0a8a023431f8025056602742b7881101990036192901f026a1894046807301522e4c21585e9001901ce11782130c6606a2037c033001601540038033109201bc29f8cb5064a329483680430d8a009404682b3019a01c631f809c80df00cc1928ca520da016413083a7203e01543588007015a010c0398543011a0aca02ac033064a3294130906d00b21ac402a816b129e01b4148800b085611040658e23076d0156424803320da04b40a09071064a32941308059023e1ac4003804f00861b141ee800b07b2014602886b30d6e2902028c07d0d9618cc3f387ef06461a2c020804704a604546584047a0c2137c51b4041881228d2019c039000e013c424801113b20f3c1e483af040a0e4445e8047008222b4075863f17061b743f786450d161a1424d81ff006501061c883af009e13245f8862500a21a14082822d07861fa435081ff0f3a010470d40518c8a17b48408e070db9011e45e89d907920e441e78205109202b45c187f70dba1fbc03086450d162fc434288ad093607fc31f803384b62882008c00700722124008862500660f3c1e483af044607fc39f80e28023001c00840338c6605f2008c04700663bfc0084047802238bc1e783c9044642e477f81f08087001c3124039800e189a013c63911720dcc4eb4025864a1ac436283f11c16045c2f4800505661ab2008c63f02b5001e02783490002001c01280270cde187c424803900220ef4161914d1c5e0f24092814f07220ebc07184ad0b1e1a1432283c50102378c07a82fb04ba0a8c2698e2b170207c428e86dd060607647f68d4f1b3a10946d040398c3e000429b816d011e010c092803900660b848d3837d1c7d010e29b821b008e067c1508d9480730004132829f05463654089804702a5009e01280070002013c31085d5051a009c4ee82c3229a0f241c883af0072159c07a82650546010c0a7884901c60d442c784150b72378c078851d0c8a1b7418181d90daa353c6ce8dad02be369a021c6af128626fa01cc3c9075e453416189dd0002060c0c483f9029e015401c809501b6202425d80710c7221ea01cc265051a038c2c784151bc60f7417d80f11be22cb2013c621004a001c0008111051a14dc1ab8b1b05f202e2012c007007201440538025004e0b8417380f701f9009e1e483af109207fc34280a7079e187c12e82650546009c2a2816d067a41246c44027879e1fac2528bd1015e08b2012c007007201440538e2f004a020407a402580a2187c0038039014e00942a2816d07920ebc1e788490d8e013c17d84d3004e2fcc02180e3081e09c44b190810d09009e29683c9072201bc1e74025800e00e402880a7004a00cc17080f5215a1fa2012c03900a2001c05383c9079e187c717866f059e0d2412e829f0546009471587e90456002413a8027135243ec2ac8316814f0f241d788491c5e4064071808503fe027e21c8685078a42044b180810355021680c8eff071605da028c039000e0004310828d00a2027c2968545001e006407a82a3056609743108c9b051a1b1c80d8e0b1fe61a5c1988084813f001c01c80510c42029c059856b0a3e027a059c039000e014409b40a7851a03d204fc25d0d5e188414686c72036382c7f983af0d4a0cc404f40518c42326c14686c701860d5c6ca84591fd63fcc3528697065e02440288019010a1ccc17040858c42099417d80850826031c84082f3048a0874053810680a3223c310809107f23bfc028409f8c42099417d808508260614063405181220a346ca832f0d2e1a947f986c708b2030c000803304ca0a8c17d8ca9010a065c209822300a22cb2048c0c30a6a08244a28103018a10542af83a88073000401c8138810f38f436e4039800e04c409f861f000200e448d804f157a2e0c3f685bd03be) (ReplayFast.packedGroup 6 0x4a40618631059a030459c8d311a2a2f7465e8a7700b2038c21c8cfa8043438c0028389000a18c40cd8932802f41948304015879638ac5bf4003800a09f40018009002700144ee84068007001413e8009000608440028069079e0f240ed82050722004c042801b02f60154221844e8027000c10883c9075e0e440358009000a013c0ff86850c8a004c16086dd18ed004e1d78e2f0102061a004c00518e9001e02b8cc080072e8c0038003000a277413e4003800a0844003800304fa15bc05782190796009c17389fb03d60eac12e812b005d000e002800304f609fa001c0050012000c64d801519361b141468459037e15847f5804a800731cc00182c1002634dc67280511986076c7f3401380060b0429d862118de193433d8fdb00263f4a004c211000e0024362828d193611640978015802a001469b8d1b021e339402786b7002d005600290e3009e315c3598c650a4a005a004c56b000a188402083a518e600241f9851d0cc6000c3108e1f0d961f947f18c6f1bda07ec02f864d1bda3f2c7ae84ff0c623382004c6311a61001e0028273174600141088007002a0b0c1e483af01c645341e7856706a2002414688dd01ea0084151814f112e05a42a082b3007500262b386210056039c00480490fd605a2015c541220201944df401b964e24b41b98d18802b0e246994007802a00140bd8055000e006c80d83910056013c36e87f70c8a01842b1803280573464671805302a9006e2038034800f0014108827300aa05ec2a1801503920b3c057856f16fe03dc11f802d1522016c331874b0c42000c01f809b000e05e200ac015000a09ca00ac015000a015400d8005009e0e240528b830fde1a2c04c863b01a1005600a8211059e32d40a7853f077a00141a48897007217541468f0b05da0a0484e8761062635740728c2c802b00142038211017e00140158595002a00da02fca4920b20d941f1841a808b0114081400786e6001a02ac0551665005e36587e705ae017c0fd801680bf33944cc8be3098e3402022c6cd0d5e157c0224059824e24a40c5402b8abe00ac49b4045808a2d4202bcb0d1819015649c83731a6d01464cc8b33024e330a026c65f0c49011e0908042808b13240e9831a8087010c0b0825105ce0b8404b82b103aa23ac1c040438ed21db43bb8629070207541588e34807f14b42a2803e807314b42a28038807b0b8c173823f01e500de00186210a8605ec7ec4033851a3fcc362860d058a00dc0d5841a8053000401981cf034a00a40a5402b8996150c0a484611e0a00f4872802a807f000c3108fda807736c436a40398006188479040358c42000c2a1817b096e014c7e94033a29a018a016c16506de0fdc0a2841680530cc42234027843202aa012c28d0c3e0f4413282a6803f09448794005800a0b4200cc0e30d0a0ebc1838356800b00140ab4017816a1fda008c0010235003e19780b0800f2cd457c40059092004400787d90002001c0278019003e001400b816306c206c2002c7d9064a000408e8e0b000a07e200bc0070032003c046804f002e05a42a0841f0022007c15b82cf004a0724057809a804b0064007800100ce035c3598017009e0224319868d146228f444688b6803f003c00580270033013c003800f20da1f641308019002e004408f8001086a00ca00bc011001e1ac4003804f08f202340d88fed001e004423c800b003d0046007800b0022003c3ec906d00b21ac40128029012a10ac00b802d0daa15ac5f74025801e004406b86b30fb209848368059064a00043588007009e00d480f839d005a15bc01286c70c162e7c0d880ef0179009608f8cb50146009201ac00f0022035c3ec906d00b2001c027802d006a053408b803912c20e4429685450fee15c47234039845e32d429f863303523e5a01ac44b045e1f64130906d00b20c94358804f09b60e9c04983f50c6606a47018f83011a150c74884f50d8e00fc1f283e91f163e3c3ca878b02e900b60088027801e007e00080708023003c005800f20da050483887d904c2047c0008007009e212400c80111932014200cc12d00b20c94358816b00da032c1e980050361004600780010099003e003815900d600440138159079e001c008800f100a1d2c857400f801e05648a68011009e001c00c814f07920104161806b01e6198c0f880090ace1b546db863900bd00661e486af137e06c40d690ca801f0564008800700d6009c00782e70022001c22d400f80220564003806b004e00640ac825d001e01fc5bf4019800e05640358011004e003c1e783c904ba0eac1168e2b14ed003e008800702b201ac007401182b227740088159000e01ac06e4011800e0564035804f00820044362828d193642bc1ab845904ca0ebc00c801f0406365481d86690639007e2ea82cf058214ec7d182cd1f4e18cc375401982b2001c008828d06ae0e44035804f012218e452f81810d9618cc3f28ceb1a4237946a34011800e0564020806b009e0044021863900320b941578079003e011401a401f890a0fe40a18119005a3edc19d81931e290066008806b090a013c128802d0032007c3198d38803f099412880c300820ef4167804f0b862e6c31987e70fda1f1c2de85d307da00e40d882ad008e09dc1d883c70076368c11d82230806007c07140398d8e01ec00280e308b206ac7f98039086e))) (q (ReplayFast.packedGroup 4 0x270400080050013294c22a88b4800f002c001c003000a0024002800302e23bfc0018005001200141088003000e0f241d783cf00d605c411180e3007a013434281ff01fe007471440099c9e294a003c0dd0007001413e80090026001413e800d000e013c0078003000a0f3c1e48eff043a0e441d780e30036015420687f714ba15d41c9892706e62c7a006c01f000e013c108800f000600141e7806b079238bc1d7800d010a088c0ff809f003100361e48391079e0154116840d020a021a003c007001e000c1088005001a09cc0188e28801b00141e4803d015e0172003c005132e00547148005001e08440018273004a34ac68c8c2704162cc4006800718922ac4093801719fe15845c28d2f0ae20aea00bc01712e900561088003000a0f3c1e48e2f040a0e445f08b31132e00540228cc1024e010a00ac997072208140238936801f003c00a914d003d005600a801f800a09f200ac00f0026000c007821113ba00a409183c907560f3c1028391000a2cc44cb804317c1003e5d180030042438c1088005003e07cc00781290029007e8718005003e09ec22b401f800600840078023000a438c624804f0422030c09480271a2e2cbc69a8bdf197e26540938059170633f43f384390ed60c8c071801f1be9009e00280030042003c0118c490422) (q (ReplayFast.packedGroup 2 0x14000800315e900060008a148007000c5b1836718e9001605b80039086000c0038009000a1b3c005896100da0a441db4005800e000c19286b100122c94002806d08820042004c0070192000a002c003000200140058008800f000c0008005000e41b408f8a53009e28ec52a80a114a5001e0018325000e) (ReplayFast.packedGroup 0 0x386)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41657 : (runProg 6 (evenMask 217) (s41657,get4 s41657 0) p41657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h36 h46 h54 h64 h75 h79 h88 h94 h100 h114 h117 h124 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s41657 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),(R (R Z5121 u20 20) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5594 u36 36) u100 100) u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2659,Z6340,Z2659,Z2659⟩⟩,⟨⟨(R Z190 u100 100),(R Z4619 u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z942 u20 20),(R Z5216 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1996 7),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6726,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4845 u36 36) u100 100) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5365,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2209,(R (R Z5827 u114 114) u127 127),Z2209,Z2209⟩,⟨Z3359,Z7059,Z3359,Z3359⟩⟩,⟨⟨(R u28 Z560 28),(R Z5006 u114 114),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5485,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2415,Z6056,Z2415,Z2415⟩,⟨Z3609,Z7465,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4128 u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z800,(R Z5141 u20 20),Z800,Z800⟩,⟨Z1871,(R Z5634 u117 117),Z1871,Z1871⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6432,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z271,(R Z4751 u20 20),Z271,Z271⟩,⟨Z1006,(R (R Z5248 u36 36) u100 100),Z1006,Z1006⟩,⟨(R Z2052 u36 36),(R (R Z5742 u114 114) u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2958 121),Z6885,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z452,Z4873,Z452,Z452⟩,⟨(R u57 Z1248 57),(R Z5393 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,(R Z5847 u117 117),Z2245,Z2245⟩,⟨Z3427,Z7168,Z3427,Z3427⟩⟩,⟨⟨Z599,(R Z5051 u117 117),Z599,Z599⟩,⟨Z1574,Z5510,Z1574,Z1574⟩,⟨Z2461,Z6122,Z2461,Z2461⟩,⟨Z3670,Z7627,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4230 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R (R Z5164 u20 20) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,(R (R (R Z5661 u36 36) u100 100) u124 124),Z1919,Z1919⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6580,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4778 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1060,(R Z5300 u114 114),Z1060,Z1060⟩,⟨Z2083,(R (R Z5777 u114 114) u124 124),Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z6910 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z482,(R (R Z4899 u117 117) u124 124),Z482,Z482⟩,⟨(R (R Z1336 u92 92) u94 94),Z5423,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5867 u127 127),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3488,(R Z7267 u75 75),Z3488,Z3488⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z5069 u20 20) u117 117),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u28 Z1612 28),Z5533,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2506 u128 128),(R Z6184 u75 75),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3760,Z7824,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4405 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,(R (R (R Z5189 u20 20) u117 117) u127 127),Z895,Z895⟩,⟨Z1963,(R (R (R Z5683 u36 36) u100 100) u117 117),Z1963,Z1963⟩,⟨Z2858,Z6660,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z332 71),Z4813,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z5341,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5803 u114 114) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3317,Z6978,Z3317,Z3317⟩⟩,⟨⟨Z517,Z4955,Z517,Z517⟩,⟨(R Z1393 u75 75),(R (R Z5447 u36 36) u100 100),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2382 126),Z6004,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3547,Z7298,Z3547,Z3547⟩⟩,⟨⟨Z689,(R (R (R Z5090 u20 20) u36 36) u100 100),Z689,Z689⟩,⟨(R u65 Z1698 65),(R (R Z5575 u114 114) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z6268,Z2635,Z2635⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3988,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z771,(R (R Z5126 u20 20) u127 127),Z771,Z771⟩,⟨(R Z1789 u36 36),(R Z5604 u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2663,Z6356,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4675 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z948,(R (R Z5223 u36 36) u100 100),Z948,Z948⟩,⟨(R u71 Z2012 71),(R (R (R Z5706 u36 36) u100 100) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),Z6744,(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z387,(R Z4855 u117 117),Z387,Z387⟩,⟨(R u71 Z1175 71),(R Z5371 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2221,(R Z5832 u117 117),Z2221,Z2221⟩,⟨Z3378,Z7078,Z3378,Z3378⟩⟩,⟨⟨Z564,(R Z5019 u124 124),Z564,Z564⟩,⟨Z1487,(R (R Z5495 u114 114) u117 117),Z1487,Z1487⟩,⟨Z2425,Z6084,Z2425,Z2425⟩,⟨Z3620,Z7470,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4171 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z804,(R (R Z5146 u20 20) u124 124),Z804,Z804⟩,⟨Z1879,(R (R Z5642 u114 114) u127 127),Z1879,Z1879⟩,⟨(R u54 Z2722 54),Z6448,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z290,(R (R (R Z4756 u20 20) u36 36) u100 100),Z290,Z290⟩,⟨(R Z1019 u88 88),(R (R Z5253 u36 36) u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2058,(R Z5747 u117 117),Z2058,Z2058⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z461,(R Z4879 u117 117),Z461,Z461⟩,⟨(R u121 Z1270 121),(R Z5399 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2252,(R Z5854 u114 114),Z2252,Z2252⟩,⟨Z3445,(R Z7197 u75 75),Z3445,Z3445⟩⟩,⟨⟨Z612,(R Z5057 u20 20),Z612,Z612⟩,⟨Z1579,Z5516,Z1579,Z1579⟩,⟨(R (R Z2477 u46 46) u64 64),Z6144,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3694,Z7777,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4240 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),(R (R Z5171 u20 20) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u117 117),(R (R (R Z5666 u36 36) u100 100) u114 114),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2827,Z6596,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4787 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1073 u117 117),(R Z5307 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2112 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u28 Z3091 28),(R Z6916 u75 75),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z486,(R Z4908 u20 20),Z486,Z486⟩,⟨Z1341,(R Z5430 u127 127),Z1341,Z1341⟩,⟨Z2310,(R (R (R Z5871 u117 117) u124 124) u127 127),Z2310,Z2310⟩,⟨Z3500,(R Z7274 u75 75),Z3500,Z3500⟩⟩,⟨⟨Z652,(R Z5073 u20 20),Z652,Z652⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R Z5541 u127 127),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6212 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3789,Z7831,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4457,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,(R (R Z5196 u36 36) u100 100),Z907,Z907⟩,⟨(R Z1974 u118 118),(R (R Z5690 u36 36) u100 100),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6676,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4827,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z5350 u124 124),Z1129,Z1129⟩,⟨Z2180,(R Z5810 u127 127),Z2180,Z2180⟩,⟨Z3321,Z7027,Z3321,Z3321⟩⟩,⟨⟨Z547,Z4968,Z547,Z547⟩,⟨(R u28 Z1400 28),(R (R Z5451 u36 36) u100 100),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u126 Z2390 126),Z6016,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3563,Z7376,Z3563,Z3563⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5096 u20 20) u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5580 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z6284,Z2643,Z2643⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4060,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z780,(R (R (R Z5130 u20 20) u36 36) u100 100),Z780,Z780⟩,⟨Z1803,(R Z5615 u124 124),Z1803,Z1803⟩,⟨Z2667,Z6384,Z2667,Z2667⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z961,(R Z5234 u127 127),Z961,Z961⟩,⟨(R u71 Z2019 71),(R Z5731 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6791,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4862 u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u24 Z1202 24),(R Z5380 u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2236,(R Z5836 u127 127),Z2236,Z2236⟩,⟨Z3385,Z7147,Z3385,Z3385⟩⟩,⟨⟨Z585,(R Z5038 u117 117),Z585,Z585⟩,⟨Z1553,Z5500,Z1553,Z1553⟩,⟨Z2438,Z6096,Z2438,Z2438⟩,⟨Z3642,Z7479,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4177 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z808 u79 79),(R (R Z5153 u20 20) u117 117),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1894,(R (R Z5648 u117 117) u124 124),Z1894,Z1894⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6472,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z294,(R Z4760 u20 20),Z294,Z294⟩,⟨Z1023,(R Z5267 u127 127),Z1023,Z1023⟩,⟨Z2071,(R Z5757 u117 117),Z2071,Z2071⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6895,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z472,(R Z4888 u127 127),Z472,Z472⟩,⟨(R u121 Z1277 121),(R (R Z5406 u114 114) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,(R (R (R Z5859 u114 114) u117 117) u127 127),Z2261,Z2261⟩,⟨Z3454,(R Z7234 u75 75),Z3454,Z3454⟩⟩,⟨⟨Z621,(R (R (R Z5061 u20 20) u36 36) u100 100),Z621,Z621⟩,⟨Z1590,(R Z5520 u127 127),Z1590,Z1590⟩,⟨Z2489,Z6154,Z2489,Z2489⟩,⟨Z3710,Z7802,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4320,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z864,(R (R Z5180 u20 20) u114 114),Z864,Z864⟩,⟨Z1928,(R (R (R Z5671 u36 36) u100 100) u127 127),Z1928,Z1928⟩,⟨Z2836,Z6612,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),Z4796,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u24 Z1077 24),(R Z5311 u127 127),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u121 Z2121 121),Z5791,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3198 126),Z6934,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z490,(R (R Z4925 u36 36) u100 100),Z490,Z490⟩,⟨Z1358,Z5435,Z1358,Z1358⟩,⟨Z2334,Z5960,Z2334,Z2334⟩,⟨Z3506,(R Z7282 u75 75),Z3506,Z3506⟩⟩,⟨⟨Z663,(R Z5078 u20 20),Z663,Z663⟩,⟨Z1659,Z5561,Z1659,Z1659⟩,⟨(R u54 Z2579 54),(R Z6228 u75 75),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3800,Z7843,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4490 u36 36) u100 100) u114 114),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z914 u114 114),Z5203,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u54 (R u24 Z2882 24) 54),Z6692,(R u54 (R u24 Z2882 24) 54),(R u54 (R u24 Z2882 24) 54)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z4834 u117 117),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R (R Z5355 u36 36) u100 100),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2187,(R (R Z5816 u124 124) u127 127),Z2187,Z2187⟩,⟨Z3326,Z7032,Z3326,Z3326⟩⟩,⟨⟨Z551,Z4983,Z551,Z551⟩,⟨(R u28 Z1407 28),(R Z5462 u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2401,Z6028,Z2401,Z2401⟩,⟨Z3583,Z7393,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5103 u20 20) u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1734 u36 36),(R Z5585 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2647,Z6300,Z2647,Z2647⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4116 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z796,(R (R (R (R Z5134 u20 20) u36 36) u100 100) u117 117),Z796,Z796⟩,⟨(R Z1814 u100 100),(R Z5626 u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6416,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z267,(R Z4747 u117 117),Z267,Z267⟩,⟨Z968,Z5242,Z968,Z968⟩,⟨Z2024,(R Z5738 u114 114),Z2024,Z2024⟩,⟨(R u121 Z2954 121),Z6869,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4868,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u24 Z1206 24),(R Z5384 u114 114),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2240 u75 75),(R (R Z5841 u114 114) u124 124),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3413,Z7157,Z3413,Z3413⟩⟩,⟨⟨(R Z594 u75 75),(R (R Z5046 u114 114) u127 127),(R Z594 u75 75),(R Z594 u75 75)⟩,⟨Z1560,(R (R Z5505 u117 117) u127 127),Z1560,Z1560⟩,⟨(R (R Z2452 u79 79) u127 127),Z6112,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3649,Z7485,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4201,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R Z5158 u20 20),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,(R (R Z5656 u36 36) u100 100),Z1899,Z1899⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6488,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z298,(R Z4765 u20 20),Z298,Z298⟩,⟨Z1046,(R Z5288 u117 117),Z1046,Z1046⟩,⟨(R Z2078 u100 100),Z5771,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3022 57),Z6899,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z478,(R (R Z4893 u114 114) u127 127),Z478,Z478⟩,⟨(R u28 Z1291 28),(R Z5412 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2281,(R Z5863 u117 117),Z2281,Z2281⟩,⟨Z3471,(R Z7261 u75 75),Z3471,Z3471⟩⟩,⟨⟨Z632,(R Z5065 u20 20),Z632,Z632⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5529 u36 36) u100 100),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2501 u128 128),Z6168,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3741,Z7814,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4377,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z885 u20 20),(R Z5184 u20 20),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1954,(R (R (R Z5676 u36 36) u100 100) u117 117),Z1954,Z1954⟩,⟨Z2848,Z6636,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4801 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u24 Z1088 24),(R Z5321 u114 114),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u121 Z2128 121),(R Z5796 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,Z6942,Z3231,Z3231⟩⟩,⟨⟨Z500,(R Z4946 u114 114),Z500,Z500⟩,⟨(R Z1389 u92 92),Z5440,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2345,Z5976,Z2345,Z2345⟩,⟨Z3522,(R Z7288 u75 75),Z3522,Z3522⟩⟩,⟨⟨Z680,(R (R Z5086 u20 20) u124 124),Z680,Z680⟩,⟨(R u65 Z1689 65),(R Z5565 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z6244,Z2619,Z2619⟩,⟨Z3824,Z7849,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z181,(R (R (R Z4512 u36 36) u100 100) u127 127),Z181,Z181⟩,⟨Z932,Z5209,Z932,Z932⟩,⟨(R u7 Z1990 7),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u54 Z2890 54),Z6712,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R (R Z4839 u36 36) u100 100),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R u7 Z1146 7),(R (R (R Z5359 u36 36) u100 100) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,(R Z5821 u124 124),Z2196,Z2196⟩,⟨Z3352,(R Z7046 u75 75),Z3352,Z3352⟩⟩,⟨⟨Z555,(R (R Z4994 u36 36) u100 100),Z555,Z555⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z5480 u127 127),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2407,Z6040,Z2407,Z2407⟩,⟨Z3591,Z7457,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R Z5112 u20 20),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5589 u36 36) u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2655,Z6324,Z2655,Z2655⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3927 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R Z5122 u20 20),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R (R (R Z5596 u36 36) u100 100) u124 124),Z1765,Z1765⟩,⟨Z2660,Z6344,Z2660,Z2660⟩⟩,⟨⟨(R Z191 u100 100),(R Z4636 u117 117),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z943,(R Z5218 u117 117),Z943,Z943⟩,⟨(R u7 Z1997 7),(R (R (R (R Z5703 u36 36) u100 100) u117 117) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),(R Z6731 u75 75),(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4847 u36 36) u100 100) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z5366,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2216,(R Z5828 u117 117),Z2216,Z2216⟩,⟨Z3372,Z7070,Z3372,Z3372⟩⟩,⟨⟨Z561,(R Z5015 u114 114),Z561,Z561⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5486 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2417,Z6068,Z2417,Z2417⟩,⟨Z3610,Z7466,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4134 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z801,(R (R Z5142 u20 20) u114 114),Z801,Z801⟩,⟨Z1873,(R (R Z5639 u114 114) u117 117),Z1873,Z1873⟩,⟨(R (R Z2715 u100 100) u114 114),Z6436,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨Z287,(R Z4752 u20 20),Z287,Z287⟩,⟨Z1012,(R (R Z5250 u36 36) u100 100),Z1012,Z1012⟩,⟨(R Z2053 u36 36),Z5744,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2959 121),Z6886,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z453,(R Z4875 u127 127),Z453,Z453⟩,⟨(R u57 Z1254 57),(R Z5395 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2246,(R (R Z5848 u117 117) u124 124),Z2246,Z2246⟩,⟨Z3428,(R Z7183 u75 75),Z3428,Z3428⟩⟩,⟨⟨Z602,(R (R Z5052 u117 117) u124 124),Z602,Z602⟩,⟨Z1576,Z5512,Z1576,Z1576⟩,⟨Z2463,Z6124,Z2463,Z2463⟩,⟨Z3689,Z7628,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4232 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R Z5167 u20 20),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),(R (R (R Z5662 u36 36) u100 100) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6584,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4780 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1070,(R (R Z5301 u114 114) u124 124),Z1070,Z1070⟩,⟨(R u57 Z2086 57),(R (R Z5778 u114 114) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),(R Z6911 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z483,(R Z4902 u127 127),Z483,Z483⟩,⟨(R (R Z1337 u92 92) u94 94),Z5426,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z5868 u124 124) u127 127),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3489,(R Z7269 u75 75),Z3489,Z3489⟩⟩,⟨⟨(R Z649 u79 79),(R Z5070 u20 20),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u24 Z1614 24),Z5534,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u57 Z2509 57),(R Z6188 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3762,Z7826,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z901,(R (R Z5190 u20 20) u124 124),Z901,Z901⟩,⟨Z1965,(R (R (R Z5686 u36 36) u100 100) u127 127),Z1965,Z1965⟩,⟨(R (R Z2872 u117 117) u127 127),Z6664,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4814 u36 36) u100 100),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5346 u114 114),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2171,(R (R Z5805 u114 114) u124 124),Z2171,Z2171⟩,⟨Z3318,Z7017,Z3318,Z3318⟩⟩,⟨⟨Z518,Z4957,Z518,Z518⟩,⟨(R u28 Z1395 28),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2384 126),Z6008,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3548,Z7300,Z3548,Z3548⟩⟩,⟨⟨Z691,(R Z5091 u20 20),Z691,Z691⟩,⟨(R u65 Z1700 65),(R (R Z5576 u114 114) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,Z6272,Z2637,Z2637⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4002 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z774,(R (R (R Z5127 u20 20) u36 36) u100 100),Z774,Z774⟩,⟨(R Z1790 u36 36),(R Z5606 u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2664,Z6368,Z2664,Z2664⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4678 u114 114) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z950,Z5224,Z950,Z950⟩,⟨(R u71 Z2013 71),(R (R (R (R Z5707 u36 36) u100 100) u124 124) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),(R Z6749 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4856,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1177 u88 88),(R Z5372 u127 127),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2223,(R (R Z5833 u117 117) u124 124),Z2223,Z2223⟩,⟨Z3380,Z7103,Z3380,Z3380⟩⟩,⟨⟨(R u28 Z565 28),(R Z5020 u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1495 u94 94),(R Z5496 u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2427,Z6086,Z2427,Z2427⟩,⟨Z3632,Z7472,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4173 u20 20) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z805 u79 79),(R Z5148 u20 20),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1885,(R Z5643 u117 117),Z1885,Z1885⟩,⟨(R u54 Z2723 54),Z6460,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z291,(R Z4757 u20 20),Z291,Z291⟩,⟨(R Z1020 u92 92),(R (R (R Z5254 u36 36) u100 100) u117 117),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2059,(R (R Z5748 u117 117) u124 124),Z2059,Z2059⟩,⟨(R u121 Z2963 121),Z6892,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z467,(R Z4882 u127 127),Z467,Z467⟩,⟨(R u121 Z1271 121),(R Z5402 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R (R Z5855 u114 114) u124 124),Z2254,Z2254⟩,⟨Z3446,(R Z7198 u75 75),Z3446,Z3446⟩⟩,⟨⟨Z615,(R Z5058 u20 20),Z615,Z615⟩,⟨Z1580,(R Z5517 u117 117),Z1580,Z1580⟩,⟨(R (R Z2480 u46 46) u64 64),Z6148,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3696,Z7791,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4252 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R (R Z5174 u20 20) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R (R (R Z5668 u36 36) u100 100) u117 117),Z1924,Z1924⟩,⟨Z2828,Z6600,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z315 7),Z4788,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1074 u117 117),(R (R Z5308 u117 117) u124 124),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2115 121),(R Z5787 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6920,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z487,(R (R (R Z4909 u20 20) u36 36) u100 100),Z487,Z487⟩,⟨(R u28 Z1346 28),(R (R Z5431 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5872 u124 124) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,(R Z7275 u75 75),Z3501,Z3501⟩⟩,⟨⟨Z653,(R Z5075 u20 20),Z653,Z653⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5551,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R Z6216 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3793,Z7832,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4469 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,Z5197,Z911,Z911⟩,⟨(R Z1975 u118 118),(R (R (R Z5691 u36 36) u100 100) u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2876 u127 127),Z6680,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z4830,(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R (R Z5352 u36 36) u100 100),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2183,(R Z5811 u117 117),Z2183,Z2183⟩,⟨Z3322,Z7028,Z3322,Z3322⟩⟩,⟨⟨Z548,Z4971,Z548,Z548⟩,⟨(R u28 Z1401 28),(R (R (R Z5452 u36 36) u100 100) u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2391 126),Z6020,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,Z7378,Z3564,Z3564⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5098 u20 20) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1706,(R Z5581 u117 117),Z1706,Z1706⟩,⟨Z2644,Z6288,Z2644,Z2644⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4069,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z782,(R (R (R Z5131 u20 20) u36 36) u100 100),Z782,Z782⟩,⟨Z1805,(R Z5621 u117 117),Z1805,Z1805⟩,⟨Z2668,Z6392,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4712 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z964,(R (R Z5235 u36 36) u100 100),Z964,Z964⟩,⟨(R u71 Z2021 71),(R Z5732 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2950 121),Z6852,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4865,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R Z5381 u127 127),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨(R Z2237 u75 75),(R (R Z5837 u124 124) u127 127),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3386,Z7149,Z3386,Z3386⟩⟩,⟨⟨Z587,(R (R Z5043 u114 114) u117 117),Z587,Z587⟩,⟨Z1554,(R Z5502 u127 127),Z1554,Z1554⟩,⟨(R Z2449 u79 79),Z6100,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3644,Z7480,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4179 u20 20),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z809 u79 79),(R (R Z5155 u20 20) u124 124),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1895,(R (R Z5649 u117 117) u127 127),Z1895,Z1895⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6476,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z295,(R Z4761 u20 20),Z295,Z295⟩,⟨Z1032,(R Z5273 u117 117),Z1032,Z1032⟩,⟨Z2072,Z5758,Z2072,Z2072⟩,⟨(R u57 Z3019 57),Z6896,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z473,(R (R Z4890 u114 114) u117 117),Z473,Z473⟩,⟨(R u121 Z1279 121),(R (R Z5407 u114 114) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2269,(R (R Z5860 u114 114) u124 124),Z2269,Z2269⟩,⟨Z3456,(R Z7257 u75 75),Z3456,Z3456⟩⟩,⟨⟨Z623,(R Z5062 u20 20),Z623,Z623⟩,⟨(R Z1600 u79 79),(R (R Z5522 u36 36) u100 100),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2493,Z6156,Z2493,Z2493⟩,⟨Z3713,Z7811,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4323 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z873,(R (R (R Z5181 u20 20) u114 114) u124 124),Z873,Z873⟩,⟨Z1931,(R (R Z5672 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2837,Z6620,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z319 71),(R Z4797 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u24 Z1079 24),(R (R Z5315 u36 36) u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u121 Z2123 121),Z5793,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),Z6937,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z491,Z4929,Z491,Z491⟩,⟨Z1378,Z5436,Z1378,Z1378⟩,⟨Z2336,(R Z5964 u75 75),Z2336,Z2336⟩,⟨Z3517,(R Z7283 u75 75),Z3517,Z3517⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5082 u20 20) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5562 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u58 58),(R Z6232 u75 75),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3818,Z7844,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4498 u36 36) u100 100) u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z915 u114 114),(R Z5204 u117 117),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1984 7),(R (R (R Z5695 u36 36) u100 100) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2884,Z6700,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z341 7),Z4835,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R (R Z5356 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,(R Z5817 u114 114),Z2188,Z2188⟩,⟨Z3328,Z7033,Z3328,Z3328⟩⟩,⟨⟨(R u28 Z552 28),(R Z4987 u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1410 28),(R Z5463 u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2402,Z6030,Z2402,Z2402⟩,⟨Z3585,Z7453,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z710 7),(R Z5107 u20 20),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1735 u36 36),(R (R Z5586 u124 124) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2649,Z6304,Z2649,Z2649⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4121 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z797,(R (R (R Z5135 u20 20) u36 36) u100 100),Z797,Z797⟩,⟨(R Z1815 u100 100),(R Z5628 u117 117),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6420,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z268,Z4748,Z268,Z268⟩,⟨Z969,(R Z5243 u117 117),Z969,Z969⟩,⟨Z2030,(R (R Z5739 u114 114) u117 117),Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6878,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4869,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u24 (R Z1207 u20 20) 24),(R Z5389 u127 127),(R u24 (R Z1207 u20 20) 24),(R u24 (R Z1207 u20 20) 24)⟩,⟨(R Z2241 u75 75),(R (R Z5842 u114 114) u127 127),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3422,Z7158,Z3422,Z3422⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R Z5047 u117 117),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨Z1563,(R Z5507 u127 127),Z1563,Z1563⟩,⟨(R (R Z2453 u79 79) u127 127),Z6116,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3651,Z7508,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4221,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R (R Z5159 u20 20) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,(R (R (R Z5657 u36 36) u100 100) u114 114),Z1902,Z1902⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6492,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4766 u20 20) u124 124),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1047,(R Z5290 u124 124),Z1047,Z1047⟩,⟨(R Z2079 u100 100),(R Z5772 u124 124),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3029 57),Z6900,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z479,Z4895,Z479,Z479⟩,⟨(R u28 Z1302 28),(R (R Z5413 u117 117) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5864 u117 117) u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3472,(R Z7264 u75 75),Z3472,Z3472⟩⟩,⟨⟨Z635,(R Z5066 u20 20),Z635,Z635⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R (R Z5530 u36 36) u100 100) u124 124),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R Z2503 u128 128),(R Z6172 u75 75),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3754,Z7818,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4389,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z887 u20 20),(R (R Z5186 u20 20) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1955,(R (R (R Z5678 u36 36) u100 100) u124 124),Z1955,Z1955⟩,⟨Z2849,Z6644,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z326 71),Z4802,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u54 (R u24 Z1089 24) 54),(R (R Z5328 u36 36) u100 100),(R u54 (R u24 Z1089 24) 54),(R u54 (R u24 Z1089 24) 54)⟩,⟨Z2136,(R Z5798 u117 117),Z2136,Z2136⟩,⟨(R (R Z3232 u61 61) u64 64),Z6943,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z503,Z4949,Z503,Z503⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5441 u124 124),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2346,Z5980,Z2346,Z2346⟩,⟨Z3524,(R Z7289 u75 75),Z3524,Z3524⟩⟩,⟨⟨Z682,(R (R Z5087 u20 20) u127 127),Z682,Z682⟩,⟨(R u65 Z1692 65),(R Z5571 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6248,Z2620,Z2620⟩,⟨Z3825,Z7851,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z184,Z4544,Z184,Z184⟩,⟨(R Z938 u20 20),(R (R Z5210 u36 36) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1992 7),(R (R Z5699 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u54 (R u24 Z2894 24) 54),Z6713,(R u54 (R u24 Z2894 24) 54),(R u54 (R u24 Z2894 24) 54)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4840 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R (R Z5360 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R (R Z5824 u114 114) u117 117),Z2198,Z2198⟩,⟨Z3353,(R Z7049 u75 75),Z3353,Z3353⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4995 u36 36) u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z5482 u114 114),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2408,Z6044,Z2408,Z2408⟩,⟨Z3596,Z7461,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5114 u20 20) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1760 u100 100),(R (R Z5591 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2656,Z6328,Z2656,Z2656⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3976,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,(R (R Z5123 u20 20) u117 117),Z758,Z758⟩,⟨(R Z1787 u36 36),(R (R (R Z5597 u36 36) u100 100) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2661,Z6348,Z2661,Z2661⟩⟩,⟨⟨(R Z192 u100 100),Z4640,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z945,(R Z5221 u127 127),Z945,Z945⟩,⟨(R u71 Z2007 71),(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),Z6733,(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4848 u36 36) u100 100) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R Z5367 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2217,Z5829,Z2217,Z2217⟩,⟨Z3373,Z7073,Z3373,Z3373⟩⟩,⟨⟨(R u28 Z562 28),(R Z5017 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5487 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2418,Z6076,Z2418,Z2418⟩,⟨Z3611,Z7467,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4139 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z802,(R (R Z5144 u20 20) u117 117),Z802,Z802⟩,⟨Z1874,(R Z5640 u114 114),Z1874,Z1874⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z6440,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z288,(R Z4753 u20 20),Z288,Z288⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z5251 u36 36) u100 100),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2054,(R Z5745 u124 124),Z2054,Z2054⟩,⟨(R u121 Z2960 121),Z6887,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z456,Z4876,Z456,Z456⟩,⟨(R u121 Z1265 121),(R Z5396 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2248,(R Z5851 u127 127),Z2248,Z2248⟩,⟨Z3430,(R Z7194 u75 75),Z3430,Z3430⟩⟩,⟨⟨Z603,(R (R Z5053 u117 117) u127 127),Z603,Z603⟩,⟨Z1577,Z5513,Z1577,Z1577⟩,⟨Z2472,Z6136,Z2472,Z2472⟩,⟨Z3690,Z7672,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R (R Z5168 u20 20) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u117 117),(R (R Z5663 u36 36) u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2825,Z6588,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z310 7),Z4781,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1071 u117 117),(R (R Z5302 u114 114) u127 127),(R Z1071 u117 117),(R Z1071 u117 117)⟩,⟨(R u57 Z2089 57),Z5780,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),(R Z6912 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z484,(R Z4904 u20 20),Z484,Z484⟩,⟨(R Z1339 u94 94),(R Z5427 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z5869 u117 117) u124 124),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3491,(R Z7271 u75 75),Z3491,Z3491⟩⟩,⟨⟨Z650,(R (R Z5071 u20 20) u124 124),Z650,Z650⟩,⟨(R u28 (R u24 Z1623 24) 28),Z5535,(R u28 (R u24 Z1623 24) 28),(R u28 (R u24 Z1623 24) 28)⟩,⟨(R u57 Z2512 57),(R Z6200 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,Z7828,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4440,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,(R (R Z5191 u20 20) u127 127),Z902,Z902⟩,⟨(R Z1971 u118 118),(R (R (R Z5687 u36 36) u100 100) u114 114),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6668,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z334,(R Z4822 u117 117),Z334,Z334⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5348 u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2175,(R (R Z5806 u114 114) u127 127),Z2175,Z2175⟩,⟨Z3319,Z7018,Z3319,Z3319⟩⟩,⟨⟨Z519,Z4961,Z519,Z519⟩,⟨(R u28 Z1397 28),(R (R Z5449 u36 36) u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u126 Z2386 126),Z6012,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,Z7302,Z3550,Z3550⟩⟩,⟨⟨Z693,(R Z5093 u20 20),Z693,Z693⟩,⟨(R u65 Z1701 65),(R Z5577 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,Z6276,Z2640,Z2640⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4012,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z777,(R (R (R Z5128 u20 20) u36 36) u100 100),Z777,Z777⟩,⟨Z1791,(R Z5611 u114 114),Z1791,Z1791⟩,⟨Z2665,Z6376,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4680 u114 114) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z952,Z5227,Z952,Z952⟩,⟨(R u71 Z2016 71),(R Z5719 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),(R Z6760 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4857 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u24 Z1197 24),(R Z5376 u114 114),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2226,(R (R Z5834 u117 117) u127 127),Z2226,Z2226⟩,⟨Z3382,Z7114,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z566 28),(R Z5025 u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1496 u94 94),(R (R Z5498 u114 114) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2428,Z6088,Z2428,Z2428⟩,⟨Z3633,Z7473,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4174 u20 20) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z806 u79 79),(R Z5150 u20 20),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1888,Z5644,Z1888,Z1888⟩,⟨(R u54 Z2729 54),Z6464,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z292,(R Z4758 u20 20),Z292,Z292⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5262 u114 114),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2064,(R Z5750 u124 124),Z2064,Z2064⟩,⟨(R u121 Z2964 121),Z6893,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z469,(R Z4883 u114 114),Z469,Z469⟩,⟨(R u121 Z1274 121),(R (R Z5404 u114 114) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2255,(R (R Z5857 u114 114) u117 117),Z2255,Z2255⟩,⟨Z3451,(R Z7201 u75 75),Z3451,Z3451⟩⟩,⟨⟨Z618,(R Z5059 u20 20),Z618,Z618⟩,⟨Z1581,Z5518,Z1581,Z1581⟩,⟨Z2485,Z6150,Z2485,Z2485⟩,⟨Z3707,Z7792,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4276,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R (R Z5176 u20 20) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R (R Z5669 u36 36) u100 100),Z1925,Z1925⟩,⟨Z2830,Z6604,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z316 7),(R Z4793 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1075 u117 117),(R (R Z5309 u117 117) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2117 121),(R (R Z5788 u124 124) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6923,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z488,(R (R Z4917 u20 20) u117 117),Z488,Z488⟩,⟨(R u28 Z1347 28),Z5432,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2325,Z5956,Z2325,Z2325⟩,⟨Z3503,(R Z7277 u75 75),Z3503,Z3503⟩⟩,⟨⟨Z654,(R (R (R Z5076 u20 20) u36 36) u100 100),Z654,Z654⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5558 u127 127),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2564,(R Z6220 u75 75),Z2564,Z2564⟩,⟨Z3795,Z7837,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4484 u36 36) u100 100),Z141,Z141⟩,⟨(R Z912 u114 114),Z5200,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1976 u118 118),(R (R (R Z5692 u36 36) u100 100) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6684,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4832 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R (R Z5353 u36 36) u100 100),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨Z2185,(R (R Z5813 u117 117) u127 127),Z2185,Z2185⟩,⟨Z3324,Z7030,Z3324,Z3324⟩⟩,⟨⟨(R u28 Z549 28),(R Z4975 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1404 28),Z5456,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2393 126),Z6022,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3569,Z7382,Z3569,Z3569⟩⟩,⟨⟨(R Z703 u94 94),(R Z5099 u20 20),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1712,(R (R Z5582 u117 117) u124 124),Z1712,Z1712⟩,⟨Z2645,Z6292,Z2645,Z2645⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4076 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z783,(R (R (R (R Z5132 u20 20) u36 36) u100 100) u114 114),Z783,Z783⟩,⟨Z1808,(R Z5624 u127 127),Z1808,Z1808⟩,⟨Z2671,Z6400,Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4733 u20 20),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z966,Z5239,Z966,Z966⟩,⟨(R u71 Z2022 71),Z5735,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),Z6857,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4866 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u24 (R Z1204 u20 20) 24),Z5382,(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨(R Z2238 u75 75),(R (R Z5839 u114 114) u117 117),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3388,Z7150,Z3388,Z3388⟩⟩,⟨⟨Z590,(R Z5044 u114 114),Z590,Z590⟩,⟨Z1556,(R Z5503 u117 117),Z1556,Z1556⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6104 u75 75),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3645,Z7482,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4197,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,(R (R Z5156 u20 20) u127 127),Z811,Z811⟩,⟨Z1897,(R Z5651 u127 127),Z1897,Z1897⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6480,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z296,(R (R Z4762 u20 20) u114 114),Z296,Z296⟩,⟨Z1038,Z5277,Z1038,Z1038⟩,⟨Z2076,(R Z5759 u124 124),Z2076,Z2076⟩,⟨(R u57 Z3020 57),Z6897,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z476,(R Z4891 u114 114),Z476,Z476⟩,⟨(R u121 Z1280 121),Z5409,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,(R (R Z5861 u114 114) u127 127),Z2272,Z2272⟩,⟨Z3469,(R Z7258 u75 75),Z3469,Z3469⟩⟩,⟨⟨Z625,(R Z5063 u20 20),Z625,Z625⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5524 u36 36) u100 100),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2495,Z6160,Z2495,Z2495⟩,⟨Z3735,Z7812,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4369,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,(R (R (R Z5182 u20 20) u114 114) u127 127),Z882,Z882⟩,⟨Z1937,(R (R Z5673 u36 36) u100 100),Z1937,Z1937⟩,⟨Z2839,Z6628,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z321 71),(R Z4798 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 (R u24 Z1080 24) 54),Z5316,(R u54 (R u24 Z1080 24) 54),(R u54 (R u24 Z1080 24) 54)⟩,⟨(R u121 Z2125 121),(R Z5794 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6939,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z492,(R Z4933 u117 117),Z492,Z492⟩,⟨Z1385,(R Z5437 u114 114),Z1385,Z1385⟩,⟨Z2342,Z5968,Z2342,Z2342⟩,⟨Z3519,(R Z7284 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5084 u20 20) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5563,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6236,Z2613,Z2613⟩,⟨Z3821,Z7845,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4501 u36 36) u100 100),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z916 u114 114),(R Z5207 u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u7 Z1986 7),(R (R (R (R Z5696 u36 36) u100 100) u114 114) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u24 Z2885 24),Z6704,(R u24 Z2885 24),(R u24 Z2885 24)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4837 u127 127),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u7 Z1143 7),(R (R (R Z5357 u36 36) u100 100) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,(R Z5819 u117 117),Z2189,Z2189⟩,⟨Z3337,(R Z7038 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z553,(R Z4990 u127 127),Z553,Z553⟩,⟨(R u28 Z1413 28),(R Z5467 u114 114),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2404,Z6032,Z2404,Z2404⟩,⟨Z3586,Z7454,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z713 7),(R Z5110 u20 20),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,(R (R Z5587 u36 36) u100 100),Z1743,Z1743⟩,⟨Z2651,Z6316,Z2651,Z2651⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4123 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z798,(R (R (R (R Z5136 u20 20) u36 36) u100 100) u124 124),Z798,Z798⟩,⟨(R Z1816 u100 100),Z5629,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6424,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨Z269,(R Z4749 u124 124),Z269,Z269⟩,⟨Z999,(R Z5246 u127 127),Z999,Z999⟩,⟨Z2038,(R Z5740 u114 114),Z2038,Z2038⟩,⟨(R u121 Z2956 121),Z6879,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4870 u114 114),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u24 (R Z1208 u20 20) 24),Z5390,(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2242,Z5844,Z2242,Z2242⟩,⟨Z3424,Z7166,Z3424,Z3424⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z5048,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1566,(R (R Z5508 u124 124) u127 127),Z1566,Z1566⟩,⟨Z2454,Z6118,Z2454,Z2454⟩,⟨Z3663,Z7562,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4222,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R (R Z5161 u20 20) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1908,(R (R (R Z5659 u36 36) u100 100) u117 117),Z1908,Z1908⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6572,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4767 u20 20) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,(R Z5292 u114 114),Z1049,Z1049⟩,⟨(R Z2081 u100 100),(R (R Z5775 u114 114) u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3030 57),(R Z6902 u75 75),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z480,(R Z4897 u127 127),Z480,Z480⟩,⟨(R (R Z1313 u30 30) u58 58),Z5418,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2290 u100 100),(R (R Z5865 u117 117) u127 127),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3473,(R Z7265 u75 75),Z3473,Z3473⟩⟩,⟨⟨Z644,(R (R Z5067 u20 20) u114 114),Z644,Z644⟩,⟨Z1606,(R (R (R Z5531 u36 36) u100 100) u127 127),Z1606,Z1606⟩,⟨(R Z2504 u128 128),(R Z6176 u75 75),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3756,Z7822,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4392,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z891,(R (R Z5187 u20 20) u117 117),Z891,Z891⟩,⟨Z1957,(R (R (R Z5679 u36 36) u100 100) u127 127),Z1957,Z1957⟩,⟨Z2850,Z6652,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z328 71),(R Z4807 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,Z5332,Z1108,Z1108⟩,⟨Z2145,Z5799,Z2145,Z2145⟩,⟨(R (R Z3233 u61 61) u64 64),Z6945,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z514,(R Z4950 u124 124),Z514,Z514⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5442 u127 127),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u126 Z2377 126),Z5984,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3545,(R Z7292 u75 75),Z3545,Z3545⟩⟩,⟨⟨Z683,(R Z5088 u20 20),Z683,Z683⟩,⟨(R u65 Z1694 65),(R (R Z5573 u114 114) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6260,Z2623,Z2623⟩,Z3830⟩⟩,⟨⟨⟨Z188,Z4595,Z188,Z188⟩,⟨(R Z940 u20 20),Z5211,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1993 7),(R (R (R Z5700 u36 36) u100 100) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u24 Z2897 24),Z6723,(R u24 Z2897 24),(R u24 Z2897 24)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4842 u36 36) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5361 u36 36) u100 100) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,(R Z5825 u114 114),Z2204,Z2204⟩,⟨Z3355,(R Z7052 u75 75),Z3355,Z3355⟩⟩,⟨⟨Z557,(R (R (R Z4998 u36 36) u100 100) u117 117),Z557,Z557⟩,⟨Z1447,Z5483,Z1447,Z1447⟩,⟨Z2412,Z6048,Z2412,Z2412⟩,⟨Z3606,Z7463,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5115 u20 20) u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R (R Z5592 u36 36) u100 100) u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2657,Z6332,Z2657,Z2657⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3980 u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z770,(R (R Z5125 u20 20) u124 124),Z770,Z770⟩,⟨(R Z1788 u36 36),(R Z5602 u114 114),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2662,Z6352,Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4648 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z947,Z5222,Z947,Z947⟩,⟨(R u71 Z2010 71),(R (R (R Z5705 u36 36) u100 100) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2929 u88 88) u128 128),Z6736,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4853 u114 114),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u71 Z1174 71),Z5370,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2220,(R Z5831 u127 127),Z2220,Z2220⟩,⟨Z3375,Z7074,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z563 28),Z5018,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1484,(R Z5490 u117 117),Z1484,Z1484⟩,⟨Z2423,Z6080,Z2423,Z2423⟩,⟨Z3613,Z7469,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4160 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z803,(R Z5145 u20 20),Z803,Z803⟩,⟨Z1876,(R (R Z5641 u114 114) u124 124),Z1876,Z1876⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z6444,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z289,(R Z4755 u20 20),Z289,Z289⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R (R Z5252 u36 36) u100 100) u114 114),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R Z2055 u36 36),(R Z5746 u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,(R Z4877 u114 114),Z459,Z459⟩,⟨(R u121 Z1268 121),(R Z5397 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2249,(R (R Z5852 u124 124) u127 127),Z2249,Z2249⟩,⟨Z3443,(R Z7195 u75 75),Z3443,Z3443⟩⟩,⟨⟨Z609,(R Z5055 u127 127),Z609,Z609⟩,⟨Z1578,Z5514,Z1578,Z1578⟩,⟨(R (R Z2475 u46 46) u64 64),Z6142,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3691,Z7683,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4238 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R Z5169 u20 20),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u117 117),(R (R Z5665 u36 36) u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2826,Z6592,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z311 7),(R Z4782 u124 124),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1072 u117 117),Z5304,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2095 57),(R (R Z5784 u117 117) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),(R Z6913 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z485,(R Z4907 u20 20),Z485,Z485⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5429 u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2295,(R (R Z5870 u117 117) u127 127),Z2295,Z2295⟩,⟨Z3498,(R Z7273 u75 75),Z3498,Z3498⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5072 u20 20) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z5538 u117 117),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u57 Z2518 57),(R Z6208 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3776,Z7829,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4453 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z904,(R (R (R Z5192 u20 20) u124 124) u127 127),Z904,Z904⟩,⟨(R Z1973 u118 118),(R (R (R Z5689 u36 36) u100 100) u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2874 u117 117),Z6672,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4826 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5349,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2177,Z5808,Z2177,Z2177⟩,⟨Z3320,Z7021,Z3320,Z3320⟩⟩,⟨⟨Z546,(R (R Z4967 u36 36) u100 100),Z546,Z546⟩,⟨(R u28 Z1398 28),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2388 126),Z6014,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3551,Z7373,Z3551,Z3551⟩⟩,⟨⟨(R Z699 u94 94),(R Z5094 u20 20),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),Z5578,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,Z6280,Z2642,Z2642⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4032,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z779,(R (R (R Z5129 u20 20) u36 36) u100 100),Z779,Z779⟩,⟨Z1802,(R Z5613 u117 117),Z1802,Z1802⟩,⟨Z2666,Z6380,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4684 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,(R Z5231 u117 117),Z958,Z958⟩,⟨(R u71 Z2018 71),(R Z5724 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z6789,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4858 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u24 Z1198 24),Z5379,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2232,(R Z5835 u124 124),Z2232,Z2232⟩,⟨Z3384,Z7146,Z3384,Z3384⟩⟩,⟨⟨Z583,(R Z5036 u114 114),Z583,Z583⟩,⟨(R Z1498 u94 94),(R Z5499 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2432,Z6092,Z2432,Z2432⟩,⟨Z3635,Z7477,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4176 u20 20) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z807 u79 79),(R (R Z5151 u20 20) u114 114),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1893,(R Z5647 u117 117),Z1893,Z1893⟩,⟨Z2735,Z6468,Z2735,Z2735⟩⟩,⟨⟨Z293,(R Z4759 u20 20),Z293,Z293⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5264 u117 117),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2070,(R Z5751 u127 127),Z2070,Z2070⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6894,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z470,(R Z4885 u117 117),Z470,Z470⟩,⟨(R u121 Z1276 121),(R Z5405 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,(R (R (R Z5858 u114 114) u117 117) u124 124),Z2258,Z2258⟩,⟨Z3452,(R Z7223 u75 75),Z3452,Z3452⟩⟩,⟨⟨Z620,(R Z5060 u20 20),Z620,Z620⟩,⟨Z1584,(R Z5519 u124 124),Z1584,Z1584⟩,⟨Z2487,Z6152,Z2487,Z2487⟩,⟨Z3708,Z7793,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4319,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z859,(R (R (R Z5179 u20 20) u114 114) u117 117),Z859,Z859⟩,⟨(R u54 Z1927 54),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2833,Z6608,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z317 7),(R Z4795 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R Z5310 u124 124),Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R Z5790 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6931,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z489,Z4924,Z489,Z489⟩,⟨(R u28 Z1349 28),Z5434,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2330,Z5958,Z2330,Z2330⟩,⟨Z3505,(R Z7278 u75 75),Z3505,Z3505⟩⟩,⟨⟨Z657,(R Z5077 u20 20),Z657,Z657⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z5559,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2576,(R Z6224 u75 75),Z2576,Z2576⟩,⟨Z3799,Z7839,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4488 u36 36) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z913 u114 114),(R Z5202 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1977,(R (R (R Z5693 u36 36) u100 100) u114 114),Z1977,Z1977⟩,⟨Z2878,Z6688,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z339 7),Z4833,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R (R Z5354 u36 36) u100 100),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2186,(R Z5815 u127 127),Z2186,Z2186⟩,⟨Z3325,Z7031,Z3325,Z3325⟩⟩,⟨⟨Z550,(R (R Z4979 u36 36) u100 100),Z550,Z550⟩,⟨(R u28 Z1406 28),(R Z5458 u114 114),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u126 Z2394 126),Z6024,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3581,Z7388,Z3581,Z3581⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5100 u20 20) u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1729,(R (R Z5583 u117 117) u127 127),Z1729,Z1729⟩,⟨Z2646,Z6296,Z2646,Z2646⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4084,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z795,(R (R (R Z5133 u20 20) u36 36) u100 100),Z795,Z795⟩,⟨(R Z1813 u100 100),Z5625,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2677,Z6404,Z2677,Z2677⟩⟩,⟨⟨Z247,(R Z4745 u114 114),Z247,Z247⟩,⟨Z967,(R Z5241 u114 114),Z967,Z967⟩,⟨(R u71 Z2023 71),(R Z5737 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),Z6858,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4867 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u24 (R Z1205 u20 20) 24),Z5383,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R Z2239 u75 75),(R Z5840 u114 114),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3390,Z7153,Z3390,Z3390⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z5045 u114 114) u124 124),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨Z1557,(R (R Z5504 u117 117) u124 124),Z1557,Z1557⟩,⟨(R (R Z2451 u79 79) u127 127),Z6108,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3647,Z7484,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z4200,Z35,Z35⟩,⟨(R u1 Z814 1),(R Z5157 u20 20),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1898,(R (R Z5652 u124 124) u127 127),Z1898,Z1898⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6484,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z297,(R (R Z4764 u20 20) u117 117),Z297,Z297⟩,⟨Z1044,(R Z5281 u117 117),Z1044,Z1044⟩,⟨(R Z2077 u100 100),(R Z5770 u117 117),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3021 57),Z6898,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z477,(R (R Z4892 u114 114) u124 124),Z477,Z477⟩,⟨Z1288,(R Z5411 u127 127),Z1288,Z1288⟩,⟨Z2275,(R (R (R Z5862 u114 114) u124 124) u127 127),Z2275,Z2275⟩,⟨Z3470,(R Z7260 u75 75),Z3470,Z3470⟩⟩,⟨⟨Z631,(R Z5064 u20 20),Z631,Z631⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5525 u36 36) u100 100),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2498,Z6162,Z2498,Z2498⟩,⟨Z3737,Z7813,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4376 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z884,(R (R Z5183 u20 20) u117 117),Z884,Z884⟩,⟨Z1951,(R (R (R Z5674 u36 36) u100 100) u114 114),Z1951,Z1951⟩,⟨Z2842,Z6632,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z322 71),Z4800,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u54 Z1083 54),Z5319,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2126 121),(R Z5795 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3228,Z6941,Z3228,Z3228⟩⟩,⟨⟨Z499,(R (R Z4940 u36 36) u100 100),Z499,Z499⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5439 u117 117),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2344,Z5972,Z2344,Z2344⟩,⟨Z3521,(R Z7286 u75 75),Z3521,Z3521⟩⟩,⟨⟨Z679,(R Z5085 u20 20),Z679,Z679⟩,⟨(R u1 Z1672 1),(R Z5564 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2616,Z6240,Z2616,Z2616⟩,⟨Z3823,Z7847,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R Z4508 u36 36) u100 100) u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z917,Z5208,Z917,Z917⟩,⟨(R u7 Z1987 7),(R (R (R (R Z5697 u36 36) u100 100) u114 114) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u24 Z2888 24),Z6708,(R u24 Z2888 24),(R u24 Z2888 24)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4838 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R (R Z5358 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,Z5820,Z2194,Z2194⟩,⟨Z3351,(R Z7041 u75 75),Z3351,Z3351⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4992 u36 36) u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z5471 u124 124),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2406,(R Z6036 u75 75),Z2406,Z2406⟩,⟨Z3589,Z7456,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5111 u20 20) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,(R (R Z5588 u36 36) u100 100),Z1756,Z1756⟩,⟨Z2652,Z6320,Z2652,Z2652⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4124 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z799,(R (R (R (R Z5137 u20 20) u36 36) u100 100) u127 127),Z799,Z799⟩,⟨Z1817,(R Z5631 u127 127),Z1817,Z1817⟩,⟨Z2699,Z6428,Z2699,Z2699⟩⟩,⟨⟨Z270,(R Z4750 u127 127),Z270,Z270⟩,⟨Z1000,(R (R Z5247 u36 36) u100 100),Z1000,Z1000⟩,⟨Z2044,(R (R Z5741 u114 114) u124 124),Z2044,Z2044⟩,⟨(R u121 Z2957 121),(R Z6884 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,(R Z4872 u117 117),Z440,Z440⟩,⟨(R u57 Z1242 57),(R Z5391 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,(R Z5845 u124 124),Z2243,Z2243⟩,⟨Z3425,Z7167,Z3425,Z3425⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z5050 u127 127),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨Z1569,(R (R Z5509 u36 36) u100 100),Z1569,Z1569⟩,⟨Z2459,Z6120,Z2459,Z2459⟩,⟨Z3665,Z7601,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R (R Z5163 u20 20) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1918 u117 117),(R (R Z5660 u36 36) u100 100),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6576,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4773,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1051,(R (R Z5299 u114 114) u117 117),Z1051,Z1051⟩,⟨(R Z2082 u100 100),(R Z5776 u114 114),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3031 57),(R Z6909 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z481,(R Z4898 u117 117),Z481,Z481⟩,⟨Z1322,Z5420,Z1322,Z1322⟩,⟨(R Z2291 u124 124),(R Z5866 u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3475,(R Z7266 u75 75),Z3475,Z3475⟩⟩,⟨⟨(R Z646 u79 79),(R Z5068 u20 20),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u28 (R u24 Z1611 24) 28),Z5532,(R u28 (R u24 Z1611 24) 28),(R u28 (R u24 Z1611 24) 28)⟩,⟨(R Z2505 u128 128),(R Z6180 u75 75),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3759,Z7823,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4393,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,(R (R (R Z5188 u20 20) u117 117) u124 124),Z892,Z892⟩,⟨Z1961,(R (R Z5680 u36 36) u100 100),Z1961,Z1961⟩,⟨Z2857,Z6656,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z329 71),(R Z4809 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5340 u36 36) u100 100),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5800 u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6955,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z515,(R Z4951 u127 127),Z515,Z515⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z5445 u36 36) u100 100),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u126 Z2380 126),Z5996,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3546,Z7295,Z3546,Z3546⟩⟩,⟨⟨Z685,(R Z5089 u20 20),Z685,Z685⟩,⟨(R u65 Z1695 65),(R Z5574 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6264,Z2632,Z2632⟩,Z3835⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4603,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z941 u20 20),Z5214,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1995 7),(R (R (R Z5701 u36 36) u100 100) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2910,Z6725,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4843 u36 36) u100 100) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5362 u36 36) u100 100) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R (R Z5826 u114 114) u124 124),Z2207,Z2207⟩,⟨Z3357,Z7056,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z558 28),(R (R (R Z5001 u36 36) u100 100) u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1461,(R Z5484 u117 117),Z1461,Z1461⟩,⟨Z2413,Z6052,Z2413,Z2413⟩,⟨Z3608,Z7464,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z722 7),(R Z5116 u20 20),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5593 u36 36) u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2658,Z6336,Z2658,Z2658⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41657 ok41657)
