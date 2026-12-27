import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37171 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060728904) (lf 90117) (lf 90117)) (node (lf 125906229469349) (lf 954862082686779444) (lf 125906229469349) (lf 125906229469349)) (node (lf 99739700883462732043010058) (lf 8855473095452583051340) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792661942320) (lf 138000521297968) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 614411) (lf 112160655638556) (lf 614411) (lf 614411)) (node (lf 837764100167843978) (lf 13690830920) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48933972254741) (lf 1080987063388291168) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 738665112659066888) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 8264916056523206393896) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 864793387868880954) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 1130511268005314572) (lf 1826911) (lf 1826911)) (node (lf 3309881) (lf 855765297221861396) (lf 3309881) (lf 3309881))) (node (node (lf 2214830107) (lf 123156845821996) (lf 2214830107) (lf 2214830107)) (node (lf 15235326147) (lf 1080969472141819968) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 134703328296992) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 756690508365234204) (lf 936853183077679166) (lf 756690508365234204) (lf 756690508365234204)))) (node (node (node (lf 1204359) (lf 117657073336406) (lf 1204359) (lf 1204359)) (node (lf 1324114368627269666) (lf 8855392017465150701620) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 130306155323595) (lf 116556688998484) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007219) (lf 1103500669115629636) (lf 2007219) (lf 2007219))) (node (node (lf 7526974222789667537028) (lf 8855274910680699322396) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 13691076684) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610110881943) (lf 1117024657037197418) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211535) (lf 909801898499457032) (lf 3211535) (lf 3211535))) (node (node (lf 14295408773) (lf 125355600674856) (lf 14295408773) (lf 14295408773)) (node (lf 8120705065) (lf 918836584605384762) (lf 8120705065) (lf 8120705065)) (node (lf 14967029918) (lf 1130500273425743892) (lf 14967029918) (lf 14967029918)) (node (lf 3293511) (lf 882790196339834906) (lf 3293511) (lf 3293511))) (node (node (lf 6375596059) (lf 8412634126500250615852) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 1008923970718318664) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454227529) (lf 1130511269615927332) (lf 62129454227529) (lf 62129454227529)) (node (lf 954855489039663144) (lf 8191327255104513048646) (lf 954855489039663144) (lf 954855489039663144)))) (node (node (node (lf 2483134469) (lf 1080989263955099748) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 8855446060660679245876) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214727) (lf 9150666041026793046100) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 1130534361642156102) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302667) (lf 918820093004709916) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 14362165334) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882133) (lf 1130500272620437512) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 7453151215494289850380) (lf 3277083) (lf 3277083))) (node (node (lf 963857191810515078) (lf 1080956277062434856) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9224227823600260169882) (lf 1026922978078392378) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181475939) (lf 1130500273559961622) (lf 7181475939) (lf 7181475939)) (node (lf 3424615) (lf 792723701350400036) (lf 3424615) (lf 3424615))) (node (node (lf 10625756967207516225552) (lf 94565114265644) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127008023044291) (lf 125352782102600) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177901) (lf 1130512369261789222) (lf 16175177901) (lf 16175177901)) (lf 1138760))) (node (node (node (lf 1630343) (lf 7895981168451274506268) (lf 1630343) (lf 1630343)) (node (lf 92919873962120) (lf 126456320278586) (lf 92919873962120) (lf 92919873962120)) (node (lf 132506252353741) (lf 1117018059967332442) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056379) (lf 1130534363252768862) (lf 2056379) (lf 2056379))) (node (node (lf 14026940557) (lf 1008892085552283676) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 15033417824) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950553) (lf 1103512759717183496) (lf 16711950553) (lf 16711950553)) (node (lf 3162411) (lf 6125057699778824273932) (lf 3162411) (lf 3162411))) (node (node (lf 50031738707987) (lf 8486529186987256873000) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592305) (lf 8265096213702441074752) (lf 4362592305) (lf 4362592305)) (node (lf 1099008066820014244) (lf 1130500273828397082) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359091) (lf 882798992432857130) (lf 3359091) (lf 3359091))) (node (node (lf 55528894275619) (lf 125356405981236) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874309) (lf 9150548943038434689100) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324271) (lf 1130514568553513002) (lf 69826438324271) (lf 69826438324271)) (lf 16644104312)))) (node (node (node (node (lf 155659) (lf 1008918476045942860) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 1026919677798449204) (lf 125905692565637) (lf 125905692565637)) (node (lf 13691871426) (lf 8265105231896812109908) (lf 13691871426) (lf 13691871426)) (node (lf 132507057660081) (lf 1130512370872401982) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1663115) (lf 123155772080156) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 15033172040) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098997070630109380) (lf 1080987064327864416) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178761) (lf 747672311913824264) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 7896017203845363302440) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 8265006138411358617658) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 1103496267310956556) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162431) (lf 7674755343157132083220) (lf 3162431) (lf 3162431))) (node (node (lf 86321998758028) (lf 136350985551916) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 1026932871938015304) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 138002668584992) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 918820095219302428) (lf 7674737355146901635140) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1335435) (lf 9060565082) (lf 1335435) (lf 1335435)) (node (lf 126455112851590) (lf 8265105214304626065460) (lf 126455112851590) (lf 126455112851590)) (node (lf 114912724033677) (lf 8486529211176512684116) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 134703328591940) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 864776897476165660) (lf 253969) (lf 253969)) (node (lf 1062946280693907596) (lf 14227816532) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 118211661586583) (lf 1130480481410842632) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326223) (lf 999873891047030792) (lf 3326223) (lf 3326223))) (node (node (lf 117110136348821) (lf 136350717116456) (lf 117110136348821) (lf 117110136348821)) (node (lf 1531963) (lf 8412670162993851039802) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 1130512368053829652) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260747) (lf 90166933094432) (lf 3260747) (lf 3260747))) (node (node (lf 10671579287) (lf 954857685043019820) (lf 10671579287) (lf 10671579287)) (node (lf 954875284410613892) (lf 117656200593480) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731139051561) (lf 1103496268921569316) (lf 57731139051561) (lf 57731139051561)) (node (lf 94567328989228) (lf 8191327260602071187536) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 10000343173) (lf 136348770959466) (lf 10000343173) (lf 10000343173)) (node (lf 2751766537) (lf 9150611980239078457396) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 1117010363385856086) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 134703731245130) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140957193) (lf 8265096193911231774748) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672361) (lf 15033172058) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287332425) (lf 1103490769484300296) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277089) (lf 666609717644263436) (lf 3277089) (lf 3277089))) (node (node (lf 14563844233) (lf 9150503887250951602216) (lf 14563844233) (lf 14563844233)) (node (lf 69823216705583) (lf 1035930177333149754) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789603) (lf 1130512368188047382) (lf 15369789603) (lf 15369789603)) (node (lf 3391851) (lf 1071946878650482724) (lf 3391851) (lf 3391851))) (node (node (lf 2885984291) (lf 8486529189186280128556) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575395639430) (lf 126452293746760) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080994217999302828) (lf 1130522264866586662) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 14227767307))) (node (node (node (lf 1188972292932182020) (lf 98966515908636) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 32438747504683) (lf 12885491776) (lf 32438747504683) (lf 32438747504683)) (node (lf 131956429430988) (lf 131948912394330) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826438225983) (lf 5534653800828964536328) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 936845489248239752) (lf 1026906484061798428) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 132504104607913) (lf 136354743648356) (lf 132504104607913) (lf 132504104607913)) (node (lf 6107521051) (lf 1130485979237498892) (lf 6107521051) (lf 6107521051)) (node (lf 3309867) (lf 765688909446594572) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897410068490) (lf 9150620980841263448104) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953567408) (lf 9150548936441364922432) (lf 12953567408) (lf 12953567408)) (node (lf 57731273252903) (lf 1130514567479771162) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408249) (lf 972870984980430890) (lf 3408249) (lf 3408249))) (node (node (lf 55528894341157) (lf 136351522422836) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 1080976068271882316) (lf 57729259970569) (lf 57729259970569)) (node (lf 16108085478) (lf 134701583761450) (lf 16108085478) (lf 16108085478)) (lf 918836587893719098)))) (node (node (node (node (lf 548883) (lf 1008922874092453972) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 918833286070501428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624688778) (lf 9150548947436481200212) (lf 13624688778) (lf 13624688778)) (node (lf 132507124760752) (lf 1130525565012131902) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 80999653353768227677749252) (lf 131951865233436) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 16107044936) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1761367) (lf 1117018059967381604) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 8781505937789120135176) (lf 3293449) (lf 3293449))) (node (node (lf 12147925139) (lf 102265856147496) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 9150449853951027707962) (lf 99517816152213) (lf 99517816152213)) (node (lf 105785658228184424664121374) (lf 137998105378828) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3350935) (lf 747680004065984534) (lf 3350935) (lf 3350935))) (node (node (lf 10537304204) (lf 837764094731173932) (lf 10537304204) (lf 10537304204)) (node (lf 55530505183301) (lf 963886874261880904) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498665) (lf 16442523680) (lf 57731273498665) (lf 57731273498665)) (node (lf 1008892087766876188) (lf 7969930296323065118788) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 1597603) (lf 136348502523994) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 9150548929844295155764) (lf 2751782949) (lf 2751782949)) (node (lf 936861435992506508) (lf 1026937271729553492) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859795) (lf 1103496271203270726) (lf 1859795) (lf 1859795))) (node (node (lf 647179) (lf 1008892084880998428) (lf 647179) (lf 647179)) (node (lf 3288719399) (lf 14227947604) (lf 3288719399) (lf 3288719399)) (node (lf 8191327264458147414166) (lf 1130488177992351752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162391) (lf 666609712812425228) (lf 3162391) (lf 3162391))) (node (node (lf 152834129715218) (lf 837761895707918376) (lf 152834129715218) (lf 152834129715218)) (node (lf 1414164371814563866) (lf 1008908577555562554) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287299617) (lf 134700107366420) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342673) (lf 111057654333472) (lf 3342673) (lf 3342673))) (node (node (lf 14966579351) (lf 9150539918246993887276) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1026943867054456904) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 137999715991588) (lf 66527500509225) (lf 66527500509225)) (lf 963869285632622644))) (node (node (node (lf 11074117765) (lf 7527028272577902870556) (lf 11074117765) (lf 11074117765)) (node (lf 7046832169) (lf 9150666023434607001652) (lf 7046832169) (lf 7046832169)) (node (lf 53331750395977) (lf 9150611998930776129622) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 1130525566220091472) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 8855401011470265925660) (lf 2214731785) (lf 2214731785)) (node (lf 91880723694654925561987088) (lf 16107044954) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709622509781) (lf 1103496267042521096) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260709) (lf 7010456379322219577356) (lf 3260709) (lf 3260709))) (node (node (lf 14496743560) (lf 9150539916047970631720) (lf 14496743560) (lf 14496743560)) (node (lf 11732696719620923834398) (lf 1080966173606936634) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 57731139018789) (lf 134700241584150) (lf 57731139018789) (lf 57731139018789)) (node (lf 3285391) (lf 936839988938145830) (lf 3285391) (lf 3285391))) (node (node (lf 12013838499) (lf 94566456573996) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 136347898544200) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929871) (lf 1103512761730449446) (lf 62129856929871) (lf 62129856929871)) (lf 1138778))) (node (node (node (lf 1188989886728896521) (lf 7896017197248293535772) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 58827831894059) (lf 12885639232) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839151123) (lf 136347898544218) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 8781280757807751200776) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 8855473069064303984668) (lf 1812127763) (lf 1812127763)) (node (lf 1080961228892078224) (lf 136354877866086) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 745549) (lf 137998104789004) (lf 745549) (lf 745549)) (node (lf 3244337) (lf 882782499758440460) (lf 3244337) (lf 3244337))) (node (node (lf 6862900449933387776138) (lf 810742496966901804) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581232) (lf 105561572720704) (lf 1581232) (lf 1581232)) (node (lf 131407143526599) (lf 137999044902938) (lf 131407143526599) (lf 131407143526599)) (node (lf 3187075) (lf 7674728344649111994430) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044227608580) (lf 7822284277342989189172) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 57730333745161) (lf 1008918473831350348) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958118) (lf 1130511270421233712) (lf 1958118) (lf 1958118)) (lf 102263910383674)))) (node (node (node (node (lf 1138821) (lf 1008923970718318603) (lf 1138821) (lf 1138821)) (node (lf 1324083581899038754) (lf 7896161325630509187124) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 44535388921869) (lf 1035944469373599828) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 1130512371275055172) (lf 2023669) (lf 2023669))) (node (node (lf 112710479126669) (lf 837755297430192156) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577771) (lf 117661435084876) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232641372183) (lf 1117019159479009382) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 882780300735184904) (lf 3244301) (lf 3244301))) (node (node (lf 117110136283283) (lf 116559507521576) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566636692) (lf 1035930175722291258) (lf 134152566636692) (lf 134152566636692)) (node (lf 15034212566) (lf 137998641659924) (lf 15034212566) (lf 15034212566)) (node (lf 3162439) (lf 855768595756744730) (lf 3162439) (lf 3162439))) (node (node (lf 4228128799) (lf 864785692495446060) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 1035944469373550664) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755017) (lf 1130496975964553252) (lf 66527500755017) (lf 66527500755017)) (node (lf 1116978478823964700) (lf 1071964470836527172) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1409359877) (lf 9329164378) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 1080962874132348980) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 1035944470984310868) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 1130525565549002822) (lf 2040053) (lf 2040053))) (node (node (lf 9961593105864873607178) (lf 1116978477548503068) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 4228243499) (lf 14362034262) (lf 4228243499) (lf 4228243499)) (node (lf 9076798001593970114710) (lf 1130493675550572552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326231) (lf 6493920523659648335884) (lf 3326231) (lf 3326231))) (node (node (lf 1252047977422446610) (lf 963862685005971496) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1126004372998078634) (lf 1116994970223067194) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101313232) (lf 137998775877654) (lf 15101313232) (lf 15101313232)) (node (lf 3375461) (lf 7305658340891777351716) (lf 3375461) (lf 3375461))) (node (node (lf 10625612834976808796176) (lf 8412679162496524402732) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12027736546106405347394) (lf 1117015860944044104) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1630363545429098570) (lf 1130507971215212582) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 12885426187))) (node (node (node (lf 13221798021) (lf 756690506419077148) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 112162668904506) (lf 92919941079177) (lf 92919941079177)) (node (lf 101553310987325458780586000) (lf 1080987063388209242) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264484952) (lf 134704670769240) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5436088337) (lf 1080949679992815644) (lf 5436088337) (lf 5436088337)) (node (lf 91882494649641645356941328) (lf 126458870415456) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 15101272279) (lf 1103503963624030216) (lf 15101272279) (lf 15101272279)) (node (lf 3227943) (lf 891789696731185164) (lf 3227943) (lf 3227943))) (node (node (lf 32437539397651) (lf 92366091010088) (lf 32437539397651) (lf 32437539397651)) (node (lf 105565935583390) (lf 1008911876090298432) (lf 105565935583390) (lf 105565935583390)) (node (lf 1099008066820260036) (lf 137999044313114) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408241) (lf 792726999885283370) (lf 3408241) (lf 3408241))) (node (node (lf 15235080355) (lf 116560312827956) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 8486457149184428113996) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574767) (lf 1103489672254357546) (lf 69826572574767) (lf 69826572574767)) (lf 15301640203))) (node (node (node (lf 1138699) (lf 8855247889082935050268) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 12885770304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134467) (lf 1035951066711900256) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 765686706262507528) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 9150666010240467468316) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 1032298) (lf 3959857203) (lf 3959857203)) (node (lf 794653) (lf 1130496974353940492) (lf 794653) (lf 794653)) (node (lf 3391797) (lf 999876090070286348) (lf 3391797) (lf 3391797))) (node (node (lf 837756402512576650) (lf 11543314476) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033746499) (lf 8855473088855513284672) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 138000118136864) (lf 135805726941351) (lf 135805726941351)) (node (lf 3383707) (lf 7674737351848366751806) (lf 3383707) (lf 3383707))) (node (node (lf 125906229436579) (lf 8412580087702768582708) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829040083011) (lf 8486529206778466173004) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856716849) (lf 1103500667773452336) (lf 62129856716849) (lf 62129856716849)) (lf 123151745351691))))) (node (node (node (node (node (lf 155653) (lf 954875280517398604) (lf 155653) (lf 155653)) (node (lf 125905424130181) (lf 963869282075738164) (lf 125905424130181) (lf 125905424130181)) (node (lf 99740291179273090748661770) (lf 9150621000632472748108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792259289136) (lf 1130534360165761072) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1155211) (lf 116558702215196) (lf 1155211) (lf 1155211)) (node (lf 102266058326154) (lf 14227767368) (lf 102266058326154) (lf 102266058326154)) (node (lf 119311307530437) (lf 1117015860944126048) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 6272640657369000624136) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 9150359772062875484200) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 7527136375461634375738) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034775) (lf 1103490769752735756) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 81370840039444) (lf 3359035) (lf 3359035))) (node (node (lf 15944730714125) (lf 125355869110316) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 954875276826345544) (lf 13624729795) (lf 13624729795)) (node (lf 1071983720075411622) (lf 138001863180320) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 10470088732) (lf 8191327250706466537534) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1335431) (lf 123154631229530) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 9150539922645040398388) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724082829) (lf 1008922871877861460) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 1130522266879852612) (lf 2056439) (lf 2056439))) (node (node (lf 7527046280383705464964) (lf 837755301054070812) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 136353133035596) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804250415303) (lf 136347898544234) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 7969930263337716285448) (lf 3244303) (lf 3244303))) (node (node (lf 14295670933) (lf 126455112319016) (lf 14295670933) (lf 14295670933)) (node (lf 171528109326376) (lf 918836585679126586) (lf 171528109326376) (lf 171528109326376)) (node (lf 1843297) (lf 1130507970007253012) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 936833391868379162) (lf 3342663) (lf 3342663))) (node (node (lf 4228112407) (lf 918828889097732140) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 1026938369496236104) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454227497) (lf 1103490771363348516) (lf 62129454227497) (lf 62129454227497)) (node (lf 1116985075625295912) (lf 972886378143219782) (lf 1116985075625295912) (lf 1116985075625295912)))) (node (node (node (lf 2483200005) (lf 1117018061242564708) (lf 2483200005) (lf 2483200005)) (node (lf 3288670245) (lf 9150593965840568942644) (lf 3288670245) (lf 3288670245)) (node (lf 6375989323) (lf 1080980467258097748) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 1130517869235929162) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 8855355975473992138780) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 131955757547606) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 1130507969201946632) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178785) (lf 7674512144379207122956) (lf 3178785) (lf 3178785))) (node (node (lf 10134659209) (lf 1116985074618269736) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 1035930175990972474) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1130507970141470742) (lf 7181492323) (lf 7181492323)) (node (lf 3457383) (lf 882795693897973796) (lf 3457383) (lf 3457383))) (node (node (lf 10625756967207516209168) (lf 94566456442924) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 117661100425350) (lf 126450951569480) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906676941) (lf 1130514568285077542) (lf 15906676941) (lf 15906676941)) (lf 13690830859))) (node (node (node (lf 1122313) (lf 774704903854850076) (lf 1122313) (lf 1122313)) (node (lf 96768366002312) (lf 12483117114) (lf 96768366002312) (lf 96768366002312)) (node (lf 123709085556881) (lf 126450951569498) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056429) (lf 134706147213416) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 8855446047466539712540) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 126459138850916) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867454570708) (lf 1130534357481406472) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195179) (lf 6272631652368769122316) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 8855464068462118993960) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592289) (lf 954868681233039424) (lf 4362592289) (lf 4362592289)) (node (lf 1892455) (lf 1130507970409906202) (lf 1892455) (lf 1892455)) (node (lf 3391859) (lf 891806191687614506) (lf 3391859) (lf 3391859))) (node (node (lf 29140078370853) (lf 126455917625396) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 1008918473160212556) (lf 44535120437257) (lf 44535120437257)) (node (lf 110621361578709332299202606) (lf 1130517867088445482) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 16643981323)))) (node (node (node (node (lf 286731) (lf 1117004866834595916) (lf 286731) (lf 286731)) (node (lf 125906229436549) (lf 98963160629300) (lf 125906229436549) (lf 125906229436549)) (node (lf 112163810721930) (lf 8412679184486756958292) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507124990160) (lf 1130514569895690302) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1155085) (lf 125354795368476) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 15301640264) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098997070630109332) (lf 1117015861346893920) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3211529) (lf 8781397851398063046664) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 810740297943646248) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187621) (lf 8486367067296275890234) (lf 3557187621) (lf 3557187621)) (node (lf 69825364451407) (lf 1130517865075179532) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244351) (lf 936830093333495828) (lf 3244351) (lf 3244351))) (node (node (lf 10537353364) (lf 11543756844) (lf 10537353364) (lf 10537353364)) (node (lf 8338874188302428700867) (lf 1035940071326974024) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 134704670638112) (lf 62129454243941) (lf 62129454243941)) (node (lf 954848891969896476) (lf 7969885260326791331908) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1597579) (lf 9329000538) (lf 1597579) (lf 1597579)) (node (lf 126455045701766) (lf 8412679166894570913844) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306155323533) (lf 1026937270387376212) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056419) (lf 138001863475268) (lf 2056419) (lf 2056419))) (node (node (lf 385041) (lf 918820090991411228) (lf 385041) (lf 385041)) (node (lf 1062944631225090188) (lf 123159530176596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804653068487) (lf 1103463281693196296) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178773) (lf 1071931485487693832) (lf 3178773) (lf 3178773))) (node (node (lf 117110136283269) (lf 11275321384) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 9150539925943575281722) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 1130514567077117972) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178833) (lf 765703198936973344) (lf 3178833) (lf 3178833))) (node (node (lf 12819095707) (lf 8265096202707324796972) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 7114276936) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642313) (lf 1130517866685792292) (lf 66528037642313) (lf 66528037642313)) (node (lf 12080701492) (lf 972891875701358672) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 11074084997) (lf 9329164394) (lf 11074084997) (lf 11074084997)) (node (lf 7046766629) (lf 1035926878798266420) (lf 7046766629) (lf 7046766629)) (node (lf 7449862223) (lf 117656200626262) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 138002266128458) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731789) (lf 8486457122796149047324) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446957) (lf 15301640282) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769429) (lf 1130512367248523272) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293473) (lf 8781316788803793485836) (lf 3293473) (lf 3293473))) (node (node (lf 10067542152) (lf 7896161319033439420456) (lf 10067542152) (lf 10067542152)) (node (lf 69823216705567) (lf 1080966172667363386) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007363) (lf 1130514567211335702) (lf 15504007363) (lf 15504007363)) (node (lf 3441003) (lf 765703203097755686) (lf 3441003) (lf 3441003))) (node (node (lf 2886000675) (lf 9150611975841031946284) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 8456585288) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 1130525563401519142) (lf 1957999) (lf 1957999)) (lf 14362402902))) (node (node (node (lf 1188989885118226436) (lf 810733699665920028) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 58827026571307) (lf 112163071557696) (lf 58827026571307) (lf 58827026571307)) (node (lf 123159329734800) (lf 136347495776346) (lf 123159329734800) (lf 123159329734800)) (node (lf 1720444884563640414) (lf 5682227753418909384712) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1204243) (lf 9150611967044938924060) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 15301853284) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232909840411) (lf 1103466580496564236) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391789) (lf 792710507210866700) (lf 3391789) (lf 3391789))) (node (node (lf 87421711769747) (lf 9150666016837537234984) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953567408) (lf 1008911876090445888) (lf 12953567408) (lf 12953567408)) (node (lf 61029808136231) (lf 1130517866014703642) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424633) (lf 882802290967740464) (lf 3424633) (lf 3424633))) (node (node (lf 55528894275589) (lf 12080627764) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333810761) (lf 1117004865827717196) (lf 57730333810761) (lf 57730333810761)) (node (lf 16108085478) (lf 138000118644778) (lf 16108085478) (lf 16108085478)) (lf 102263641817146)))) (node (node (node (node (lf 548899) (lf 1080980467862077524) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 8265060178308352278580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 963886876946251860) (lf 1679437) (lf 1679437)) (node (lf 132506990543024) (lf 138001460822078) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 81000833945388945089052676) (lf 136349911810076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510409228) (lf 16643981384) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232775721031) (lf 9150666049822886068324) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326217) (lf 7305793433487435923464) (lf 3326217) (lf 3326217))) (node (node (lf 14295408787) (lf 105564391079976) (lf 14295408787) (lf 14295408787)) (node (lf 134152566751396) (lf 864793391492759610) (lf 134152566751396) (lf 134152566751396)) (node (lf 105785658228184424395685918) (lf 1130534357749841932) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3547567) (lf 936831192845123606) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 837764095804915756) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 116554273030216) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642343) (lf 16845176864) (lf 66528037642343) (lf 66528037642343)) (node (lf 1026906486007955484) (lf 936856481612562500) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 7158066364012550996100) (lf 136347495645195) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 963869284760207412) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027697804) (lf 1035944469642133588) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 1130517868967493702) (lf 1859763) (lf 1859763))) (node (node (lf 385055) (lf 1026906483658915868) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 131955623329876) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061571222) (lf 134699301470216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227927) (lf 6051198665889813790732) (lf 3227927) (lf 3227927))) (node (node (lf 1252047977422446610) (lf 8264979106917989695528) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 105015911276715) (lf 1035930175722438714) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025179345) (lf 137998642249748) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277151) (lf 114356189265952) (lf 3277151) (lf 3277151))) (node (node (lf 14966841503) (lf 954857687458938924) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 1035951066443415624) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807456308923179341512744) (lf 1130534359360454692) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1116991672963498036))) (node (node (node (lf 13221601413) (lf 7822176177757792567324) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 1116991672091082804) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843418185) (lf 9150666042126304673878) (lf 62127843418185) (lf 62127843418185)) (node (lf 136356019618006) (lf 134704133898320) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 3288473609) (lf 9150548916650155622428) (lf 3288473609) (lf 3288473609)) (node (lf 91882494582086001678942224) (lf 16643981402) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136903762043093) (lf 1130517864806744072) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309861) (lf 747674506507845644) (lf 3309861) (lf 3309861))) (node (node (lf 14496727176) (lf 9150548923247225389096) (lf 14496727176) (lf 14496727176)) (node (lf 11732696719070832476190) (lf 1116994970625966138) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1603338648727339076) (lf 137998776467478) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3309935) (lf 972868785957175334) (lf 3309935) (lf 3309935))) (node (node (lf 15235063971) (lf 105565196386356) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 954875277229064268) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856929839) (lf 1130534359494672422) (lf 62129856929839) (lf 62129856929839)) (lf 15033491552))) (node (node (node (lf 11342520453) (lf 8264952078723155656732) (lf 11342520453) (lf 11342520453)) (node (lf 90067113590792198824411146) (lf 123158187999296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430150867) (lf 8855464099248444571744) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 5682272789415183171592) (lf 3187075) (lf 3187075))) (node (node (lf 5570256915) (lf 1080949679992946716) (lf 5570256915) (lf 5570256915)) (node (lf 1080969475564863632) (lf 15436071014) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 745501) (lf 1103472078054785036) (lf 745501) (lf 745501)) (node (lf 3260721) (lf 7674737324360576057356) (lf 3260721) (lf 3260721))) (node (node (lf 711654513434574986) (lf 9150395803058917769260) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 9150593972437638709312) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 1130534358689366042) (lf 131407143526567) (lf 131407143526567)) (node (lf 3219847) (lf 7969876249829001691198) (lf 3219847) (lf 3219847))) (node (node (lf 99517145063587) (lf 7896071253637961613364) (lf 99517145063587) (lf 99517145063587)) (node (lf 1663051) (lf 8855446073854818779212) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 1130512369932877872) (lf 1974385) (lf 1974385)) (lf 102263910547514)))) (node (node (node (node (lf 1204357) (lf 1035945568885194763) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253730) (lf 954862083089530932) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 42336231399437) (lf 116555346821204) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 1130514570298343492) (lf 2056437) (lf 2056437))) (node (node (lf 95118293049477) (lf 7527109337371195686940) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 13690945612) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441748167) (lf 9150666050922397696102) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260685) (lf 7674737322161552801800) (lf 3260685) (lf 3260685))) (node (node (lf 12147990677) (lf 117659019165736) (lf 12147990677) (lf 12147990677)) (node (lf 4362510377) (lf 102261695512634) (lf 4362510377) (lf 4362510377)) (node (lf 123160269340830) (lf 1130493676355878932) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211591) (lf 6125057707475405668378) (lf 3211591) (lf 3211591))) (node (node (lf 6375612447) (lf 7822338316140471222316) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 116555346772040) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500754985) (lf 1130500274499485732) (lf 66527500754985) (lf 66527500754985)) (node (lf 85771236130844) (lf 909835983359918150) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 2483101701) (lf 1117015861950873696) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 1116991671688183860) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465223) (lf 1080980466318524500) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 134703462809670) (lf 2007269) (lf 2007269))) (node (node (lf 1187979) (lf 918820091930968092) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 123159664394326) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 1130494775062216712) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 7010429357724455305228) (lf 3162395) (lf 3162395))) (node (node (lf 10671546515) (lf 1008898681950765096) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 102263037837370) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709958062288) (lf 1130493676490096662) (lf 123709958062288) (lf 123709958062288)) (node (lf 3391845) (lf 7674593222366639472676) (lf 3391845) (lf 3391845))) (node (node (lf 10625756950164884652048) (lf 963864885371519020) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027736550504451858498) (lf 1035953265466703944) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1630363545429098538) (lf 1103489671985922086) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 12886040640))) (node (node (node (lf 1122439) (lf 9150341751067296202780) (lf 1122439) (lf 1122439)) (node (lf 97318121824393) (lf 116560715481146) (lf 97318121824393) (lf 97318121824393)) (node (lf 101553901283135817486237712) (lf 1117015860944044122) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712122612) (lf 1130534362850115672) (lf 16712122612) (lf 16712122612))) (node (node (lf 5436219409) (lf 1116978477548650524) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766697) (lf 15033253984) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711885015) (lf 1130525561388253192) (lf 16711885015) (lf 16711885015)) (node (lf 3260711) (lf 909804095509102604) (lf 3260711) (lf 3260711))) (node (node (lf 50029725442067) (lf 1116985074618417192) (lf 50029725442067) (lf 50029725442067)) (node (lf 12886466718) (lf 1116998268757803072) (lf 12886466718) (lf 12886466718)) (node (lf 1099008066820260004) (lf 1130493676758532122) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3441009) (lf 7969849217236121141290) (lf 3441009) (lf 3441009))) (node (node (lf 12013887651) (lf 117659824472116) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 954875278302806092) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324327) (lf 1130511270018580522) (lf 69826438324327) (lf 69826438324327)) (lf 1106026))) (node (node (node (lf 106507) (lf 102265050841116) (lf 106507) (lf 106507)) (node (lf 837764100167843978) (lf 131954281152576) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14430134419) (lf 8855473106447699329120) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 909801896485847048) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 94569274638376) (lf 14161191059) (lf 14161191059)) (node (lf 3959840787) (lf 136355548954736) (lf 3959840787) (lf 3959840787)) (node (lf 696397) (lf 1130500272888872972) (lf 696397) (lf 696397)) (node (lf 3178809) (lf 1071933684510949388) (lf 3178809) (lf 3178809))) (node (node (lf 1286173) (lf 112161729380396) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1080969471202246720) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 134701985955872) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408255) (lf 891817186803892286) (lf 3408255) (lf 3408255))) (node (node (lf 99517413531813) (lf 8486367063997741006900) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829979623499) (lf 8855464088253328293964) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454063665) (lf 1130522265537675312) (lf 62129454063665) (lf 62129454063665)) (lf 125353386082376))))) (node (node (node (node (node (lf 286725) (lf 112159246467148) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 98962086887476) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385855918090) (lf 9150666036628746534988) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192107185) (lf 1103489673596534846) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269899) (lf 117658213859356) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 14362001480) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 123153758896224) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 6494001586253917896712) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 7896071256936496496698) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701915) (lf 1130512367516958732) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391803) (lf 792714905257377812) (lf 3391803) (lf 3391803))) (node (node (lf 18143888187405) (lf 11543593004) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 112156226453576) (lf 14161600707) (lf 14161600707)) (node (lf 1108012517094375590) (lf 138001997414432) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 10470121500) (lf 972881980096708670) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1597575) (lf 126452897726554) (lf 1597575) (lf 1597575)) (node (lf 92370185240710) (lf 954862085505450036) (lf 92370185240710) (lf 92370185240710)) (node (lf 112713566560397) (lf 9150593983432754987092) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 1103503967650562116) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980976582794) (lf 864776895194464284) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 13691240524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441649815) (lf 1117024657439916144) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 936823496263729160) (lf 3260687) (lf 3260687))) (node (node (lf 99516339626117) (lf 11275157544) (lf 99516339626117) (lf 99516339626117)) (node (lf 171531867521064) (lf 954865381624414266) (lf 171531867521064) (lf 171531867521064)) (node (lf 6510338129) (lf 1103489670777962516) (lf 6510338129) (lf 6510338129)) (node (lf 3162443) (lf 8191327230915257237530) (lf 3162443) (lf 3162443))) (node (node (lf 6375596055) (lf 9150503889449974857772) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 117654858416200) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 1130512369127571492) (lf 66527500738633) (lf 66527500738633)) (node (lf 837764098019508268) (lf 1071965570348154950) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 4630814725) (lf 126452897923174) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 1008905281033994292) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 1117009264277127252) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 1130522267282505802) (lf 8121147479) (lf 8121147479))) (node (node (lf 86871083401350) (lf 9150503880653881835548) (lf 86871083401350) (lf 86871083401350)) (node (lf 35737416622121) (lf 136353804124246) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769431) (lf 1103489669972656136) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211553) (lf 7969660049559096819724) (lf 3211553) (lf 3211553))) (node (node (lf 14563860629) (lf 7822338313941447966760) (lf 14563860629) (lf 14563860629)) (node (lf 35738356244527) (lf 8855473085556978401338) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504023779) (lf 1103489670912180246) (lf 15504023779) (lf 15504023779)) (node (lf 3228009) (lf 936838889426518052) (lf 3228009) (lf 3228009))) (node (node (lf 1335331) (lf 1008900881645305900) (lf 1335331) (lf 1335331)) (node (lf 126457193447558) (lf 1080990361923141704) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676909) (lf 1103496269055787046) (lf 15906676909) (lf 15906676909)) (lf 13691347020))) (node (node (node (lf 40134925950981) (lf 8486276978811053899804) (lf 40134925950981) (lf 40134925950981)) (node (lf 96768365985928) (lf 136351925076026) (lf 96768365985928) (lf 96768365985928)) (node (lf 132505178579089) (lf 1080990361923141722) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007277) (lf 138004682096744) (lf 2007277) (lf 2007277))) (node (node (lf 14026940553) (lf 9150593952646429409308) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 15301689444) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376087627) (lf 1103463281961631756) (lf 6376087627) (lf 6376087627)) (node (lf 3244331) (lf 738667311682322444) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 9150611973642008690728) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 9150539929242110165056) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 1130511268944838682) (lf 61029942616135) (lf 61029942616135)) (node (lf 3252619) (lf 936842187961401386) (lf 3252619) (lf 3252619))) (node (node (lf 55528357437477) (lf 12080463924) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745221) (lf 1026932871938129996) (lf 57730333745221) (lf 57730333745221)) (node (lf 110621361574202983892762670) (lf 1130522265135022122) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1032203)))) (node (node (node (node (lf 548875) (lf 112159515197516) (lf 548875) (lf 548875)) (node (lf 6641602578041397330052) (lf 1080962874132201524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13691871370) (lf 963886875604074580) (lf 13691871370) (lf 13691871370)) (node (lf 132507124990128) (lf 1130517868430622782) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 24740152582149) (lf 126454307012636) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055082509) (lf 15435874376) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098995421161226388) (lf 8855473108646722584676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227913) (lf 765686710423339016) (lf 3227913) (lf 3227913))) (node (node (lf 10182836931262867980292) (lf 8412526037910170271784) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557072917) (lf 864793390150582330) (lf 3557072917) (lf 3557072917)) (node (lf 69825364418639) (lf 1130525561656688652) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277119) (lf 1071938082557460500) (lf 3277119) (lf 3277119))) (node (node (lf 10537353356) (lf 7084387488397454164012) (lf 10537353356) (lf 10537353356)) (node (lf 1613893) (lf 1080976068271767624) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 138003205521440) (lf 66527500755045) (lf 66527500755045)) (node (lf 954848892238331932) (lf 891820485338775620) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1335443) (lf 131950455947354) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 963869283418030132) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 8855464092651374805076) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 1130534361507938372) (lf 2056403) (lf 2056403))) (node (node (lf 647185) (lf 954848888547246108) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 125358553464916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976533143) (lf 1130484879457419272) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195157) (lf 5534689831825006821388) (lf 3195157) (lf 3195157))) (node (node (lf 7822230220957683957892) (lf 7084387486198430908456) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814629418) (lf 963872580879171642) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 1130517865612050452) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 96764002959392) (lf 3244369) (lf 3244369))) (node (node (lf 14966579355) (lf 8412670155297269645356) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 136347495645256) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642281) (lf 1130525563267301412) (lf 66528037642281) (lf 66528037642281)) (node (lf 12080021515) (lf 8781650092559614853200) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 13221568645) (lf 92369446043676) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 1116991671688314932) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 9150593984532266614870) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1130534361910591562) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 954848890023739420) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 15435874394) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426865737) (lf 1103492968507588616) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326241) (lf 675616916899020812) (lf 3326241) (lf 3326241))) (node (node (lf 118757323341960) (lf 8412670153098246389800) (lf 118757323341960) (lf 118757323341960)) (node (lf 11732417495893935505438) (lf 1116994970223198266) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007331) (lf 1130517865746268182) (lf 15504007331) (lf 15504007331)) (node (lf 3457387) (lf 792724800862027814) (lf 3457387) (lf 3457387))) (node (node (lf 11208532131) (lf 8855473077860397006892) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 1117024657037197384) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929895) (lf 134701315325990) (lf 62129856929895) (lf 62129856929895)) (lf 14362435670))) (node (node (node (lf 9740205152083120300036) (lf 7527082315773431414812) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 58826892337187) (lf 116561118134336) (lf 58826892337187) (lf 58826892337187)) (node (lf 131955422757008) (lf 8456585306) (lf 131955422757008) (lf 131955422757008)) (node (lf 1720444884563640382) (lf 6272523563778688778248) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1543675923) (lf 1026906485403975708) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607889) (lf 15435907174) (lf 132504104607889) (lf 132504104607889)) (node (lf 794715) (lf 1130488178260787212) (lf 794715) (lf 794715)) (node (lf 3178801) (lf 7969849200743446724620) (lf 3178801) (lf 3178801))) (node (node (lf 102815008792731) (lf 1080956278002286632) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581246) (lf 105560230543424) (lf 1581246) (lf 1581246)) (node (lf 108203214782563847118798918) (lf 1130522264061280282) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3449251) (lf 999895881279586352) (lf 3449251) (lf 3449251))) (node (node (lf 88255274378863047984037892) (lf 837768491569725492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852041) (lf 112158642487372) (lf 48933703852041) (lf 48933703852041)) (node (lf 1966319) (lf 1130534359763107882) (lf 1966319) (lf 1966319)) (lf 102263910252602)))) (node (node (node (node (lf 9518817198302440800260) (lf 1117009264881107028) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 8412526040113556504708) (lf 8855355988668131672116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 1008922871206723668) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 1130534361105285182) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 10470015004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 1032264) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775720983) (lf 1117018060370149476) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 7674728314962298044424) (lf 3178765) (lf 3178765))) (node (node (lf 99516339626131) (lf 11274879016) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566751380) (lf 102260621770810) (lf 134152566751380) (lf 134152566751380)) (node (lf 105785658223678075989245982) (lf 1130485979774369812) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178821) (lf 1071939182069088278) (lf 3178821) (lf 3178821))) (node (node (lf 2214846491) (lf 837764097147093036) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 1008922871206674504) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 138004682096672) (lf 62129454243913) (lf 62129454243913)) (node (lf 85771235967004) (lf 8191327254005001420868) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1089541) (lf 136348770959450) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 1008905279020679220) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062962225558880396) (lf 8855473099850629562452) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 1103500669249847366) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 1035913683047874588) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 136353669906516) (lf 7449485359) (lf 7449485359)) (node (lf 9076770979996205891734) (lf 137997836353544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 6124985642184786214924) (lf 3277079) (lf 3277079))) (node (node (lf 152837887811602) (lf 918826688061177896) (lf 152837887811602) (lf 152837887811602)) (node (lf 105015911276699) (lf 102261695660090) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709958062288) (lf 1130534358286712852) (lf 123709958062288) (lf 123709958062288)) (node (lf 3318163) (lf 118754235842592) (lf 3318163) (lf 3318163))) (node (node (lf 999903581552459926) (lf 963864884297777196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630687883331) (lf 123152416637000) (lf 56630687883331) (lf 56630687883331)) (node (lf 108807751488355205353373736) (lf 1130496976098770982) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 12483387450))) (node (node (node (lf 11074183301) (lf 756690505345335324) (lf 11074183301) (lf 11074183301)) (node (lf 7046766601) (lf 105565599039546) (lf 7046766601) (lf 7046766601)) (node (lf 62128917192781) (lf 1117010363788755030) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 138002668781648) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 1035913683048022044) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645491191824) (lf 1032282) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14564384981) (lf 1103500665089097736) (lf 14564384981) (lf 14564384981)) (node (lf 3162407) (lf 855760899175350284) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 1008898681950912552) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 954868679756546112) (lf 106115691405471) (lf 106115691405471)) (node (lf 1603338648727339044) (lf 1130534358420930582) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342703) (lf 999890383721447462) (lf 3342703) (lf 3342703))) (node (node (lf 11476983971) (lf 12080185396) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 8265096220299510841420) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826572574823) (lf 1130500274902138922) (lf 69826572574823) (lf 69826572574823)) (lf 15033171979))) (node (node (node (lf 11342585993) (lf 8412526031313100505116) (lf 11342585993) (lf 11342585993)) (node (lf 90068884478223274941366282) (lf 125357211287616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 9150612004428334268512) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 675614713043927048) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 1116978477548781596) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564830864) (lf 16107044970) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 794709) (lf 1130493675819008012) (lf 794709) (lf 794709)) (node (lf 3309873) (lf 909804097522712588) (lf 3309873) (lf 3309873))) (node (node (lf 837756402579759242) (lf 102266124582956) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4765294659) (lf 9150611986836148224064) (lf 4765294659) (lf 4765294659)) (node (lf 127008828350631) (lf 137999715434528) (lf 127008828350631) (lf 127008828350631)) (node (lf 3416479) (lf 882809987549134910) (lf 3416479) (lf 3416479))) (node (node (lf 125905424130211) (lf 864790090541957172) (lf 125905424130211) (lf 125905424130211)) (node (lf 58829174317131) (lf 9150593979034708475980) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856913489) (lf 1130514568956166192) (lf 62129856913489) (lf 62129856913489)) (lf 105561572507659)))) (node (node (node (node (lf 1335429) (lf 1117010364392734806) (lf 1335429) (lf 1335429)) (node (lf 1324114368224616482) (lf 8265096207105371308084) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 44535388872717) (lf 1080980466318393428) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 1103496271069052996) (lf 2007267) (lf 2007267))) (node (node (lf 112711552966797) (lf 837755298638151708) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 123158993305676) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441748119) (lf 1080990362862747750) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293453) (lf 7969885227341442498568) (lf 3293453) (lf 3293453))) (node (node (lf 14295474325) (lf 11275026472) (lf 14295474325) (lf 14295474325)) (node (lf 8120705077) (lf 1080966172667084858) (lf 8120705077) (lf 8120705077)) (node (lf 15034212510) (lf 1130494775867523092) (lf 15034212510) (lf 15034212510)) (node (lf 3227975) (lf 6272640667264605274138) (lf 3227975) (lf 3227975))) (node (node (lf 2080595991) (lf 7896125292435443646508) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 1080980466318344264) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273269289) (lf 1130507971080994852) (lf 57731273269289) (lf 57731273269289)) (node (lf 11275395112) (lf 7969930297422576746566) (lf 11275395112) (lf 11275395112)))) (node (node (node (lf 4630585349) (lf 1117015860944044043) (lf 4630585349) (lf 4630585349)) (node (lf 2751782921) (lf 98964502954036) (lf 2751782921) (lf 2751782921)) (node (lf 6376005711) (lf 1117009263874359380) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 138001997692998) (lf 2007253) (lf 2007253))) (node (node (lf 1187975) (lf 8412634117704157593628) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348821) (lf 1103475376321282056) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195163) (lf 7231790286609372577804) (lf 3195163) (lf 3195163))) (node (node (lf 14429642899) (lf 1026913080728682536) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998013082) (lf 8855446063959214129210) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101264080) (lf 1130494776001740822) (lf 15101264080) (lf 15101264080)) (node (lf 3424613) (lf 747687705076613156) (lf 3424613) (lf 3424613))) (node (node (lf 10625756967207516225564) (lf 9150548925446248644652) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12027736550504854519879) (lf 1080989262411497544) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16175177957) (lf 1130511269750145062) (lf 16175177957) (lf 16175177957)) (lf 1105992))) (node (node (node (lf 1237127) (lf 6862963500321660567580) (lf 1237127) (lf 1237127)) (node (lf 97318121808009) (lf 12482986042) (lf 97318121808009) (lf 97318121808009)) (node (lf 101553901350691461298487312) (lf 123153758814298) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905708437720) (lf 134705073422430) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 9731940489) (lf 85770363420700) (lf 9731940489) (lf 9731940489)) (node (lf 97318390276241) (lf 131956428636256) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101272277) (lf 134699302060040) (lf 15101272277) (lf 15101272277)) (node (lf 3309863) (lf 936825693675978764) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 1008898682622050344) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819316894) (lf 918839883140268096) (lf 12819316894) (lf 12819316894)) (node (lf 1099004218327990436) (lf 1130494776270176282) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457393) (lf 855777394668585002) (lf 3457393) (lf 3457393))) (node (node (lf 15235113123) (lf 12080332852) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 9150539935839179931724) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076833871) (lf 1103490771766001706) (lf 61030076833871) (lf 61030076833871)) (lf 1138794))) (node (node (node (lf 221195) (lf 105563585773596) (lf 221195) (lf 221195)) (node (lf 94569476931722) (lf 136352327729216) (lf 94569476931722) (lf 94569476931722)) (node (lf 5973385285) (lf 9150621011627589025888) (lf 5973385285) (lf 5973385285)) (node (lf 3260675) (lf 1071931485487104008) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 7084324435803647606824) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 16107159664) (lf 12550840499) (lf 12550840499)) (node (lf 696349) (lf 1130507969470382092) (lf 696349) (lf 696349)) (node (lf 3227961) (lf 675621314945531924) (lf 3227961) (lf 3227961))) (node (node (lf 18143888236565) (lf 116559775957036) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 1116998268758081600) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 138000520839200) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473791) (lf 8781541996272953114686) (lf 3473791) (lf 3473791))) (node (node (lf 125905692598437) (lf 864790091615698996) (lf 125905692598437) (lf 125905692598437)) (node (lf 58829979639883) (lf 9150611993433217990732) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657386792662138960) (lf 1130525564072607792) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 131950455947336))))) (node (node (node (node (node (lf 548869) (lf 112159514902604) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 1008905279020531764) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 963886874530332756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507191877809) (lf 1130511271360757822) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1400971) (lf 10469720092) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 737352) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 9150666047623862812768) (lf 119311307415701) (lf 119311307415701)) (node (lf 3482023) (lf 7453232278088559411208) (lf 3482023) (lf 3482023))) (node (node (lf 7748434236364146507923) (lf 810740296735686696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837768498751226002) (lf 864793389076840506) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 69825498701911) (lf 1130514566540247052) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522875) (lf 7969849205141493235732) (lf 3522875) (lf 3522875))) (node (node (lf 86322065875085) (lf 131952938975276) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 1008918473160097864) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720617126) (lf 138002265882656) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 85770967253020) (lf 1071961172301643838) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 1204363) (lf 126453166162010) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 963869282344288308) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323589) (lf 1008922873220038740) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 1130525565414785092) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980775231620) (lf 864776896402423836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907620) (lf 117661971955796) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609976631495) (lf 1103458883646619656) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293455) (lf 972852293282758664) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670533) (lf 131952670539816) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405189058732654632) (lf 8265096210403906191418) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 6510338081) (lf 1130511268542185492) (lf 6510338081) (lf 6510338081)) (node (lf 3195211) (lf 747687700647411744) (lf 3195211) (lf 3195211))) (node (node (lf 6375858207) (lf 7896161321232462676012) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276964839618) (lf 1117010363385823304) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66527500738601) (lf 1130514568150859812) (lf 66527500738601) (lf 66527500738601)) (node (lf 94567328858156) (lf 8191291228506517274698) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 9463472261) (lf 126452293746699) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 8855464075059188760628) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989319) (lf 117654858448982) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 1130525565817438282) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 954848888949997596) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 14362329174) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882121) (lf 1130511267736879112) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244321) (lf 8191020978444014092300) (lf 3244321) (lf 3244321))) (node (node (lf 14563860617) (lf 8412634124301227360296) (lf 14563860617) (lf 14563860617)) (node (lf 69823350956091) (lf 9150620990736868098106) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 1130511268676403222) (lf 15369789635) (lf 15369789635)) (node (lf 3309929) (lf 972867686445547556) (lf 3309929) (lf 3309929))) (node (node (lf 2617548835) (lf 8855446056262632734764) (lf 2617548835) (lf 2617548835)) (node (lf 126458200121478) (lf 1117019159478976584) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906480301) (lf 1130517866820010022) (lf 15906480301) (lf 15906480301)) (lf 14228185172))) (node (node (node (lf 40134926016521) (lf 774704904928591900) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 12483280954) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 126452293746778) (lf 132506252353681) (lf 132506252353681)) (node (lf 16779215084) (lf 5460866824533992112136) (lf 16779215084) (lf 16779215084))) (node (node (lf 14027202705) (lf 8486529180390187106332) (lf 14027202705) (lf 14027202705)) (node (lf 106114751733905) (lf 131956697071716) (lf 106114751733905) (lf 106114751733905)) (node (lf 6376087579) (lf 1130484879725854732) (lf 6376087579) (lf 6376087579)) (node (lf 3260715) (lf 6272640659568023879692) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897477251082) (lf 8855473075661373751336) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362477601) (lf 963875879414054976) (lf 4362477601) (lf 4362477601)) (node (lf 61029942616103) (lf 1130512368456482842) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375481) (lf 8191327239711350259754) (lf 3375481) (lf 3375481))) (node (node (lf 55528894308389) (lf 131953475846196) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166948361) (lf 112157300310092) (lf 48933166948361) (lf 48933166948361)) (node (lf 16108085478) (lf 1130525563669954602) (lf 16108085478) (lf 16108085478)) (lf 1138814)))) (node (node (node (node (lf 286739) (lf 116557561413716) (lf 286739) (lf 286739)) (node (lf 8412526040113757855906) (lf 1116991671688036404) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 112163810721930) (lf 8855401042256591503444) (lf 112163810721930) (lf 112163810721930)) (node (lf 1085498367919390896) (lf 1130522266477199422) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 42334217805837) (lf 10469851164) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 868424) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1098997070629994644) (lf 9150621013826612281444) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3260681) (lf 792708308187611144) (lf 3260681) (lf 3260681))) (node (node (lf 10537312403) (lf 9150395800859894513704) (lf 10537312403) (lf 10537312403)) (node (lf 1387137825643986964) (lf 8855301948771138011194) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105784551419033653416149022) (lf 134699570495500) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309887) (lf 6125012669280108625942) (lf 3309887) (lf 3309887))) (node (node (lf 86321998758028) (lf 837764093523214380) (lf 86321998758028) (lf 86321998758028)) (node (lf 46734412161093) (lf 1117004865827602504) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498697) (lf 138003608223776) (lf 57731273498697) (lf 57731273498697)) (node (lf 85771235835932) (lf 909834883848290372) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 1597587) (lf 131950724382810) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 8855401024664405458996) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062963875027697860) (lf 9150611997831264501844) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056371) (lf 1130514570432561222) (lf 2056371) (lf 2056371))) (node (node (lf 385035) (lf 85767947354140) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 126458065109076) (lf 3288719403) (lf 3288719403)) (node (lf 9076798002144061571270) (lf 1130485978969063432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227925) (lf 5682263784414951669772) (lf 3227925) (lf 3227925))) (node (node (lf 1237015) (lf 7822257249148155150376) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629402) (lf 8265105217603160948794) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510223393) (lf 1130525562193559572) (lf 6510223393) (lf 6510223393)) (node (lf 3293521) (lf 107759119400992) (lf 3293521) (lf 3293521))) (node (node (lf 12819095703) (lf 8855392013067104190508) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276964839556) (lf 8456454216) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129453998121) (lf 134701181108260) (lf 62129453998121) (lf 62129453998121)) (node (lf 963869285364187188) (lf 999917871512141912) (lf 963869285364187188) (lf 963869285364187188)))) (node (node (node (lf 10000375941) (lf 756690504137375772) (lf 10000375941) (lf 10000375941)) (node (lf 3288670217) (lf 98964503085108) (lf 3288670217) (lf 3288670217)) (node (lf 53331750412361) (lf 1008923972731666518) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130775) (lf 1130522267685158992) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957261) (lf 9150539909450900865052) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446953) (lf 868442) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769417) (lf 1130514566271811592) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195173) (lf 6125012663782550487052) (lf 3195173) (lf 3195173))) (node (node (lf 14496743572) (lf 954855487093506088) (lf 14496743572) (lf 14496743572)) (node (lf 96114251527134608856825886) (lf 102263037968442) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1876069) (lf 1130525562327777302) (lf 1876069) (lf 1876069)) (node (lf 3162479) (lf 909818391173873702) (lf 3162479) (lf 3162479))) (node (node (lf 11476967587) (lf 1080958476085968940) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 131949851967560) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826572574827) (lf 137999850209318) (lf 69826572574827) (lf 69826572574827)) (lf 737291))) (node (node (node (lf 1188989886728839172) (lf 7822230220953321111580) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 58827831877675) (lf 117660629778496) (lf 58827831877675) (lf 58827831877675)) (node (lf 131956429430928) (lf 131949851967578) (lf 131956429430928) (lf 131956429430928)) (node (lf 1720444884563509310) (lf 7453115184498247565320) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1812111379) (lf 1035913683316555804) (lf 1812111379) (lf 1812111379)) (node (lf 864788446778294416) (lf 131956831289446) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 745557) (lf 134699569905676) (lf 745557) (lf 745557)) (node (lf 3211569) (lf 7674728317161321299980) (lf 3211569) (lf 3211569))) (node (node (lf 102815008776339) (lf 7822230229749414133804) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953567408) (lf 1080969471202115648) (lf 12953567408) (lf 12953567408)) (node (lf 108203214782563847118798886) (lf 1130525562596212762) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473785) (lf 7305793463174249873470) (lf 3473785) (lf 3473785))) (node (node (lf 88255274414891845003001860) (lf 864790089333997620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874249) (lf 8412724216084984234060) (lf 57729796874249) (lf 57729796874249)) (node (lf 16108085478) (lf 1130507971886301232) (lf 16108085478) (lf 16108085478)) (lf 1008908580441292858)))) (node (node (node (node (lf 1106053) (lf 1117009265149542484) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 9150503893848021368884) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436448843) (lf 1026937269984641108) (lf 5436448843) (lf 5436448843)) (node (lf 1666396739890462770) (lf 1103490773510832196) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 95118293082253) (lf 7084387479601361141788) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 116561923440716) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 1080990361923174502) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 7969876220142187741192) (lf 3195149) (lf 3195149))) (node (node (lf 117108525670547) (lf 112161460944936) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098977826827436180) (lf 1026922976333332538) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025162911) (lf 1130488178797658132) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195205) (lf 747682203089240090) (lf 3195205) (lf 3195205))) (node (node (lf 2214846487) (lf 864785691287486508) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 1026937269984591944) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243881) (lf 1130494776941264932) (lf 62129454243881) (lf 62129454243881)) (node (lf 1116978478555529244) (lf 972885278631592004) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 872488965) (lf 9060728922) (lf 872488965) (lf 872488965)) (node (lf 3288670247) (lf 98963160776756) (lf 3288670247) (lf 3288670247)) (node (lf 1062963875027648652) (lf 9150621005030519259220) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9224480056518695862450) (lf 1130522267014070342) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647215) (lf 1080949679992668188) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 14228111444) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061472918) (lf 1103472077786349576) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293463) (lf 6272559594774731063308) (lf 3293463) (lf 3293463))) (node (node (lf 152837887868951) (lf 954855485617012776) (lf 152837887868951) (lf 152837887868951)) (node (lf 105015911211163) (lf 1080966172667232314) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101313240) (lf 1130488178931875862) (lf 15101313240) (lf 15101313240)) (node (lf 3342687) (lf 130849266532384) (lf 3342687) (lf 3342687))) (node (node (lf 53330676293661) (lf 8265105209906579554348) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027664488512367419458) (lf 1080987063388209224) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 61030076604459) (lf 1130500274633703462) (lf 61030076604459) (lf 61030076604459)) (lf 12886007872))) (node (node (node (lf 13221666949) (lf 8264898035527627112476) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824421) (lf 12482838586) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192777) (lf 123152416637018) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121032793) (lf 1130534362313244752) (lf 8121032793) (lf 8121032793))) (node (node (lf 3288604689) (lf 85769021243420) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491159056) (lf 125359358771296) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136904298930391) (lf 1130522262853320712) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211559) (lf 882782497342226444) (lf 3211559) (lf 3211559))) (node (node (lf 50029859676187) (lf 1026913080728829992) (lf 50029859676187) (lf 50029859676187)) (node (lf 12886466746) (lf 105559156654144) (lf 12886466746) (lf 12886466746)) (node (lf 1603338648727093284) (lf 134700509429786) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375473) (lf 1071947978162110502) (lf 3375473) (lf 3375473))) (node (node (lf 12013854883) (lf 112162266251316) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 8412670172889455689804) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574799) (lf 1130507971483648042) (lf 69826572574799) (lf 69826572574799)) (lf 15033524320))) (node (node (node (lf 756683911430455428) (lf 8486313007608072929308) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267570048622602) (lf 126456722931776) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 1026943868799320160) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 693629111553441800) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 85770363551772) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 16643981418) (lf 1466419) (lf 1466419)) (node (lf 794701) (lf 1130494775330652172) (lf 794701) (lf 794701)) (node (lf 3326257) (lf 936825695286984716) (lf 3326257) (lf 3326257))) (node (node (lf 837755303000948874) (lf 105564659515436) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5033730115) (lf 1035933474525855808) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 137999849668640) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359103) (lf 8781532989073698357310) (lf 3359103) (lf 3359103))) (node (node (lf 125905692565667) (lf 8265006135112823734324) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 1008918475173527628) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856913457) (lf 1130517867491098672) (lf 62129856913457) (lf 62129856913457)) (lf 116557292929096)))) (node (node (node (node (lf 1597573) (lf 1117010364661170262) (lf 1597573) (lf 1597573)) (node (lf 1324114368627277863) (lf 954862084163272756) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 114912724082885) (lf 1117009263874228308) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 1130517868833275972) (lf 2007251) (lf 2007251))) (node (node (lf 6346382602072256233604) (lf 837755299711893532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 126457528238156) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610110881991) (lf 1117019159881777254) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162383) (lf 891787499989942280) (lf 3162383) (lf 3162383))) (node (node (lf 12147925125) (lf 123156577386536) (lf 12147925125) (lf 12147925125)) (node (lf 8120606761) (lf 102263037689914) (lf 8120606761) (lf 8120606761)) (node (lf 123160269340830) (lf 1130496974890811412) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260743) (lf 7969849208440028119066) (lf 3260743) (lf 3260743))) (node (node (lf 4228112411) (lf 918828888023990316) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 1117009263874179144) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642341) (lf 1103489671851704356) (lf 66528037642341) (lf 66528037642341)) (node (lf 11274616843) (lf 936857581124190278) (lf 11274616843) (lf 11274616843)))) (node (node (node (lf 1409392645) (lf 1117015862219309152) (lf 1409392645) (lf 1409392645)) (node (lf 7046766631) (lf 1008905279691817012) (lf 7046766631) (lf 7046766631)) (node (lf 7449747535) (lf 116556689129556) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 1103512763877933126) (lf 2007221) (lf 2007221))) (node (node (lf 1302673) (lf 8486421093999130017820) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603593) (lf 1130496974085505032) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 7305577262904345001996) (lf 3244315) (lf 3244315))) (node (node (lf 14429708439) (lf 1035920280117641256) (lf 14429708439) (lf 14429708439)) (node (lf 1126002723126591642) (lf 1008908579568877626) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6913040483) (lf 1130496975025029142) (lf 6913040483) (lf 6913040483)) (node (lf 3359079) (lf 765702103586127908) (lf 3359079) (lf 3359079))) (node (node (lf 87046201075363972919820304) (lf 1008900880974168108) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027736550504854511682) (lf 1117018059967332424) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175177933) (lf 1103490771497566246) (lf 16175177933) (lf 16175177933)) (lf 589835))) (node (node (node (lf 1368199) (lf 774704902646890524) (lf 1368199) (lf 1368199)) (node (lf 96768366002340) (lf 125356808634426) (lf 96768366002340) (lf 96768366002340)) (node (lf 101553901350691461298454544) (lf 125351439925338) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712106200) (lf 138003608305758) (lf 16712106200) (lf 16712106200))) (node (node (lf 11879456909) (lf 8412724189696705167388) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833321) (lf 136354475212896) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711885013) (lf 137997836943368) (lf 16711885013) (lf 16711885013)) (node (lf 3326247) (lf 76972793528332) (lf 3326247) (lf 3326247))) (node (node (lf 50031738740763) (lf 9150593959243499175976) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 7896161332227578953792) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 1130496975293464602) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3482023) (lf 8781505956480817807402) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 123157382692916) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 963882476483821644) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324303) (lf 1130512369530224682) (lf 69826438324303) (lf 69826438324303)) (lf 16107266160))) (node (node (node (lf 352267) (lf 10469572636) (lf 352267) (lf 352267)) (node (lf 102266125508746) (lf 12885934144) (lf 102266125508746) (lf 102266125508746)) (node (lf 5973385237) (lf 1035951068054077536) (lf 5973385237) (lf 5973385237)) (node (lf 3285391) (lf 6125057697579801018376) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 7822194198753371848744) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 16644030584) (lf 12148170915) (lf 12148170915)) (node (lf 630813) (lf 1103489670241091596) (lf 630813) (lf 630813)) (node (lf 3277113) (lf 7010456383720266088468) (lf 3277113) (lf 3277113))) (node (node (lf 18143888236557) (lf 11543461932) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 105561572851776) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846534) (lf 138001460477984) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539327) (lf 909831585313407038) (lf 3539327) (lf 3539327))) (node (node (lf 99517145063557) (lf 8855301945472603127860) (lf 99517145063557) (lf 99517145063557)) (node (lf 58829979607107) (lf 1026932873683042380) (lf 58829979607107) (lf 58829979607107)) (node (lf 1657386792662138928) (lf 134701986414640) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 136348770959432))))))
set_option maxRecDepth 524288 in
private def p37171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85c02f8677010619fc33082e106ae0d7416d81b3035608947308d730062104472684eb123941be1af81b885c3415410b805f1b6619dc170822d049241dc6714217a0aa36cc6e98231042e41ba850cfeb05a141be6e9866120de380c850835d0cfe19dc14b8ded056e01fc0d98e61207a02e4351867b0db24132850c67f0cee41bc7018d9505c219840688ce300b6011c1ab82db00ed41be82a8dd30cee020c33f82850cc6198416182a7050600b48368d7300fa428483780d71b294286330867701060a0c01182e1207a03140d98e60a0df0ac433090a0a0ab19dc33f82850cc20a6c14e8ded1c0601fc157906f032606cc7308d95207a035c82a8dd3046e4286824909f86be0d5a82ad06f032619dc33f829b1bda01fc14e8e03055e06cc730903d1b2a035c05c869f0ce61bb40618285039a4154168909d845a089282acd950cee19fc14e9054a13706740985099807201a284bc25900ed424e1b382d0a1031dc436a506f8cee19fc14e90518cc240b233bc6770182416a33bcd130cfe424c6ca80cb00f6198c33b8ded0556420482d80c3036606bc0d58e611aaa35cc0bf903d20a241bc05c82b71ba6425612b8224a1030b8401180c51a2619fc6ca802d20da35cc0bf86771bda198c15581cd1ba60adc01880cb20a201ec0d981af082239846aa8e4d207a03c427590808d771dcc35e46779a2619fc8498d950196414403d82850cc20a541418db3005a00c4020906d1ae605fc04886950ce61aec33b8359036606bc2088e611aaa393407884eb02c919de8368db30cfe0a141af8d1300823654065905100f635cc0bf80910d2e19dc36281b8a127198c848c66105520ab4847c08721154236156908b839e0a0a170c67f0cc202fc1ac82e106e142262fd8e649fbb104c7f88425084639047168e5708760dd41e590851cc21474290852309223f72843c7710e31421621d81a101721a7c35186730cf61cac38e84590a060eda841c7730d4142060b287298d7a19dc35080b88cff19fc8338ded00fe3654828905b017e03040d981af035639846aa8d73207a410407890810196034406c8d1319c6395c02380a30826108c2148e4d1c5a13ac1bb816508021b043a88728a10303c403f866120de02e4134826b169e058c59a86bb0a0a41fe33986c3037541be078906ea0fb01fc157836701ae41ee0dc80b9208a1b0a83cc143031541de0238076a0eb1984839c08502e94106820817f0106344a838c0f1017241be34f86a10d4619cc33b867b0d861af435981bb02ca140c099506d83564072835c21920d31ad43a886da90c304c403487a78d621dc4344467f90c2416c3d3821720ce37b43168623017e06cc0d781ab1cc235546b980f10cfe39347f88e41097212644da47618ef21d82430c8611315419e3309065810e09fa831c0d91cad4186211840ca0bf0224208486190c2416a4dbc6830db921863168623017e03040d981af035639846b98d950a12141427590411c9a3fc420684b910c226dc0c684230a711d263ba8748a0bb06bc82dc66106b9416636e905781721a0c353505586ce380a825c6612095414e330827e842f41446ca420f841e007410b5051832619840ca81971ae63554827c085209541360e58218a09703f40bc504985a2411e05c86ed208b1dc434f504381b60b4437686730d3e02e421c843b207519fe6b98d95208240f403e866109d627044c8827110c605940c6818b0d7a1b0402780a30cee19fc20986a10e52100405c837701b238b42148e56a08305ec0be817f1a6a344c81fc04f013d40f62238443207739047f88e4ca0731984061835ca06f198481ac0bf06b940ce02f9031839a08923aec6230c36196a343c6870eb940be3308077017e038c816c37106b140ae0268076a05319043368fc19f821962813c01f00620832812c04d1fa1408e06e8076a0431134217501f84023fba80ec661203702140bc501983ae076431b501789be401a80ac63d0ccd404e320866e8df31dd437c41d183a200ca808c64f0c72136c32e500f823618e417e8314a01b04740c5500b8c7a11cc26a811d0915402631e82fd02460c52803c6390cb9401631c864d0cb5400e330833b067a0c0c13e500185da03127ffc62b0c3a199a7fec5c3073e10ba38ac397002a1c543b886709ff719ac2fe87770ef21d5a7fcc01b005e0ea27fbc33f1feb021c0e7827c9fe712b425381069fe302241c184109fdf18fc1894bfb97f63fbc2c5859f18053fbe602858d18012fee5fe8bfb0b262fe27f6c2d31fd71b543b886ec867f198419f47098ee21c227f4c71f1fcf1d4435a4fe585fa0c4a0e8c1d103a618da7f1c0610785117621c845c9fc300bc1bf8381025a0c4431b465f8c72197a7efc05b01c6097403b4fdd876e11647edc719096f1dc439544b1896e189c2584fd988de02fc28e4fd7999e13ac66d4fd58c7e08042b0440b81120df42054fd380c20dec1e24fd180b63f3e07280769f9b016c1e2440b883e102a7e5c47908f618d430f83131f93082c0fc803284f7075413d4fc78ed21cee3ba873a9f8b171c3334fc38af63eda7e0c7671f7f1de43bb4fbd88ea11dc0194fbb8ba2174c05c4fb98596180a7dbc1d504553ed67da8a85099e2aea7dac4c5098e2a227d9cfb30642247c262891a9f6729bc2628a7296d32da45b984c316b53ec6229845717e9) (ReplayFast.packedGroup 6 0x158c2ea85e9042d27468be866113a20b6c1ab518195f20d1c53c517d86da45f416f8984a2fb29e4355917d068e2be28bec6230c3626148be81fd0cb6384c5728af70b3e2bd28bec61b0c5e188c18989e5063a2bdc32e84df09c245ee558912389ea2b6a82ec5ed0b0109a613486ab8cc2298a286c36116190bee33081ab205909a68bd917104d231b427784f3187e403447b4269850a45ec8338d5f04d242ac81c86ab05f61c1c389877f22fa0a1c1458d6119da020c06f8d5920ba34dc89191810e6a1b748268d5d04b632c4068803b214a01a434480c50ee206cc3588d6f0a1a04da8c0cd591a6e448c06f80830cc21adc365913b026e013c04f817b22fe427c0de517f8c92141c337517d850a45ec8338d5f04d242ac3308d5b22fa06bc1ae517d8cc20d7469b8193036635bc6ac8acf0a12142c09b86b50ea21a9436d80b9209a03446ae8259196145ee3558d632096350c14290531bae09a48bd8db9209a1b7439a86b7159e2be48be901d032606b47088509026d45f63558d632096350c14290531bae09a48bd8db9209a1b7439a86b715f20bec38387130efe03ac0988135034a1924337517ba2f637bc1b58a7906ce35fa8bdc61b0c5e18ac33182571b3a0c4c2ad89e503d22b928bcce0b088a3852829c08520a545de0d5835c8e03071414042fb8d560bea356c3e9007a01b2355c34315f20d1c198c36d14f10bee197833105f60be413486ad0d5645c43808cb0a2eb0a1c6ad47019ab2416c0c981af1a6e04c435886b50ee21d4437d86db064641341b38d5d04b63582355c2851ac6330c3808cfd2096350c6bf81972296348c09886b10d6a1dc43a886ab0db645d482680431b7209646ce470185160a246ce825d1bdd1ab63808d631afe0344356504b8352412a356d173050a01a4344868b0ee21dcc36a86ad209a36e48ba8cfd05160a246ce82571bdd45d604286612296348c086817b02ea05dc05f801b013d452e0428661229545ce0428661006e00e467e8d23229703dc0c381768e0301fc33091710e020d640c981af036634dc6b78d5901a204c435886b50ee21d4434486a50172111c221843d229635a2380c35f06e2356406883230e021bfc39a87510d221b6c034904d0076357412b8d5aa2e306ac82d516f8852028a3bbc7790eee404a8b6cd5f0b6e35a28b5c2371b853f5e7eb8cb0a2d3184c2f65167858619fa8b2c62b0c46458e2c285f0a2c30abc1588db4a2bf19841ab515d997e37ac6ef83dd00e144c622384432261456e1228d96a2b3037443b515781ee41b281fc0bf018240fa8aad15522ae339c0be8ceca2af06140bf8d16a2ab34646ac818319e1454e06b8cf0a2a3361c0cb8d4aa247448c69b81951a71453e0c98d79032a065c6af904b1a7d44ee09880f101da345a841c0b921061b8a370c7710dc1448689d912119f145362248445087e016c8928d07008e408a8a5d0df224945266f08ff11bbd451e20691250826451601b8092a287072c2b58220a283413410f856b1bbd44fe3b286d8a27b08bc11c8cb8a2770a341448d98a2731b1c89bc7650d1943966678ff11995426611c909880f3198403c807d00fe35746da81ab21c9449e8938661026612441ab835f0382148c28c8dcb0932140c2838dc118da3fc489ac5b71b8544ce22284492263370c7f88dc0a25f02e485f8138a24f03ac0789126a25b124424c85211b9544ae06d80b88e071de4381512986fa10da893d06d1ab944960448ff1081a34142118e3296f3035c0698cb496ef2ddc5bc85d516fd448e0cb819d1ab144861438cf4a23f2be457a85d515d944766e1856b1c5d446e3b98696a233411c16951179b8215946e751158ad6159c71e51139aba35a42b58ff11acd444606b8d76a21f3efc39c47618c2e1d8439c510d8baa1734636510b81c24426028809ea20f41e443b46d780fe072c87982750dae1dcc37150bda17a1b62882c5cf18cd440e0ca817f0172024c473c69f0ee21a5243bc083008e027a432c86510ee07a447351018cc22d242e78b42a1ff011c024818e8d0b11142248e2e8d071c8c05c86850d5119ce36a86dd0ce61a0c3448721216143f635180b88cf702e434f86a30ce619ec344871d216342c403650fb81720ee435190f98eca1c7287bc29b04fd43d60e28282a1e7072c10d50f181b235f2830c08320c143be8768218a17342e436d50ed8db603c485c50eb84de2d12874c37909320efa873c56b0771439680e90e3805a0a0a870c4ad0a41437e01b8068a1bb18ac3118580a1b7111422490d99bea3fc46f950d78b6e0de42758406a097021482550d59fe238e2869c0eb01e241b46af50d19ace3fc46b450cf80d2000c09850b5a16a02e2866c04b00ed432e34b90c98ee61bba863c6b30261431685f80b8a17742ec05c50c38eca1aca5bccb8116f6176c5bc50c181ae0d9c82450bf8d6642f63b286a2a1771a9485ccfe7026142de127825119bd42d635382d521671a0c37a50b1800e0ee2857c62b0c4615fc11350ad8b6e352a855c07d00fe357a854c30d064604c437d90a78ee21ac268dc08302f605f404f804f1a35429601d80d1214701a405c9045a08a1a2233fc6610cfd1b063a886c0a0ab198405f902c9b43368465c83d11b4919fe1b883568cef198485142e18cc6198433f86770106415410b82e1054e428e0ea828285c3)) (q (ReplayFast.packedGroup 6 0x1f9469c8d431a9e034415e91b7238246ec19880b919d21a7c35086a3006e1dc43b987650d2a19d436c90f5046634ec8ca8d3f03960fe411081770ac605ec2f880911aaa09bc3348a66a1eb0304330904d043243d469f51c1a09606ac3f28d43057a34e4068815505f20dbc6a0823906ca1ee482247e580c61f948e091d381a22de46be51c18fca06ac0aa82f9035a064c8e08239046637bc6fe8d7d211e46cc3a886b50d9247348e891b4a383064c8e091bf857a21828d4c0c10cc2413410c90f51af1218686787350dba0864007800510c11f960d68193018219848df91c1057a46a43f290cf0e6a1b748268219239743d46f350cf8d221adc86751a9a37e470415e819301a20324678914b234234646bc80ed217241323f2d1bf23820af40c987e50ea21a9436d8219043e002c8d44fbb889640f23f2d1bf23820af40aa82f90326472c8e691d312561f948ea82df0bda2bf46ca85cd1f7642f685e821ea3ab19845339053131609bc6bc51d3835a19a42828d950bda181c6c98d890a720fbc54451cb8d921ad48df91c115aa24748e8866914e246d417485ed1b2947060d581ad0326030433091731afe384406880690d121a3434787710eca1d4435886c7239a04c409b8ad501d6141c8e551bf8356090470991bf046609048e0815505f206b40c991c923661d448e881ad1b26473472f51d18cc22b541a38a5ca39f361c7f88d84a39b1b2435a819301821984098813701d6140c8e5c17702f606ea8dfc233048247048df91c99b62471e8ca8deaa38b1d4438651c39af246546ba51c181a2364a8dfc15505f206b40c991b30ea21ad43648d93236b064c0608661026206e407591b4a37b09047095045a09634e40d58d4306ca06b46a791b70326198405c90490d3e0a143b890530dda34fc16b826f0be641145894d159a9a1c1c6aa43f9a09634e4060802f01d603dc20880151a2a352c1fc818501250cc682581ad1a9e46dc0d58d43057a34e40688193237602e434f87710d861a248a58d15007201a411682331a760cc451651bb80fe01ec69f91b9a34233a28dbc443088e352c7f88d48a36b05ec0bb506f888602e2198c17b2096064c69d8d3920de0cc28d9c2b7039601fc35286db017208842b185dd0be240f473051b181e2067403f832b235f058c8d6d01321861afa8d5c9d11619423e3308d9b211e3752387c70b0e1e1d9439a86d90d4e08848d4c0b90ac6112c2f8903ca34f469c6b95195839e46528d3c32b1bd946962088df4a347073c15447238d520ef43888722a343020c330829704fd239e47380b8896f02e422f84b70d3d467e0688d76a33b03bc0768d5d209634f289dc661227604c404280eb02ed466e6ea832b1bdd46660438676a32f037c17751958cc2021c14a8280a32744e40dc51918c56188c82e518f8656058a8c5c0c92315463605f82eea31702440359109a26e1a62809c0f1026135b61958272909319844244d1780fe09ca3bfc77f017105d6042866105de02fc06f817516fb407407b81908e0b1dd43824b6381a2065c527c1b90262282e86186c6909306ac1ac42fb9092358417d82511ae121264248d1705f608b4505805b0092038c03b4a0b9962282c6b84a4d9ab6287e06f829d05dd282e12a82fa9093042417d8a0b06360c7c50f818b10920dc45be88a909be042c5b1484982120bec505831f143e062c1868d5b1092136c27085191ade28b48aa88f711ae14144704a2d810628b2424c18b109223d48aa8a2d81be0a748844a1f8212186c311862d0916197461e810b031623d2505c1090c5e186c18a862d23162934516848b1ada287c2668a0a945b0bec8c58a4d064227f45278a37145a12ec320836d14160d0c2d88fc1202528b62828509147e1364516518b946e293c30d86230cba136c2708a2d0a3214246b751878c3618bc18a46e98dd200548c2c7350d01411682581ad0bda353c3348d54938b411403547db8036011c0c881768eff1d4435242f985f227444e0871386860db2383c6070bd90be633082f914c50cc605f918505dd0be619887db05f608b430d862f0c46198431682f913ca0c4c18a91572062357411e8cb106ba05240a181b31ada12cc69b8d6f092a2b0217cc2fb05f20cbc38387130efe0c7c57b8af90c36188c32e84db09c22b048bf8ada866327141985185853a06424e2c2fb0cc20d7c1ab861b0c460c8457b8af9159e197426d84e1158214642848e108ed71db43b547a98d4e02e236bcd632096350a286c4d90a6d0bee49282698cc209a44dd82fb0f52143482589c51bde350c6bf8197230a06b470886d71bae0a0c33b80311b7210441588e0b0102110c86046d781ae01fc15791871c2a17b42f885f30ac6446436b84471b7215ec70451878896461a8c2d04b138a350c6bf81971bde1ea4330817902ea00b4010802f01ee06448c18dd7230a38548c38445231310447055187855e01fc86051858cc603142f680e10c25460e3308282a2fb0a0c6eb49c5938a27461af86612302298a4e2c36b138319848c08b0c8a1b26ec17d836b0a191ea6331808701060aa43d4450d9376358417d8d630cc2143417d91811ac50bee4dd82fb22ce35824ddc26922fa45c413489d122fa19841ab835d05b60ba40d781b31382419c4e78d6f1abe142428291831376271412d84d902a1460e6ae82b70dae) (q (ReplayFast.packedGroup 6 0xb146db8a2d05de33dc1428a4d806e2932863c62b0c4644cc8988dd31b9617c40d98db923a227441fe8dc31fe216122eec0d104d6064c62785dd0d2f358434b8d5b232a357c15b8861048235c234bc0d104d6064c11981c710c2433c15f87351ae61b7486345dd8326313c34b80d100fa404c35886b50ee21d4434486a50db6177467d8997006e08cc0344c4f81a208e415888608bbb064c80986b50ea21b6c35887710d1203442ee8c4f10c201a415f80050076287c863c21d1b43158c2f84c4f846609048e44a4d82fe024250fcded232a36ca2eec19320261ad43a886e70db61a9403e80d1017e072c15b80b910c20884116856305de17c4142827504e646cc2ee832b0366385234bc0d103261a5c03e90130d621ad43b887510d121a9436d8819045a08e41198241132e287c6d849978326423c0e582b70172088486d856307f317c4701433186be09ac0c683310d2e01f4135818d03261a5c80986b10ee21a2435a87510db620641198239045a1acc3b286bf01e205ec1fc816502c613ac4cb908f1bfa099c0d9919a932f468450f8dad1b3206cc8d88d9c903303440c9886100d20ac415b82bf000a00ec847821d2342158c2f88dec8d2f034413581930d2e218415882b71ac246846af469784d608b411c823310310fe60bd80d104d6064c1fc87510d6a1b248098137037635a424885231fe214646b384991add0fe6135818d02f603440c9868f0d2e01a41168239046620641fc80f1235d20665268d608d2f1b6c352826b031a03440c980c10cc200f434b8ff1081a4184212809d1c32387c13f843b1bb60adc05c4697807600146d38819045a08e434b481981a2064c430821d057a0afc2b18e0b0be2085a1fcc26b031a018c034806b045a08e411983f91b4e1a5e50f8df487f303043308ff1081a10946d0809d143e09fc33f919a866309ac0c6817b01a2064c0608d5d00fa03c480986b10d6a1acc3b887510eca1a2435286bf02c605941988dc31fe2103483084251b82371c6de83d7068b00f4035433180fa064c2758dcb036636e44e8834507fa02e2135c193018219840d581ad06620fe4135919f1b72372c6bb91e523c236d48298283050a00b40188177082205ec6e180810d2e0d948e88db7239a46843a88cf70d36024234bd1e5233e06e45b186c9233a1d4468e869b2296024467b426b87f206b40d5904b0182198c8cc918b0d2e09ac221844b087a111c81e91490be217b42bd8e3d1b0a38247198e2f0c0e10348929061083e0dbc1548df31c320d9414483e9132d1a5e311862d00fe01ec0408d7919f237848a48ff120c2126425c85391bc614b440c426ba31646641fc81ad0356412c0c9826b1bae35e40688c4f01721a8c34b87650006431a627d1991af2188c330862d05820acc6f68dd50be217b4303857b0a72378c25c8ddf0a5a12646278349165d1a5e1fc91991af203440d58dd72316064c05f80c10cc21a7c35187710eca1a5434486c30d6601a409891b5045a03ac1af836502ee37540bd82ef23de0a14048426b8d2e0fe40d5819304d6000c8b9813105724312135c69723160fe40d5819301860304330826b02ee00b401780eb082204c435886b50ee21d4434486a50e3e01a405c822d05720aec1138e0b1c2a158c2bd90e91c111a5e03180d116f203248ee8d7c84d7018c13591d3035609ac8f8817b23160fe40aa82f9032602e434f86a30d4a47bc3b887650ea21a5c36186b30e1a0a2413781371afa37bc0dd850706a547c615c82af1bdd09ae0bd918b07f2055417c81ad0356412c0c986230cc218b413591dd23de02e415c82bb04e235fc70a85f10bda181c2bd85391c1a12e4704852d09322cba8f7c3f903261a7c35186a50ee21d943a886c30d6604c409b80ed23da47340dd850715a947b6678914b1a3147760aa82f901a203546c48cf120c247746c3426b82f6055417c81ab0326032434b828504d602e434f87710d1201a4116836d02e91a5e064918b07f206ac0c980c301221a6434b87650ee61acc35081370172124424c82b90576382470a857b078d462e8cc83f9035a06ac0c98e111b1e379c068807f0572462c05c869f0d461dc43b286c30d660d8c8da518ba33206b46f3807f018219848f58e471fe2104471c802f06fa10ec22481771c4e3944730817b007a0f4483085ed1a1a181c8c582891bf947ae22084451c7239848f4c57b0be1479e2db8e46a3c30cc48f29131035636e48cf815505f2064c03f82b901721a7c35187710eca1a2438e91e11b8616dc6e985ed1b9e01a4035825307de36dc3038dc6a3cb00dc01c8cf7229634728f1c03d07d201aa8f0c33122620fe40608ff1082237041b9837d09320edc1e88dbca3bf0b046f651dd8b6e1c1c6ca51dba332198c2f9860d0af6377c6f98d851c120ae406991d986ca0b5a8ebc11b0321475606080631b4e3fc42088da506e60df424c8da1076d42c62bd8da5049a38f21fcc33102aa0be40d681ab2096064c69e8d391a86353c8cc80d1236e34fc03f82b901721a7c35187710eca1a2438e91d51a9616dc6aa83f92161475606180c11fe210446a4803106e60df41158d470ac647061e883b8a377158c11350b18be215ec2b18d491aa60f7485847e58a5a117a1fcc22d20960cc469e80c3206234ec1268d528663055417c81ad0356412c0c980c10cc2) (ReplayFast.packedGroup 6 0x34140bf91469b7b01f46de8cf7007a05fc049406580fa15ac87983b900ca0f448818d00a1cf35dc6c28d8320b315ac8e04b4981821a5c0d7844b032601f405c86a10ee61af4393818108220dcc7f886a30eca1c745a48d771b1236141eb90e696930b1434b8539018206bc225819300fa02e435087730d7a1c9c35287510e1a060420684131fe21a7c3b8872b0d2a198482c866906560d3c5a48b3f036e14b48a3856b1b8d41667068e090a5a0f5c22c418180fa112c0c987631a2a382c27585b70301345633086690656139c59d47638cc21d8c6bf49978b6e2cd24aac697035e0b14135866101a2034c06480d51ab235fc6c78d951afa33c46c491a120c235e43b1cd87065616dc2758b348d2f0b1403c826b032603043308d371a7a353c03e8697236e1d8c69f82830062073c69d823312aa355415f899712ba034c06491b91a81265e06185630ad60f146a4495580f209ac69b82c51a9e030433087631a7e0a0c01884111a9613ac69e81cf1a7608cc13f91b70d2e01f40c985f10bda158c4cb895d0562350430382df1a72353429c852d12a9257682c821a8ec701e41628d4f236e34f434b826b1a6e01f40c982b712ba35542f885ed0ac61d8c10d86dd0e6a1a9c05c899781a603546a086071a99257603c8d3d056e0b146a791b704d634dc03e819312ba352c27585b71a72034405c86a10ee61af43938181880e00440c0816492bb1a5c0608ff1082235241b9837d0ad6351c1e883b90e421cd436e823d04350b1603c81b11a7a0b143b1c2411aa50b1603c81b10366350c69c836305891c2e21c80b88d2f030433081c503960a0c69f42c580f206c40d98d4304d634dc69e8d3901a201f415e81930182198487a86dd0daa1b6439a87710eca1a9c376870b01720d341958d3f050609fc018828508220b446a58d41088a10e468a4079832601e4162876312ba0af411e899723c2032434b91a919e21b648d087651af21c2c8e451e1847a0af40c98860a3bb111422491ce8d2f265c1a1836f0d2d474e142827e9fd717c42f685630be63fac10f499784d635624aec2c5047a09ac4ae8d63132e0b128e6c5b71bad2dde15f80d301721a7c35187710eca1bb436c82d7043617cc2e6856316ed449e15885f10bda158c2f9821b1fd73fac16b495d80f20b1411e915f12ba0ac415b82bf1afa35e46ca906705c617b24aec26b12ba3562877c2831af11d8e03c826b0ec63562499c1b31afd1d8e162823d12660d7c162915f132d185e3ba87630c2d265e8be819321de0304331866105620adc15f8def1bae3854141827f234217b40188cfd0c0e0b7c2088e0d0866382c20c891692bb064c87691a892670d7c162807904d61a5c6ac49118cc224ac1a389108d37090472f469780fa0af40c980bf20261ad43a886db0dce46a41168239046635f48e182ef03960cac2eec28504e50b166bb807984d6064c060866101a20b142ee81b30d2e357403c8dcb22621a6c1ab89331ba6257416d89971b6a0a0c8d09195006233dc0c68d97082205fc1248dc309d621524cbc079057602e434f86a30ee21d9436186b3224d257689881930182198413f8db5057641c40bd817d02fe347481f8cf69267372c06086610bda0b8c30382e91b9e09fc6e3853904aa36d42968901126609bc4ae469b8cfe177234bc0d104d6064c62786970326313c068807d01e2404c5b186b10d6a05fc3b887510d121a9436d91b50d36265a8dac233103300ec034469b81a2064c34d8cf5232a08f467c82b710c11a6e11e88188bbb0b14068826b03261a6c62785dd1ac637bc078901316c61ac40bd817f0ee2451467e868900d628b401d8d9c8bbb064c34d82c501a2030433082bd10c208cc12091b504fe4734078901316c61acc0bd817f0eca1774385836f069a0cac67c8a2d1b3147361358d70a36b1a6c0c980d1057a21841198c4f0c460b14135862b236a0be46b08d5b232a357c2ee82e30bda35cc8b685b71fe2444c2c48af30b9e2bba8dac19301a20af4430823300fa03c48098b630d6a1acc3a887650bba1a94385836f05c602e41a685ed0656057450f8acf0ba22b4234dc12f04d606d416280d1032635746dc80f120261a6c5b186b319ee05ec0be87651a3a1c2c81f91b51b6a0ae48e4c32b069946d614291a1053636dc6cb82b3048a00ec1688069236744dc378469b84d6357403e82c501a2064c060866102fe06e48d786c906561d446da869b04fe0a1401b8090a35f03c403e918b02c519c61358d6301e201f406881930186030403586890ee219c4358801502660dcc24884111c160de41e18e08a2fb030433081c5039645f28a2c12f04d606d48d78e0d228a381c1e883e71c12383c24f85330a3146be1eb83ed235e382424f8e0ea28b09ac6b180f100fa04bc0da80d1032602fc8d981330d621dc434a86c3236a06ec291846b082610a48a28cfca36b02fc060817d02fe348c67e804f085202828d9c0c3092214642998e0f092e467c70451af81860f5c1f18e091c0e467e1bd83c2a3171afc35e87650ee61acc36290c7826606ec198c4910a461462162c35f01a209ac0c983310bba357403e90130d621ad43b887510d2a1a2435290c701720b146cb90cf8076092403442c581a202fc06082c500d200d401b8cf7145a027c6db829b22c10b161358d5d00fa0d7c06880bf045a)))) (q (q (ReplayFast.packedGroup 6 0x43d415490610be215ec42f85f304d642ac0c982af0dde06cc87382d506ca359c6b4844121691bbe03285f10af609ac8cc90ab032601e471c8e470882446216ac2af0cc60194309919921ea0aa483085f10af617cc13590ab032619841b790e706ca0cac85a82d5160e2c3437886ef07fa1d943b98e4b1c5e1a34371825307ba09cc002806ca1eb01942f9919922ce0dbc82c90e706ca25da873c0650be215ec7098e0904a60f7416986f500e21cd4348503d86ca0cac4c6485f80ca4664135866321ce10f42258443088e428c81e91490be215ec3098e2f1c7a41842059125031a0aa470c817f05120fa442f50e78be609ac03291992156064c03c867f0d2e41668f882b31bad2dde05c91190d3e1dc437691d91bae0a1c6ce47f5a33237ac157869781721a7c3b882c58dda0d9c16b407980c642da032c26b03260b1434b81af00ca17b42f987f500f235746bb8db91b9644c403e80d101721a7c3b886ed16ee36dc8ec82531b9d2dde03c8d7701a209ac6ae807d0fea064c1628dcb226202e434f87710e5601942f685f30c0e373c6e3869b8a5a0fbc22f40798fea01942f88563058a09ac060866100f22ddc6b78d8f00fa034434d90e721de37f41b29127038a072c82c50ef8bda17c431586230c0e16147288ff10872391a34dcb77058a1a6a873c19301721a8c3b286d9018219844ae90f3239541661418de696ef1fd403285f10ac609ac0c980c10cc22ddc82c8d5901a2428c86a828300620714208895d010235a286ad0ab1abe43460e5895ca147110c22390d0a0b32ddc3fa80650be2158c2f6819300fa4164842908f12ba110c22391cea11f034c06a8d7d0c0e3622842c0c10cc207140e590eea0b301f45bb80790fea01942f885630bda064c060862b0c461984068858507623fc482c81c5000a072c14191490886428a82cc5f312ba086c21e84430daa390c3b886070dda47646fa4b7780f20194162826b047208cc1208d931ae238042f685f10c56188c33086070b0a36c429c8e551fe246542968e4b1bd613ac4aac32b166101e63fa80650be2158c34b81af058a01e40c986d71afe45f4708807d01a2215c8de895c90af110c2238e0b1fe238223fac0650bda1a5c0d782c500f209ac060866110ae0af415882b70dae35fc7088dd71bde09fc8d0860705be384c0c68cfd0a72383412087f490af01942f68697035e0b1413580c10cc235746bb8db91b960ae41598db51b6e09fc8d091950c0e0b7c6e7818d19ee365c29c8dc7049a1fd60bf852d10ad019634b81af00ca06060c082bf058236e20c0cdd3057a3852032c9550d2e06bc162826b0326030433080651ba635cc6ca8e151cc240f403e80b90d3e1dc434481811bda0a0c0e791b51b6506061358d7300fa064c81e80b90d421dcc37186bd017e030419581cb04e60a14820816302ce004400184eb1c9a3fc420684111c82104c1be91031c5a344c1e89061210a395a032c9550d2e06bc162826b00ca372c7088d6f0302379c19587f5088a1124526d0d51c8d1fd60c08de7039609ac6b7807d0326030405c86a10d461dcc3b286e30e3a09e42db8e471fe2104471c837306fa15ac28ad1c11c4d06061358d6f00fa064c06180c10cc20a0c01881c5039e10446d68e47046611144ae85630ad60f1471c406592aa1a5c0d78193089629341b780650fea01f405c86a30eca1c740c085151aee36e46e18db70cd22dda6dec36516e114566de8515047208cc8474dbd835e0dbc0608661038a071c8be8283211e19a46bc8de116ef0d942758b708a2b112c0c9807d01721a943a887330d3e1dc437681af06de25742b585150cd236f45bb8d8709d6474228ac5630896064c06180c10cc2382c7048dd71bde13ac141827f00620a141e482d30922175428a4dbd8cd22ddc1b28b4923a12dde03e844b16e22ddc5a4c4eb1be91fd634b81af06de112c1358193018219846ae8d631ab235846af866904720d9414187f5038a2dda032c697035e29341b7844b04d6064c03f80651aba358c6ac8d61039608e41b28b76949b112c4aa826b0326030452682f91aba2d248558d5f22da02e42db8ff108221a8c8898d6706e60df43b28d650e3a47025a4c26b0326030c0608661050646848ca8031038a33b46ad807b046625742b1856b078a359a526c44b12aa064c03e80b90d3e1dc43448065149a35dc8da91c2949b112c4aa819300fa02e435187650e3a01940c086a50ea21ccc34f87710d121a5434b81af04d603043308b491b7a439c334905909d6378413f91a1050a293468350e780fa03043308dd704fe46841428a4d19f941664aa8193018618ac3118515092241646ef8581078d416613591a1232a063446e817f236a33d26decdb91b8636d433484eb2342063467b817f11b92d262258955032601f405c86a30eca1c7403281810d4a1d443998697035e18ac31183b10b122d246dc8dc30a4f19a427585270a212d26225819300fa02e435187650db21a7c3b88695018219842b58b49050609fc8d09195038a0a1410d8233149a33d25a4cdd71bc219a42758c668303030433083f3082200c41b9837d0506376c6da9059229101962258955032601f405c86a30eca1b6438e86a10ee61c9c35e869f0ee21a5434b81af018218ac31181811fe21034208858908260dcc5a4837d089a41848738dbd00ca) (ReplayFast.packedGroup 6 0xc01b803b02c635d468d8cf4a37702e435187650e3a1a7c3b88689007a0f441ba83b900da158c1168228a37301948cc826b236f0be48b68d72a36716dc2034527a34a149c6f351a584d601948cc8d5f032606c48b7d0131a7d237633484eb11b9457615c91dea1eb19c428a826b00ca46648558193018603042068411083e418420990f51bda376c1608dab017143d6338826b00ca4664855819301860ae405c8dab1aca340401b91031b0536ae35187650e3a1a7c3b8868906e600c401e83d100da0ee411691ba962f359401e83d100d519c628a83b100ca466413581930892111c21d86851ae637b41708e611cae418470a81b11a260cac6ca8d5502fe46ba28ac07900ca466413581930182186c31586630cc217b43038515088e110421d8e511bc635ac72a8e43036606c41ee840d082236247068d4d06fa0cac2ac8e1f086e46bc58b817b0aa228b46d5451580f217b430385f30be2158c032826b233242ac0c980c10ce214546f58e5505720f5c05c907d0d46116c3b284130e3a10341dc83791c95145633885f10ac609ac032919901820f7428a90f507720dcc1bc84111b0d43d685581930e3a1d9435180b921cf0ae46bc45158182064c032919904d642ac2f885630ce20f7483e85ed0be6439c87a845f0a46145438e871f0eca1d4435186b501720ae46af8de70362146469f9147892244c607881328a2b0ef41dc849106f2146428a50f5a1ce0f7433880790bda181c2f8856304d601948cc90ab032639446f18d6b03620cac15c8d4d0cf609348d78dab02f605fc5168d0aa1cf03040c98065233209ac85585f10ac619c41ee907d00f217b430385f30fca378c15c82550cf541f639687310eca1c4438e86a9077202e41b98379057210446f04fe9a156357c6b582b9096f14b425b467180f217b430385f10ac601941d8826b233242ac0c986230cc218b433882f91ac6357c6b88d6b035e06cc1ee8d590a7212e469b8d6f04aa14b424c867b04e22cba338c0790bda181c2f88563032619c47098e55035e06cc1eb8d531fd2397a338c671208635fc1ee8193035e34e412a80f1093201c43d38132a08724cc6c7467187ba01e42f686070be617c42b18193208614040d982d51c1a03c433883b90e321c7c3b887510e561ad422f8331026519c600380130ce1410e1ee85f10ac6410c12a80710d121dc438c83b906f21452821c3dd00f217b430385f30be2158c0c9907d035e410c7f4c0f11fd141f60608e0d0a5a117c39687650e3a0ee41b983792311410e03c85ed0c0e17cc6a6852d04aa117c03883f9a26e1cb203cc07907f219fc6f74fe9893204cc7f483bc87f301948cc80791baa09ac6b086630cc20cac1fc90db1c0617b48f486131c0237cc1ee84411bea41846be818d19f622660bf889887f301948cc80791baa09ac6b0832b0cc20fe46f98ff11bea47a47018b818b6e13a459a4b7f85720cac008801302d20ffc13c43f984d601948cc90ab00f2375415c819301721a8c3b2871d018238041ee83f907720dcc1bc91a487f3158c2b283f88e47094c1ee867a80f31c8c1598b7f0bda198c03286130be215ec2b1807904d6466485581930cc235646bc8d931b0a0cac12983dd0cf611046c39061055233c4144898e8e472dfc03285f10af6158c03c826b233242ac0c989331af235fc6c98d851b1e0abc0d783dd088e34e405c84990e452dfe03c867f1afe2e0403291990cfe416403c826b2156064c3308d9523ba02e43518d591af20dbc3b2832b16262c3438e85b716fd2e0603c867f06c235fa5bfd1dd0182176c6c38ff1082236141b9837d07720f446c145158182391c7f884111c720dcc1be851490bf3fc472347f5893244ba377c0652332375c13590ab018200ec0e4801504ea0dcc2ebc5b7231101e61b3807900ca17b433f836f0dde1fd48cc905904d642ac0c986630cc2217c2eb8d731bda469c81e8b07161a0aa4127904920860ff472b90611c99175e1358065233242ac0c985d690bf09ac03291992156064c70a85d78ba2093c82445d18ba2175c5bf47f58bda1fd470a85f71c251fd616589c105960a142f68065233209ac0c980bf0cc21fd45838b130b9e35cc6f690410512344c73285fb1cae41f483083fd1c991fd62f6826b00ca46648d3826f0bee37aa377c06500f217b433f836f233209ac33086ef06ce2e045b78b0f16f609bc6f68d5f1bae19a40b0815d1bce06c45b18d3e8ddf01948cc80790bda19fc82c836f04d6064c1b390ab0cc242d45c08b0f16f6177c8d38e1480f3198c03c860c8d0b1a1472084411c990b5670881b11a8501e642f826b00ca466485581930cc617c42bd861305aa0a1437782af05121fd40d98e5f00f2343487390610d12391c3b891eb216f1a7c05c47f580c642dc16a86ef05120a1433180650c2617c42bd85f304d64664855819321ea439c71e87f51a2211048308e4aa1eb0b543778289055e198c03286130be217cc13591992156064c344868d0ee21d9434f86f10172476c8ec844119fa418470550e7817e030403891e300d20f7470c803522de3412377c0650be215ec42f85f32332018c6f38deb0366094c82c8dd723b246cc8ae42d58cc6019430985f10af6217c2f9826b233242ac0c990f50552418416a8de71bd6377c6f081b304a6110482c911885ab198c03286132332)) (q (ReplayFast.packedGroup 6 0x41c46a5469b82b209ac03291992156064c6c290711a9109de1358065233242ac03c81591266064c28a834f036a19c417082bb01721a843b986e302f6057434d82771c711a6e0ae817b04d601948cc90ab00f2056449981930a2a0d3c0da867105c20aec05c86a30eca1acc38e86a10ee61b8c275869b1fe2361c6a5817d02fe34ac6838a2d207e0a1468d469b89d6056c0ae81930cc236146a48e2f026605fc89285030a12113429c8b3e8ce301e40328159126617b48f486710c0e38f43968e3304aa1d941f7868d8d1a01c21a7c06500f2056449991990a2a09ac8558193035e149c19582b901721a6c34f86a10ee21dcc39586bd0dc619c40b18003001e09cc13c8285069e38e47308ff123cd0d3e1358065233242ac0c980b90d4e1cd43a986a50ea21c3434f87710d12056403c80bf0c3618ac331866109d640ec334834f06be0bbc179822d04ae20642f9806d0ab6178c2c78b4092671bbc7dd8e3923d6217a377c5ed23d2181c71c843d1c651a6e0bd80652332056428a81af0a4e0ae4195826b2156064c05c869f0d421a943b887730ea21cac371870d0ce21a6c71c8e6104ef363c7f8817d02fe391c6978d0d0b6e40fc14282768d37149c15c832b09d640ec334834f06c636147f887628ce3056403c80650bda47a42f986071c72361471e869b1c65149e7048e111fe213ac7054515a29213ac6f3415984d601948cc90ab0326145433881591ae6357c68082bb01710566293851500ca466433081590dde2cd449981b31bae38548e585b71c1524ce0ac86610dde2cd459d90d70a2a0ec4135862b0c4606d417085db0afe2cca377c15921ae149c0c986ef188e06cc49991af1a85311e86b86710a2a09ac03291992156064c0da82e1188e02e415d90f501e234fa623c6ef213e03c46a346efa1ae19c428a815b0dde06cc87a91c282b3056486b85270ce214541358065233242ac0c991df1aa602e48ea83b10c4618b425c81b5188e0b826a9d0d704d601948cc90ab03261a7c35087710ee61a2435e8165000603c403583dd1aa5477e0ac90d70a4e19c428a826b00ca4664855819302c2427c05c90f523ab06cc8e7cdd70576385287ac065233209ac0c980c1036a0b8415d8d3f1bce126427581331bc21ad4208875106e60df438f83b707a2376a84fc52703261a7c35187710eca1b0c359909f0a0206cc863c933218e0b5284fc6a30eca1acc34f87710d86435c293826b032619840da90f51b57427c0dc4d47a1ae19c403280c30182353c2758d4b082236ac1be8d46a1af149c338851504d601948cc90ab032604bc0d782d51bae385415d80b90d421dcc39391cb21ae382a8e5c26b00ca466485586710326149c28a8e151bae0aec05c80c30182312e2088dab06fa381a0acc15d02b21bbc0d985150dde0b840d783b100ca4664311862d0972470c623c2bb1a7e379c24c8c470bc2312a8e1c6ef035e01e4032817b0a4e19c413591992156064c05c869f0d461dc43b286890d6643d40bf90cf026612646868a2d1b5a46ee12490a4a19f33a451690cf1a7543d60c990431a72393e24c81328ddf05ec29386710a2a01e41358065233242ac0c98dd71c2a35fc15d817d02fe02e46918cfd0d4228b481f87731b3a0a1433a86e30ddd149e338851504d601948cc90ab0326457405c85271a01353605f80c10cc6027c052801f00a610442174d1b84d601948cc90ab04e609dc0e48db31b5a16dc8ea4d018ce21454032826b018603048dc84111b560df46b245278a4e09ac0329199215619c40c9851522ba02e435287510e661a8c3b286b31a0237b46f18d7921ea46946f386690a5a1442680cd010a4e09ac0329199215619c40c9851522ba02e435087730dc61af419581630022003c0788273050a346c1ed83d71c9e35340a280ef1a5943d6293826b00ca46648558671032614548ae80b90d461d94359869f0ee21cac0608de31af20f5c8d28de709d614b46f084591a4f104c2064d0184d601948cc90ab0ce2064c28a915d01721a843b986e30d7a02fc06180c102f613cc6809155215e0cac8dd8169001e03bc1398d27050a014c04f50af9af205f468f4d0189e605ec293826b00ca46648558671032614548ae80b90d421dcc37186bd00f202fc06091c3065642bc0b490f50022003c6808273050a027c68d83d71a15470e0bd852704d601948cc90ab0ce2064c28a915d01721a7c3b8868900f2378c6bc83d702fe33e45168d99238300ec03545dd8392177287ac17f1af235d40e4828b04e5340603291990a2a4574338826b2156064c0618057009e46ec68050af80ca030c84ac1cd2129149e1358065233242ac33881930a2a457405c86a50ea21ccc35187650d6643d48dc90af1bda37842938d78a15f145487a91b904d601948cc90ab0ce2064c8ae80b90d421dcc37186bd065642bc1398285238200441bc81631b0e05ec0be817f1a5640fc68350af8a2a09ac0329199215619c40c9915d01721a7c3b88689076201e406181c5000a42bc116881907ba01b28e0c51521ea46e4195826b00ca466485586710326457405c869f0ee21a241d88079018618ac3118d1b07ba20642bf8228903308b412b88191b61346e1358065233242ac33881930a2a457405c86a30eca1c7435087730d7a1a7c3b8868900f202fc06183b90ac608a4116825700da) (q (ReplayFast.packedGroup 6 0x56414180230189433e01b8094967f390c33085391b0e14b459f50c78cc2021c33b82831b86008c01881c5039e0afc6d3823312ba158c1e2911ca15f0194273909501123fc420684111c72104c1b9837d1c4e0f448578e5121630224208802516932d242f650af887603542f685f10be6158c22d8fdb1b59427e06984410e45425627384e91c8d423e120895ca0ab10e41bc8dad87ae0ee203cc6610cee0a0c6e581cf057a01e46d64dab81a6032467d4d1b8e56116a3f7c52d0fdd1e9603285ed0c0e256468d87a5018a017c03091648f4b37d433186610f49256633080870506008c4ac47a58106341c15482890f49346e6fa8de10686198c33080e11b0e0dbc680cd07055231ae144903c969302245a4840c92b3198c330808704fe0a0c06281cf12b1317e21e80d507ae117c28183bc975700940624b4988ca0312591c0df20a9256607082ac926719843b1c087050600c4208426b8c56188c043867722c501e605c823300761a8c89b806c80cb09ac03c80d3019203540328d6119da35ac830870723711c9624881328dd317b48f48df30c0e38ca2f0ce61093235522e9cd0d20c239421a7cd1320c2395a0accde719f2378c27590611bc102ae3038cfb1bfa41845a440679baa181c6f1406580f2035406480d301a201948cc861b0c56188c3318d7d1af233c46c490611b0e05646ca85b701560d0c82184eb1756019c4ac82571b26196c2ad8c6b0b4a317a055c07901a2032467880d51b1241846c38065233235e40ac8d950b6e19846bf80ab06560ddc59a8d8307ee10a459140ab80f203440648cf101aa36248308d8700ca46646bc81591b2a16dc0698d7d015609ac85580c31afe1d8c1958d8f036234e4078834f212a35d21a7c03b03921ba413c415980f2034484785ec80f30194135815900f2359c7f891e923710586195816880f305840ac826b00ca466485581930cc2174c0d981b11a52178403c8d011fe20d3c39286bd0ee61a8405c8d4722f20cac59d8b35235e177c6ca472582ca059c078832b1a850d3e0328159036634a413591992156064c5a08d1b017101e62f085d3036206cc0b0815904d601948cc90ab03260d3c03c85dd1fe2351c8bc80f1065646b40b445dd9c823614342843f02fe449203cc17b069e178403281590ba606cc69481b102c201e413591992156064c05f80b90d3e1a843b887730d121af437187271aa617747f8867101e205a41958d7f1c1645148d9868d800e01aa338cd431a962dfc8d945dd9c120cac2ee434f8bc201940ac85d3036634a40d8919916820d3a2f0c06502b2174c0d98d29233247a46ef8d011c120cac34645d382c205641358065233242ac0c986610ce2427c69481af05c20aec6bc8d3f21a6174c0b286bd0ee61b146d545d380ca466484f867102b234a417082bb1af201e48a4893302c209ac85580bf018219840bd90af02fe33e4516804f207e3664050803b0492104c03486890ee21c9420285d30bc20d5c1718c6ea13f19c4032807902b224cc0b0826b233242ac0c980b90d421dcc35e8727213e06bc17090b102ca00440788d491a7e3fc486b50b184d601948cc90ab032602e435087730e4e058403c90b1218e3fc4867801101e2435e8d98d4aa19f431c7f88079216209ac03291992156064c05c86a30eca1acc35087730e4e05848678d391b0e46cc099849121ad433e7f8817b04d601948cc90ab032602e435187650d661a843b987270d3e1dc4344816100f205fc86781330922435c8d98d07145a46ec6d350d781860dcc1e150c782f6056403c826b00ca466485581931b0a05fc6828a2d23763692858c17b04d601948cc90ab032635e40bf8cf9145a46ec6cc509f8d4a1d4439986a10ee61c9c37186bd2156064c05f909f02ce059400890ad0656382470a8ff12366382a856c6a50ea21ccc35087730e4e375c8a48d791bce37b4200866908261444291852d08d6378a84fc193017e03040bd81b71aa6427c7048d7f1fe205f40bf8e0b1a4633f42db804f080a104c050509f8cc20cac2ee8b3b166a3fc4820c66923cd354e6ca8e1520820cac1428169001e09ca0dbcdd71af2379c6f686690a2206dc1b68b70988f353c2758d4a84ef3984275903a82c30564032819304ee06cc0d884f31a5205846978d011fe247a48bc832b1a8e46bc6234d479aaa11146a54d01836206cc0ac826b00ca466485581931b0a352468080f1231534be8cc8ddf23d22d02694cd2905720aec70491e91c2934a68cc8dd71bbe47a48ae416189e609dc0d881b302b209ac03291992156064c05c86a10ee61af43718d011fe247a468d816102c6003c0788279215a35520b0c27709e6346c35187650d661a7c3b886c3036614040c981610656431a68dc6a30eca1acc8d24d019a92377c70480f1231d311e8ee8d948cf31d9433c4b41a29211146f6468d82f6056403c826b00ca466485585f10bda47a43038e3d1b0a377c71983ef02fe177468286e5145a1d94858868c8d3745748e745dd82f636140be817f1a523414516903f0bba36921a7c26b00ca4664855819301721a8c3b286b322dd09de0ac807904d601948cc90ab0326198428a8933069e06d433882e1057602e434f87710d8609dc34d8dab1b1d1a6e13b80652332056428a826b069e06d433882e1057601e449990ab032613ac34d8ff11b0e) (ReplayFast.packedGroup 6 0x198c224843b069e44cc858916891330224208837d004a019428e840d0656099c1a186630cc2476c7ee90610a661184154836f1132388c58e898f05962c02711c3db07a2388a44cc155031a19846f88cfb1afa0f4444c4fdd8572371c6fb8e1f047200f41e8806d0d121dc436a904c869f0224208837d00ca103403e81550cc238b47ee834f07a236540c6889887ef01e403286ab0a3a148c2908491011210441be8373081a104c7f8815b0572067c03e80b90d3e1a8c3b887650d2a1cac38e83f71c3200f48998df3228a44941448094a28b0f8c22c5133811210441be8025081a198c5d5914501890fde1fb83b707b60f4471185331c3d1aae0ad832b033e01e403e80652266148428e84910a46451c3558e2f00c243846a580f102661ac435987710eca1b0c35f81631b0e07040bf83651a0e37d40418cf48d57056c899832b07fa1aaa901c6e90586480a903c3430cc237cc6c2836f240b0d9458652038cc617b4900c4610c25476e31586230be233d42c2514786560ec4220843b0d0a1e94721513980e244e40e0513382b60ae40cf807900fa019405c86a30eca1acc89984e91c5e43848a38d4a9c7b019428e852323d217b42f891ff1be638f412991daa3f701942908491226247ea8ffc2c30dd247a42f685f308be0fbc71e51fd8ac6257411c82411c0147ee72090e11aa9139e0cf807d09cd423e2f685f10c0e158c8478e54a267056c15c807d033e02e435187650e3a1a843b9832b00f2019427485210a3a12448fc9133076d47e61ed83d71c8a14cc72151338d7a01f400884f302c5351e291845e989f0f6c72d4b4180ca148428e8491076e0efc1ed85630be2395c2998e5a87ef0f5c1db833108b1056e0cf807900fa19840ad8089082200c41fb828313a301941f99149089210ec6f690b11bc50fde04484110062198414180650a3a148c044841106fa0dcc206841307e645246ed83f707a21c6438e87710eca1cac35184590172378c858915c82b7067c03c806521a627440ad84490d0a11145a0806121c2021c33b8d472266361c6278cf51be9056e4e882c1033e01e403e806501721a8c3b2871d0d66056c8cc8de12372479e6ef90e1228e34fa8dcd19906f20fde03285210a3a12441db83db07ae46e20adc9d1058201f40cf807900ca47bc0ad83f709d238bc87091e71a9547de0328dc121c234f48a3d1470a4147d609b8d4087ef0b0403e819f01721a8c3b286d90d3e1dc434483b107ee370c88e8df5047247ce10d800500d10fde03e80b907ee43dc6db4dc99b9214cc6e350f7810e1a7c3b886890cc20a0c0e78d97048b00ec122806887ef0de405c86a30eca1c7403290f682b7021c03e80b900f201943309195234209fc1418285004607140ad8cf507ee38ba67ac5210a3a031424f80e70a790fde35087730cea1a7c3b8869500fa3694682803b07ed056e03e80b90d421dcc33a869f0ee21a5467a803b23e6370c67b837902b547ce2b5823312b933d635087730cea1a7c3b8869500fa369c67a8379006e056e0ad8090a3df0b0403e819f01721a8c3b2871d00ca37846da91ef1bbe43848f38d3ea3df01941bc90f78ad62d8e1df84910a41274603c90d300ca198472690f70d0a0ff48708d5513a203c46ca8a6302ba2d8a87bcded010e19dc6e983430302067c03e806501721a7c3b886892376380c11c90f71c8243846aa91e78a4203c4248912ea1ef019487b83db07ae396c72b91e18a66147287bc0870cc201b401b803b1a2643dc6d951bb8d3e1dc43448ded010e19dc6e991b5143d434e0cf807d00ca147429191bb233247a42f68ddf23aa17cc8698deb0e321c741ee87710eca1cac351845f01720acc03351bb80ca067c84a91cf2376475487091c31b6a375469f91df847221828ead0af04d6377a857c3b1088242ba8e7c2b3057a36da8ddc065212a067c03e80b90d461d9438e86d921a6472c6d091baa3971484248819f00fa43848e184e71a7d470e33185ed12b2184a8ddc6611b82377c6f98087050608e40e2821aa1a70194290849121a60de46d083bea373378c2998de4a1a70ec4857c26b1bc14256290851d1c4f18ac31185ed0be2181c2c28b1f893e14f2273c0f1225d01e685784e7212a01e42e991a51c21174e2e9807d033e0cac58f45d3819203542e94b1f9cc20aec7f88e390892022405c869f0ee21a5458f8dfd1c4e2d447289061231634325a8c6630cc211342fc860f16a2176c5a54e278e46397a58fcff11c4e398471c8449057602e434f87710d461d9438e86a10ee61b8c39580651756394458f8dad0aca397a58fc2bb01120dcc009840f04f2104c58f85cf08b501e685784e71cc242547f88e390892022403e8de70cee372c15f856b21a64694708819f00f1434e869909480f3022433b8dcb1c4e3fc471c80790cf608e46fe4e279fe238e41e883d71c4e102c72840799fe238e4044806500f22eac1eb8e50a35f372c730862b0c46198471c8589235b15ac5a151a580ca416a1fbd0cf01220fdc0adc15b0029462e144918aa31f17345e5518b9a4e433a8b7cbab1b110d6603286611b720d641af81b91aed2eae0448baaa2c70df48a2c0df086d2eae0738bab082143d62e785d5220205744774e1585c2385286bcdd31c82380c7168239007a0f440364b1f8cc22c7a869c08900ca198406380c901aa))))) (q (q (q (ReplayFast.packedGroup 6 0x36c605c869f0ee21a24036800512b927160cf807d000e36c46e783ef1b6a271415c80b8a2d31984043827f22c30b940624db18026067c03e82bd01722574350824104661dcc7258db10d7a1b8c5bf91c6882f16dc20b8404a21b46cc2008dd70832468467e5101800e46f4036505b8cd2391a816c44d0cc63f74334851108a210045f69149234210ca7eece471bce10048d084191a19389e6e58dd30cd214442968d769c3f19a45d74dad8d3e1dc4344800716a308f40364b4b833e01f40038b7f00da377c11991951b49101e03c807d0c56188c1d8843b07ae45940c08589080e38446dc8e15034215ac05c8c6718c61a7c35185cf0ee21d94395871d08be141c0ad4407876245940c0843b00fa067c20380b892ab36d48d08cf68d1b0cac58a440788760f5c1d891650d461d9438e86a10ee61c9c34f87710e561a2403c885d080e0224206841108260dcc22d910d1b59101e1eb843b076201e403e868d1b5a44742b584071b9635dc2e687e490bb113429c80790cc239846ca91bb0a5a25520adc3b1076e0ef41b9837920be4474726415799fa46846eb407980ca056c03c80c701a203246bf8cf101062d2a03cc0650cc22174816885d00f246640ab815b1c1237bc7f891e920b245e45a8485d80ca19841ae82c302ae01e442e86e900ca44cc0ad91791fb92d1636181c080f3469403c85cb02ae056c7048e1f1fe245e203cc07900ca1474290815b1c2a389c5a2905180ca41425a2c07902b60194290851d1c4e055c291849100fa36e47048def1afe3fc487091c322c206547058d431bae2d441fe80f1039604cc35886b50ee21d4436186e70376057413c485d80ca19841ae815b02ae21745a28e15087e3f766948b50968b019433091e916893f6e26c84b490bb01940ad885d1c2a10fc82d8e1f83022d460ab807900ca1484248815b00fa2c6e70490e11a86228e078819d225d21761ac80788bb3198c8b44359889a019428e8521163e45920abc07900ca1484248851d02b601f40ab83591146217470a867f089237bc2ec8d7f056a0f6c0ca80b90d3e1a8c3b887650d121c744cac06b000e0eda42ec06502b601f433185ed0be221742b186132162206482d8def23e2384c84f8e0a91470d640ab815b00f201f42018e1508921024451871d0eca1a8c05c81950cfe35fa354c37306f2417c72145d99c1a14cc7074403876245921acc15700f2019428e85230a4212440ad807d08760f5c1ac91991b92385433f8dd71bde0aec2fc845f0e5a1cc43b287110e3a1aa41de80b902be2d420abc3b100f2019428e852102b601f433081572266176458d8e150d0a217415d8819017226542db8402903319840ca835d1afd100e1bc805f0922019434f86a10d461dc43b987650d121c9c38e8403076e0efc20983dd07a2158c40c8227003a00a4018871701ce14f470f84d1075121768cc866110b92c6e2f686071097136429e45d980ca44cc0ad8661132a056c03c80650a42124428e852302ae0f5c6e48e15087601f43308379076e1c6438e87710eca1cac351845f08b210641fd85d90172057c58d45d9a3320aec2ec8cf91096037c38b4dc9887617b42f885f30d57158c7ed41578762056c03c807d00ca459470a844906b23724204871d0eca1a8c05c819502ae45bc6c3415782b60ec48b28e15089201f403283591b9201e4204871d0eca1a8c05c815702be065438c87710d2a055433083f30d560fdc045803701260fec0c6889e881311241d880650a42124428e840906e60de482f911d23f20ef26e4c2bb057e06046da8dc7010e039c5a5d0390189102622480650a42124428e83b7077e0f6c2b58dc886b3056c1d891651c2a112403c80650a3a148c290849100fa0f5c5a5840906b215ac88082bb017206546bb435980f2019429084910a3a148c0ad83b122ca38541eb8b4b08121124311862b0b1201f41de8fdd0e32057c0ae877101721b0c1ac51018762198488e856b011210446da803105053f7622491011fb70ef47ed845e881311241d8869f0d461dc43b2872b0e3a11641db83bd08260dcc204911c96970f5c0ad83b122ca385422486230c56162403c80650a3a148c290849100fa0de41db87190e3a1dc43b286c30e561a8c22f845907f6263c0af815d01720d6615f8358931f17cc3308b4f0baa263a5a2c35d1c112c764c78b4f0baa2d2a4cac35d1c15263e33091011689228e15a82bf1b6d21761ae8dd682b701e4032866102b6031c06880d3019203546be83f7065633c4041885d0e2e44946c38d8500c2476c6ca88a18b6e298a42ec15b01a2032406a8cf10106034c6be83f70656031c03287170d5641846c4471780be0312355c3b10c56188c33091650b12361c6ca8d770b6e46b21fbcd79234233c21cbcd0b2342378a1a7cded2342344a0adc07900ca198c330815b04ce0cac35583f301123fc4206851d07ee0d3c1cb91331be61c5c8929203240e022c144903b0bbe0aa44ca47178cc6113421f916920750e5e044807908220df47f88e1900ca14741b98025081a104c13381550cc619846e088a123b637cc1cb912501160a241548d85031a05fc42e4397847200f41f1806d0d161dcc38b84ef072d2286044840d1fe20fcc0aa862b0c46198481d8589087e4494719808b08c217740c688a121ea228a1a7c3f700ca1aac0ad832b0572) (ReplayFast.packedGroup 6 0x1aa242ecded1bae378c33480e711b90586330832b0cd22cea033c0650cc20d7420b808f233201e403e806500ce1a6c05c86a10d461dcc3b287270e3a361442e81610ba614748998da523f20de46e78b4090bb01f40479199082e019c34d80b900be01e4032866110ba1aa61958b3b0fda19a406280e71cad019e16185ed0be21c1c03385631c1a1aa472a82b907ba43ea6c2cdd71c1a38545d58dcf1c15217635287510e661a843b98727082e023c8cc807900fa01948dd8de30cd22eac2888de106f213dc200441780ca2064032866106ba105a346c52d1045105e047805f00f201f4032868d1a5202e434f86a30ee21d94376872b0d66105c42e8c4b1c2a38447048ff119ea209c7054c4ba332017c03c80650cc2265c29091fb2266312c1958b350fda16dc67a8e2e989712446ef84ad226234fa4cbc6611c72379c7308ff10656265c723485da3d238f471c441780fa023c3468d2901721a843b987270d3e1dc4395919900f2312c42e84169897023c8f491ff0a5a3612346c08f233201e403e806507ae312c346869b01721a843b9872702c2375c70a8dcf2266382a0b0c6a30eca1c7435087730e4e1af4047919900f201f403285d30a42124489983b71b4a00440b045d380f201f47308de70ba6373c723468d87ae023c8cc8dc10d1a38426e0c3d700ca148428e84910a463722346c0790cc21a346f34c4b811e466402f807900fa386434d80b90d421dcc393885d1bae38546e78e0b0112312a42ec6a50ea21ccc280808f233201e43308dc110b938661eb808f233201e403e85ed0be6386471b8d7e9fbb10644034e378a0209c425b4e19811e17c42b185ed0be6466428083d7089a01e403e86610a7238643468d789c3314b43f2882320f9282e50581c09b9f0de48d94b2d8cc22cec59885071659105e6eb8e091c2a3fc420b8e0a9b8319a459d8511065614b46bc4819833e20626d2c6a30eca1c748cc91b91bc1315e0cf81a11c2109c6226852d0a7209c2627c68900e10d268738d7e84e319845988c5d18ae09c41a48dd6811f0194330835d011d2d2e85e80b886b30adc826408f86b2023c70680e700f201943838e1502b638240308ff11637382c42fc0c5104f021c8e6882a82b738546dc862b0c460ec42b58589104a209c062408f86b201e4032819f011e056c28e90950a46217c8e88b1b15aa177c5674b1ba3f61ac46ca877116891776032851d00f205543428e3320c2102c299818d1c32177471b83e7115d217e03283b108921a145d58e5682b7056c7dd8e610892111442f8dce82b745942f68ff10c0e39442218e42811f067c1ac807d00ca023c84a818101721a8c3b2871d0d66056c20491f7011e0d640cf807d00ca01e484a818101721a8c3b2871d0d66056c204869f0ee21b0c344851d0a46148424884e71636438469c91d103812c6e6c281bb236a05ec0bf8da5145a34120adc0650a42124428e8e5723f614cc627815a906f0b8c13f408f833e0d6403c807d00ca2c6c0478dcb1b8e374c33480e7106e237641c80c4811f067c03e83591636060405c80790cc22d2c1d88ff1011e23741958b3520822cea46ecff1076201840cf807d00ca354c46e90c72291354e7288de701ce352246ec06100f201943348839018a055407380df072e36240c6817f11b9023e0cf807d01721a843b987270dc61af403c86611cae46ec81d80e70656072c5bf84010fda059c1398413011e05ec14280a51a252d2e0c0835900f2019431586230cc216246e78b4b0ad620946318b3318ce0cac33485cf1bce45a46324b4b8d421dcc37186bd033e01e403e8e572376039c1958d5302cd2c6e03291650bda018430391691b8e378c15e81cb211d101e5bf816709fe10021acc407163610ec21f843906b240ea58dcb4b1b72101c03c807d00ca148428e83590922148c0c08e15163618ac31183b107ae387c2b585890e32319c63187710b9e1cac22f4b4b880e01945a5843b087e10e484a903a9697101c22680650a42147484a8181163e2d2a6a4c08701892d2e03285210922425403e819f01721a8c3b2871d1c3e1a843b987270dc61af434f87710e561a2428e85231b8239042738d49094238dc1f6845908262d2c7178e27811210325a5c07900fa2d2c20c91b31a0a46846ef4e1f87ae056a4e2c169000601aa203c07900fa101c5a889c51c2236e470481a100c23fc47058e1f0302385405c869f0d421a8c3b887730eca1a2439386b3221a0dcc008910107da0f0c7078491094a04cc6a14e1f80ca17b42f891690ac6384c6eb83ef056e45ba5a8c43d087229324e2c19f080e01e403e8065138a060405c86a50ea21ccc6e78e271fe201f40cf80b90d421dcc39380790cc22d4470f902d06562cec7ee885ca05b1a943a887330d421dcc393819f00f201f481691ba9c3f018403e819f01721a8c3b286d906e6004c6d6c3c50ac608825a8c6a10ee61af434f87710d12067c03c807d1b5a387c195816900062d427eed1b320b5387e7f886a10ee61c9c03c807d2376387c7ee4dcf8c56188c3308e391c8216243348c67167631b441b85cd065631bc8b48dde938b01e4032866122ca17b42f880611fe2158c8b489c5237a373c6da83ef0d1946f60cf807900fa019433082bd01721a843b9872722de0fbc7258deb080210641958d110fda037c062516f847a)) (q (ReplayFast.packedGroup 6 0x9cc14491250d5a44d46e946ad8d5601f403c832b02d2000c11c80688813029c0338065081238344ac8dd68813029c0338065081236d44ac8dc688131aac20181810812105c201808f00ce01e46f6914907e647bc4cb866906de36f46bc4409810e023c3308408882f029c355807d0806060405c86a30eca1b6435087730dc61af434f87710d12023c03380790762105c356882f065636e470a82390ad643ca417c6230c561624033807900fa198459a8b3b0fda05a40b38b33001e03bc0bd85db04e634d486b82850512015c689875381c2027a374c281050a4462356c4030d5601f40c080b9011e1ab487b8db48d5b01e403380a70806105c355807d030202e435187650db2023c032823912b20ec48a08dec8813102413f44178c4618ac1d885890cc6371c3078e570ad620bc63244038d56023c033807d08061ba48f880b90d3e1dc43448753082e38246dc8239039647f47e98e070d5a384a20bc07d01721a843b986e30d7a023c03c866106561fb40b48167001e05ec139828505120a1c20b885d81721a8c3b286d9047241323a9c0a70d5601f403386e923e202e434f87710dda023c03c8dc71c1a08e40e591fd10ba179a374c06700ca1ba4380d1c31bad1ba6355808f00ce01e403e82b301721a7c3b886ed168236d411c885d0bd91aae0cf81951afd105e67b910b1b2d10261428e18811f023c135c06720a1023e05380671bee01f46f7819f011e380c16080b90d461d94359826b1be637bc0cf807900ca2ebc6fe8417080f25646ea426b80ce37bc0cf807d011e380c16080b90d461d9438e86a10ee61c9c0538df700f2019413591991baa271420b83db0ba647846fd426b9c061024694408f80ce37bc0cf80a7011e46643748dd5138a0f74700408f80ce37bc0cf807900fa01948e780b90d421dcc35e86e30e4e023c86c91c31baa466c203408f80ce37bc0cf807900fa0ec41358dd5233627140b483db01de03c404740a780ce1134053843b087e10e42ec903a88030cac52e40a780ce19fc22680670cc631a430786ab00f201f403286610ea6029c8cc869b1636067c05c86a30eca1acc20085f91b4a2cdc4cb832b23cd100663480a723321a6c03e80790d56113403386630c1e1d4c58d819f01721a843b987270dc61af434f87710d12055433088dc814f1d4c22680670cc631a430786ab00f201946c280a7033e06746938c56814f31a40c08753089a019c331860f0d5601e403e8661014e38546dc8b1b0bf234bc11c80870ac644644ae82850e01029e634818100fa02e435187650d661a7c3b886ed0ea6113403386630c1e1aac03c8661014e17e46d28c6f166e0d1c16b823923ee372a053cb15010e31a40c0807d01721a7c3b8868900f21aac22680670cc6183c3a98d8500c240ec6e98239014e01b41f683e31cb638b41bd83c3092212942738d54814f01f405c86a10ee61c9c35e8079006a001c00180370802059470c8d13082605ec14280a6962b31a40c0807d01721a8c3b286b30d421dcc39386e30d7a01e4355844d00ce198c30787531b0a3fc40328b150a4247ec8f784ad0922139c3384b1b9c2a38246eb85f91fe22c6a46ed03b1bda469c5bf8dc911b9386603e8079047247448244b1580fa02e435087730e4e1b8c35e844d00ce198c634860f0d5601e40aa8661132e369481d8ded234e2dfc58a8dc9966e114c2004da58bf219a46374d858c56188c72085891a5d1d4e22680670cc631a430786ab00f201f46f78df31c06067c16080b90d461d943598baf1bfa19a46c28752975f019429084ad092247d23a9c19f00fa0b0405c86a70e6a1d4c35287510e6601e433485110bc6115c5d74d8598da17346374d27a1c2350a5a0c065238521762f991d105ad1aae033867f0d5520be8828c628d571134033866318d2183c1eb807900ca2d048cc885d105e067c62b8e150a4214742fc8d2f0922148c355482f98d22d048cc869b00f2019c22686630c1e21741eb807d01721a7c35087710ee61cac3938d851c2a375c2fc8dcf105e116c6938e0a9b0b31a45a091990d3601f405c86a10ee61b8c35e869f0ee21cac344807900ce1134331860f10ba0f5c0328d85065623726c2cded0bf231bc22f86690a4614746f34b41889a019c3318c690c1e0ec403c807d0c56188c0c08589168202e40cf8e151a5e37ba5a0c3b10c4618ac2c4844d0cc6183c1eb80650d3e1a8c3b887650d121c7470f84910a4234a45a08d2f8bf220625a0cb411ba534a61d886230c5616246f78db71c0637f4334856b18cd31a62268c4b80ce17625a0c23900e12c5603c86611629271603e806723e202e435087730d7a1a7c3b8868904ce01e48cd89c49637382c2db8c6891bb01e403e866102d22cdc001800f00da0b24139485d8cc2466c7018b35167620e62e78b36905737f424c8d40903331bc63485db18c9105e6f781611c05023e6a08dfb028a3482033c07900ca0b0c047805f2332019c20b88191a5e1ba442e8e15088a1aa407380c51072177c415485d9f7601e40328661132e0cac2ee87ed19e9206620b83b108821aa45d587070d091aa68998e42882f10ec21f8439207647a48998e2e80cf019440c80650cc20d740338417011e466402f82c300f201f403286e91a5202e435187650d66237462586a910b923767068e1501ce2eac58d46a98cc2) (q (ReplayFast.packedGroup 6 0x19403c8521092214741d880b50302188c316808f20963f6a047c3b10d0a019c6b98d5d1ad21ab42b58379232a0efc6ad8721038e08cc39a86dd043501e631180b50c560ec42c4818100ce0194135807907e60224208802f06e60df480e8d651ae635bc88983d1089219a41dc88470e3a1d9435180b90192023c8308cec80f302d4032807906961aea391c661010a01940bc80eb2096019c1358d550bc244bc0688d948d77188c31583b10b12019c0328d6b1ae635746b786ad01ce19a42b58087108a031203cc0b500ce09ac0c08065069603541d8868500ce35cc6ae8d690ad601e21a5c66106951ab603391b68d57019c17c80651ad635cc5d5916c85cb188c31583b10b12379c1cb82e48d53068c6aa8d4b0ce316dc69f4417826235521cbcded0ad636d2172cded0cd22bca05ac06700ca198420b870700ce01943308397016a1c1c03386830ce21aa42f6806700ca017c8f487172002359c17582e502e91aa62f680b500ca45940309001080919c62f68707011e0ec421d83d722ca370433846838cc60214041808919da10cc7ee8d688ce3019c135919900be17cc04780650e2e400417582e502ea35bc7f48d5888cb0af46da445d8ad235c205ac06700ca198405a84178696358a05ac70700ce019433080b5072f35ac1a5c08520ea05e401080f7082e031205ac06700ca198405a834b23d211946b3434b8e0e023c2f88563072e0ae4133806705f2198c33091651fe2117404280831aba35a46b8843308720fec12087e9101a0d2c86a445d8e0e023c8b28ff100c202d42f685f10ac60e5c15c807f00ce01948ed826b16a202e434f87710e5611746e18e4b07de45ba22ec5f30e0e023c03382f907f6117422d83ef1cbe14b46c940b58e0e023c2f685f30be2158c1cb82b900fe019c21d83d71b8209ac05c80b50d3e1a8c3b887650e561c7462f845b1ade391c20980850819177601c85d3a13a01a21cbc70700ce019433083972332357c232c08520ea05e407b8717082f037c0c8440b80d60edc204d0870d110fd603380650cc2358c6eb808507e90e5e1cb806700ca45942f885ed00c20ec42b191692292378c6af8db51bd6020421c8085057a0fbc67a826b22dd0e5e06480d5072d0fd68718178816b019c17c83fb016909ae0d181a71a9e412c6b740b581020f5c03c80b90ac61a7c2f487710be6346a052cde1232a369a03cc0810d064152033d1a504d6019403c806701a6032406a80a5016a031c1fa8cfd1c2a020c8308e0b0b6e20a406243f79b72385431586230b1238242b58c6287eb01e4135832b0cc22972135c06701a603446be8067019203441fb40ef8c56188c1d8856b0b12209463386691aa502d63308df71c1a395c1cb832b166a16dc35440a78d761c6a052c065014e1c1c03380d501a602946f7832b0cc201e40638dab01061fac06240a780ce023e06a80d11b11019e135808f00ce01e433080ef016a09d4053832b166a2cec2ef836f1b2a0d9458340a7811e02d47dd80a722f238547088ff10892177205ac0ef011e019462580b500be47a485883f51c12110470543f58bda019485880790cc20cac3d28b350fda0fd40628465164102d620480ef011e02d405b80650816105c42b8db91c22382411c8521095a12446a180f102661ac435a87710ea21a2436d806921e600f42b1882e882f01e403384068817312c20480ef011e01e40aa80650882111c20b8e111c1614746bf9061081614cc0c68cfd1c4605fc4574417811e111c22080a700ce01e419584171132451a20bc2670cc6198472390610552343414489908813019c6f78079080f0dbc202d1d114e103be04780a700ce01e40778fbb04ea100c2248445149a17741b791dd1fe20ddc70544039c2a0dbc6ca837786ca29c213ad0db1c0503be047806700ca470c6eb80ef22920fcc22190d31bcd03be4e890ae814b101c6fb408f80ce414404780a700ce01e403e80650d560ddc8cc905901721a843b986bd0dc61c9c20184090ba603bc7068e151c123fc470588270b6e46cc20280110026104c0b2827502f60a141448cfd01c20292077d0590d5601f4330832b166a1fb40b48167082e003c07780f102f609cc1428289050e4494356867102c216dc4cb90e11c5d174e2048403014e1aac03e808f00ce0ddc8cc905901721a843b987270d3e1dc434a80790ba6383470a8dcf1c160224830918b19f9174e2048403014e1aac03e808f00ce0ddc8cc905901721a8c3b2871d0d421dcc39386e30d7a01e4032866106562cd459d87ed02d2059c008800f01de05ec139828505120a1c20b86ad02c2176c5b185d28d5b34d46898db300aa1d4a20bc66116762cd4331860f1072395a204c4030d5601f4047806706ee466482c80b90d3e1dc437680791bda375c82c836b06c2093c5b68b710b9e0b5a201c6ab00fa023c03383772332416405c86a10ee61b8c35e8403081217c48f485631c121c8c709440980be019c03c807d00ca198419587ed02d2003c13982890bb242c42f880c50f4a158c0708d1123d2427c6824403a33217c48f485631bbe1c8c6f543778d56023c03c807d0806060405c869f0d421a8c3b887730eca1a2435e86e30e4e1b6420b84090d5a38246dc8e151fe208e470590f32366158c1bb882f9fa6381a356c079014e0604355807d0cc20cac59a8169001e) (ReplayFast.packedGroup 6 0x459406290e101061a0c29c8d6f08660fec296880886971c1c05a8079215645942f890e10ac60d2c6e58e471b1e394472f81cb0872103611f80d912b90d2e38390e10a720ec402e80390cc20d2c7eb852709d6038c1958e431b0e1fbc062434b8e0e438429c805d00720d2c1958cc31c1a35fc071852d104603121a5c70700ba00e433087ed16622cb406284a501c6335c2948cd2836f390c06c8d8682cb383406c8d7e81df00e465a80d919a502d66f080b51bda111401c8cbf01c6357c02e8079215635e407780b9019633e404180c481df37b422286a30eca1c7407790e10a42377c2488379072e0efa077c6a50ea21ccc35087730d7a35e46f68445007232fc0718db51bae379c33484eb0a2206dc296816501de004485640b58e0e378c01c8cbf01c6357c6f0805d1af2425406285391bce13ac346407980f20ae415b8db880f311946eb406787aa1f92032d1910bd100e68d2806700ca198401c8d63010a05e4017918900ce00e436b8d630cc202140328179004200b403c85d722e60be404080b51b7246646eb808f0b6e38541db834b0807105c05c43b7888247a470440b580ce00e436b80b50697065c6bf40b580f200e46f780670dae358c330808500ca05e407b8d230bae426434487710d621a7c158808101d602e4099844309221484708403980f2019c0328039016a4664047840306960664355904b1ab10d2e7f8808900ce019433087a501120194330840d06960eda208c5f908b50ede03380651ac234dc8558d7301a6112405c86a30eca1c7482f837306fa35941e883b7092212642908d6e881b019c8258d61215635cc069844901721a7c3b8868920be0df458b440380be2d242ec40b580f202d401c434b82f200bc20840b5a39e02d213ac00b043502d67f8806700ca24cc82f802f06fa40746b28d611ace35746af803d07a2034c11c806d0d121dc436a845d21e500e603382f9069609d48cc86ad20961aa41a5827523321ab4330808500ca05e407b802d00f2175c825915d016a018c2018e2f1a56378401c807f0ba602e47dd840d1c8d174e02f84178d3e1dc434485d288070d2c13a91990d5a1984042806502f203dc01680790bae412c03382f907ea45740318081080602e43428443088a3984206c521093e0532201c06705f2466402f869f0ee21a2420185b70bba347a201c69f0ee21a2469a803900d2094c7324275816a0d2c03c8181081a412c3558079069602d40c0840d0bae412c13a87e921b109d61a5818100f202d4206806705f2178420b8275088a0ff42014417a0a60a140408661010a01940bc80eb20ea05ec2eb904b01721a7c35187710eca1a5434486b3082e1aec37491e5012233dc034829b22b51ba604080b90d461d9436c869f0ee21bb4142806705f208e416985cd043d1aee0988d408bc31984042806502f203ac017802120961aec3a9440d80ce01946b986ad1ac235a46b38d5d0102111420681a304d6438469b440d8472034c043806705f2198405c86a30eca1b645a582190b9a071437440b5869601e403382f9016a4664356904b0bae1aa43568661010a01940bc80f722ba0ec4342840d0bc23784695807f007202e434f87710d1201ac8fc851c8bc31984042806502f203ac825915d00ce0be4040867101721a8c3b286b30e4a1482206c6ad0cc20214032817901d6412c1d8868500ce0be4206808101721a8c3b286b30ce21c8c2db85e102651c8e7278de68ce319c46aa440d9bc2352c723807f0fe90fd66fa8dd50b6e380a05ac34b00f2060405a904b0d5601e41a58181016a0194311904b076218b41fa834b030201e405a80852096175c330806502f203ac1d88685101a02e435187650d6610341a58079030202d4825880d0cc20214032817901d6175c1d886850e461faa406c62d0c460ec425c862b0b1202047268d4b1c8e447424c881a8e4708e4391856b16951fae6fa8d411056020489740b587621a140338d731ad2357405a856b0102019c6b0823901a62d2a1a5c07900ce0194330834b101a017c2ec91e91ace021483a8179018a03dc3f5480d869601e40328661104a021483a8179004203dc032880c904b473c03380651ac235a46b38d5d01a608e44128521095a34dc0d18860904b019c03291c31abe02046b080d304d635bc851885c869701e403286610696021483a8179004203dc406c5d9018a1fae07081908fd3370c8ef8d4a8d57068c0cc8d388baf03440698d7c881b34f4896813287eb14847ed851c869701e40338d611ad20acc04085f10ac635c484f80b583323562047d1f120b2375203cc06705f2019433080b500f2358c70a808502f200bc2eb83f500f302d4032866300f246641a586ab0d5a1134044840d0822458c38b407980ce01943308079011e02247f887a58822359c0178178811f01e405a818100ca0d2c04747539aaa37b46e98e410346072c20b86b50ea21b6c6d646bb8cc20214032817901d6412c03382f9010211142db8d3f02621ad43a886a5017203446bc408f80ce0be403286611ace35cc6ae8d690d5a01840408445010e46548d0827f22d233d46ad8ced018a09ac6b781c70466032416e866912ba17344b64079816a060403380650cc201e42908491011e0fcc0448411006200bc1b9901d1ae635748898449077e1c8439a86dd0506019c8a18d5e811f)))) (q (q (ReplayFast.packedGroup 6 0x9ac03e808d0326030438385f10bda158c2f981391b86392c15e84171a9603c405281cb21720882052c6611bc2029413f823505c60b7c4888912882f390c1d88193018606c46c381b71c8e2d4405c869f0ee21cac3f283e107d6386c722837b094a0f0a09cc08d0bda1c1c06086630cc204e48d0827f08660b8c0c6840505aa057420b4139827202342f885630bda1c1c135807d032602fc061803900f20fdc22e832b0a2a34f465d8dc71aee03c4023843901b202e435087730d7a058c0bd8d4d05be01da293c53d0a3114560e585f10ac61c1c0c980c30c3618ac331866105aa298c52e8221085e0ff436e86d906f6014c39a87650d4e1b9405c827301de0a146a68fdf0786402c2ad83ac88bb01f40c980bf018600e465f8de31af236d4023843901b211745a543f78cc610cc0c683f706560b521fbcde31af233e420c817f110104e604685ed0e0e02fc06180c10cc206c41fb9195234209fc14182df003a01dc03e8039197632a466d8cd3196a03bc65c82bd0886106409c43f7811a06c4383826b076201f403c83f70a4e372c0e585148a4f13ac1b684048a2b06c42f885630e0e064c8778d8f1ca2103472f43f78a72378c6bc85151bce14b4564434f8a7200e43308fd719b6334c65a852d16610b563308a6314ba0fec52c426b80fa02340c991650d0a06041358e0b1b723854704917d06f215ac16a8d4301e20d3c2db8dd702ae46546ce8041002a19d43b986a10e3602e487480cb20850d3e3118db922ca3854704856b0c56162457642d59b72459470a8e090ad6188c3158589025e0b546bf84eb07ee16dc6eb8157234205fc0c688d484d7188c04691650c561624060866104ee393488e826a84ef0db4274840484d729845768af306560d1c2e78de114ee20dc577418f86562e0209cc0412205023601c8661011a021c14180230272056c65841398cc202340438283004600e409c8cc302b7038c062413984d6198404680870506008c8d082670cc604e41d88cf506964374305815b1c96370c7268e43149a17d42b386691939056e331860b0866056c0afc18f223e176c2e68afc82b7395c1a7827702b504e60cf807d04d6198404680870506008c8d0862b0c46198c2c48139069610cc0af8e4d223a2b342788a9e82bf198c8d08433010e198413f82850506188c3158589038a099c0af91a104ce063c29489550a4e371a0c7c18f159914a62b58e331a0a149e20c8aa10bb62a920c7caed07f62a7a0afc07d1aaa395c1a78a1f1c8203c40af413984d61a14330808d010e0a0c011827f050a46848ca834b0272050c0c7836d22aa105e330889510f60d1c43e434b81ce0312135c08d0cc2021c141802322d217b20afc379008210640678095002a19e434c415b88322a6a09cc039199e00e465d8cd3197232a415e80410832033c05ac8e70129023631586230cc2023405a91b7033e067462b8e0b1b72375c70a8d4321c216dc2c48e0907ee15ac0af8b42816b04e46b181a304d602d469b4139833e067462b8d43016b43848b2408d80f242ac01c80b502b646dc1a58417011a330c7058db91c2a350c07185b70271144601c8cc30762018429380770092011c87f915511ad04e6078803919860ec4030866114c62b3c0ae8527111e148487f849102721ad43a886db209a11761168076811b01e4330832b011a370c6a58e4d039603c45338a630cd2176c72382210a421b741cbc4910e6a1adc09c408d80f20cac1cb80e3065619843da8a5d14c60ff427586710b6e0ffc0788dd31cc2072c290849109ce04e435a86b30ea21d9433e86e70d7e00541398163006a0234142817b013e344a20bc34b02b6188c3158589082e382c6dc8e091c2a15ac2db8aec882f188c0ad862b0b120d2c8db86610656174c1a5815b236e0cac311862b0b1219845318a610b6e374c22e8e40872f00e433088a119c50d2e0ad91b7016a01e401c8cbf1bae37846da8d3f1bda016c07180f1088a0d2c1d883970a42124427381390d6a1d4436d8d79019633e402380771fbe08b4200cd99038e08621cbcde70a2a19a456a434b8c56188c6ef8589072e13a4566415b8072198c383834b05f635a46588d6b00b6038c062808302b61a0a1a5c7070696459403083b10802147458f852088031c1c331840101c603140418433082e382c2938e0d1fba33f220bc66106561ed2200c0390cc2330c7eb840086971c1c01c8663197e378402d80e3018a020c3ee87d102b710cc1fd87c4816b02d41a591b702b643841d8841701c601742888e0b0a4e217c70a4511a1c20ec48db85110a5234545264529865619845c04511865643841d880e300ba198413b87ed018911962888e6082b7188c3158589082e038c33084651c1636e47048e1502b615ac2db852888cb188c31585890cc20cac23285d39b8638bc726856b14c1119619586230c56162433084650a4212842e985b71686445488b45d38c4618ac2c486611ba6390472d8e6507b215a458c44658656198423285b7169e19a48d744658c4618ac2c48e411cc213ac23245118a72144472b45299686057483c88ee8a2319841958161166214b46ca44658cc20cac0b08b331ba611762b48e64882f00e431586230cc232ec6618ccf19c60cac2db8b351fae43842c491ad19950d2e383805d0072198c1a582fb1ad232c46b58d5901c6) (ReplayFast.packedGroup 6 0x8ec6b84139827236e40468def056201f46bf819501ae09cc70a917901721a7c3b886c30dda19e41b3823705ae17cc2fc8e0d08ba3f6233cce0b1c2213ac70a8def0c56188c331860d0b02384c2fb881884e737bc6bf8db906ce08dc13981cb22fa1c022f3c5f30bd90b5616a834715491196330832b08c917863308de31a160cac14483611319101e57785db223d05662e68c66827304e404691cf033e01f4330836f02b203042038df51c9a361c1b280d71382295453f832b0bbe173c6f091d321690fd633083f5233646aa2eec661160e2c3427585d18b6e39820acc08d06de04e48e7819f00fa00e42038ccf1bea39346c3836501ae05642ee8e4704fe022c28e845d0d921d4435286f3017245342e8822d23b117766c38e4d033e01f43308fbb0cd202e45b88b130d3e05743b886c3037105666c38039199e016c1b781bf0106056222ec5230381101e04684e9080d0e5e0bf84e9114d09fe04386630cc2423413f4279807219846718cbf196a16dc195920484e7035c8934139811a04e404386610506073c0e28023003a470c05f85f104e606c413c839704be01da1cbc039197632d45bc913d06ca449a13cc563038a00c401191cf033e18ac3118db71a8203c411085850dba0e5c1e142738062008c3158623036a161409f83c282b303740624139811a04e46e18de1039637d46c3836501ae449c11d8e4a827304e42f685f30be2158c05f80c3011a473c0cf807d0cc20dbc0ac81b1080a11742ee832b0bc2011c03b822d0bce09cc6bb911106ca476458686f507fa415a139c32b033e01f40e590f30dba1b6439a87650d4e1b9413c827307fa0a1405c887701ae05ec8d88d388bcf473c0cf8db71a8243b487945e1807219846608cb506ca295222ec08d06de17c42028563239e067c03e86630cc20aa40c685dd065611742f08d7718d633da2f0c1cb0442072c36e86d90e6a1d9435386e504f209cc1fe828922a602e222ec6611afa117467d45dda39e37546da8d791bd60d9406b823b1fd5143633182a9007232fc3418cc082b3023433181590c2504e60468661027237d46f0832b06d60d8452a44e78cc22c1c5898e470a121414582850d161106fe6f08df50cc619846804139811a473c0cf807d0cc20dbc09c8db51b6e35dc195836501ae2c3458383fd09d602e46e5869f0a3a1dc42918b44827302341b78139239e067c03e81590a3a148429185330922177407081bf0656072c2f084e7008e101c2f38d8d06c2198458683fb160610a46c18b0107ca364a2f3c05b0cc20d9406b8b0d07f60ff458184610bce01dc2b1822d12b9139e29980390cc232d466b8b7906ca2c3458383fb07fa2c0c2738429195e331c58090e1079a332a2f0c08d027205648e7836f0a42147429185dd037e0cac2998d7d1bf6101c1b18661161a0fec58184291be22c041f28e00837f1474299852306de473c3308dd51af237941b280d7080e06fc58683fb07fa2c0c8e584291bbe376c1e68b00837f067c03e815d037e1b243a886a501720ff48c045dd8922067c03e86630cc20aa40c685dd0656072c33c85e10d1a33c414480cd132609cc1fe90828d1b1a0c19585e1031a19841b280d7207a2c3444b828907fa4554273814319d11a0e01c8661196a31ac6544679865619846be8cfb02fe0d8c44b45dd833e01f46ea8cf91af205fc0668365037e22a445386c907fa1dfa0b1c6a501710566046836f239e067c03e86610a5205641958163080e13ac6c7836501ae2c341fe80b90d4a1d4438691c882c7058c6fe4159811611340ac84068a53198c33082a9031a14a419585dd0bc213ac6c78c6b1a1917863308b0713220d941448cf08bbb19846be8cfb1bfa05fc275889c8a53375467c8d791bce05fc1b284eb114d04e609c8db5065602346db866106de35dc1b28b0709d6059c6e543f7887244aa0b1c4eb080d04e60468139239e0dbc1fb816302cf1474425852082c703740cf807d04d60cac0e585dd0d421dcc35e86e304e60a1443b852902f6059c0b180f1188d17762c48df71b12394406b906e8b1310e405c80db21e114a606e910684d714e46ea8d791bce378c1b284eb0a5a2daa09cd1cf033e01f401c8cd3197e330406d843901721a943a8870d033e00e465a836523910236330808d018202fc0c981391ac635a46ae8081057a09ac8db8d73232a468413f8283088a356c6768285003a010429480b501963562294c0391962104c20c8d6b1fa20b7c236426b9aba0af46b480810326030433087070be235c46b58563087209ac8ca91a10506356c67681c5046a1782135cd690e0e35ac21c85f10ac635c46ae819304d603646ac426b857a08fc86a4139811a030401c862b0c4619841358139198614a42ee85891bad1786067895c8bbb04e42948e151b72382c31586230b6e1604709856715d9175e7068e0b0cc633f4219818d083205fc4604529827200e4661808d017e030c06086610bda14a413f828305be174e00e80768a5304e470587071c1a10e404685f10ac6384c6dc917d00fa064c03c8165047e257213bd02b1c0d04e6135808d018200e431586230cc204e413b8ccf0a5237842c4c283006216047e645299c9a18ac31186610656299c53185db0b02298228ac6630c16395c6898e6508322fea232c5b7235511760bf887a882f13ac0b084648273)) (q (ReplayFast.packedGroup 6 0x10e405c86a30eca1b646d08221038a072c1418cbe80cf02348cc80671ad246dc8f48d670882063c6b08d632332357c15c8039196242ac6ac819901ae0d940da822d04b245d482441b59ac635646b0836506de017c8188d612332357c3318d5b054e0a1c47e82471ae1063e0338d69011a46648db91e91ace0de42208d631abe0ae485587071ad635c41ea8d590332036405c86a30eca1c746d083b882cf41dc15540ab8236461a033c08d233242ac02f80390cc6019c0558cc31c1637bc6eb81671c2a16dc0c780e5036a01dc024804b008e43fc153912122aa219a0dace152332375c6f780391986198c12c860d1c26367415385f7050e273a0c7c0ab1c1602348cc8dd72156019c0b38e150b6e35fc6f7836f0cc6183c70685f906ce2dea0b3cdef1afe035c0ca80391986466404791e9076e38241bc80b90d461d9438e85d90bda17c42f985631c260ee41e78e07009a3f44116825916ed02ae033836f011a466401c86630cc202ac6678df51b0e37840df836506562c4c58684e702ce39342e7860d161d059e023919900be198c8f485d90bda0cc47e78259054d02ae033836f011a466402f86630cc2063c055816701ca06d4195827700ee096415383f508ca36546d98287207906de0e68210836b03940cf836f2332023c855805f1baa37b46bc844501ae0d940da804700ee08b412c8deb0bee2dda0dacd79031a0e5c67c416781560234033836f031e067c8cc808f0c3618ac33181b5036e0cac13b816704b20a9c2ad826b078609e406e8348878710e42228e568693198c04180a310ee10bc0c5837b023a0eb213cc663011a4664033836f031e059c12c82a7045a02ac0db819f011e42ac13c83f508ca42242f0426b8c36198c15386230cb608b4855862b0d0a15fc13580dd10ee062c311862d20f2052425a852684d718ac30d86630ab610cc28a82790b6e263a0b3c08d00ce0dbc0c79199015606dc1958277036a017c03b80bf02cd06de331860f1baa37b46bc8de306ca17e42748b6e836b09ac20b832b1bfa363c1b285dc81570234033836f031e067c8cc808f2156017c33191e9036e03942f685f3015606d419582771f9e08b412c8405054e0d24198827984f20d3c6be80cd19e10d3e06b80cb19f50d2622083fd240d0cc607286230c5a020c43b80a3031641e42308149066109e605c869f0ee21a5413c8d7d1b3633ec0bf80410516024213cd121223109de33186610092011c87f804d22aa10d444e889f07f6226a0dacdd51af247546f580d701721a7c3b886ed23b208b412390cd1b3102ae2f685f301ca067c1b79199011e42ac02f85290116020c06281b5080a13ac0558d8f23d60d9406b90b5050a441a0dbc0670bb1063e8cc80390cc232fc6608cb50a1a0cac13c836523d22c3458385d919960fec5818cdf08522c041e78cc680cf023402f80390c56188c03381b7031e330c12d8349031e382c04691991bae06dc70a85b70072330c071825b1afe017c83b85d6831f06dc033808d00be00e43158623031e333c12d827706930d242bf8227003a3f4213bc18f0072333c04681b704ed0cc625a851885eb418c6ca418f811a019c0db818f04b6017c17a834901c6096c198434981c6198c03b8019003e011c0268cf5078610d428b846a8663017c31586230afe174c11342f5811a06dc0c782778cc6182c071825b06da0bd20c7d19900721984671818f197d06de046805f00721c1c8f485ed0be217cc2b181b71986382c1db8e0d02ca3824709825b01c60de41ea83b90e321dc4395845b082a09da0dbc08d00ce17c42b185ed0be647a438391992156067c1a48de11c8606dc7178e4b057210ec1ea80b90d3e1a8c3b887650e561c7422f833107790d260cf808d0be2158c8f48707233242ac1398138819f0d246c480cf19e10d2606c80cb1a1509ce071827184b6058602f85d3044904e601c8cbf01de334c6658cdf057210e41bc83d521f5019e04691992156017c01c8c5700ce330c7058dd71afe384412d80e3088613ac09c8e150d3616dc2888e091b9e1c9c3b986a10172032c83b8cfc827338442218039198635fc8cc870723d238340b28e0904e214b405c86a50ea21ccc28784990926350c0a38e0e80cf02348cc866100ce361c7238de1065604e4726866906da0d8c58941398072333c7238d870c461984316870723d214e47218b3f0a5a2cc42848b2f095e051c25c4067811a4664033836d0272363c6f3832b06c6177209cc4eb02720cac0b085dd06c6365209ccded1af219a41b18b7080cf315c04691992156186c31186610e0e04e407191e904e60d2412d836d05de0bd414285f30cb60d3c03380d91af2363c19584eb16722c1c1908930869f19846c48e511bc613ac1958363160d019e05c86a30eca1c7435087730dc61af434f87710e56186c311865b0cc2019c6c78de71cbe38e41958b7f07aa0d8c58883b90b3624b2033c4eb069e35e46ef80671bd50d3e1958d6d001e05a21a4c2b90692379c6f184eb04e109ce22086ee827300e465f832b069d023609c8d5d1ad202040468d63239e358417d866106de35640cc836501ae179c8db8d73010e111405c869f0ee21bb4139904923b20a142e68281038a25722f3cd631aba0bec2f3837787fa0dda2f3c0810bce035c0cc80b90d3e1dc4376827323b119e62b190d484e7) (q (ReplayFast.packedGroup 6 0xd9c0aa86d7032e020417c8661056229c452a83fd21820a1413790531bad02d60b3822d00ce01940b2808102aa0be41b58663080a0ff41fd80cf2332096404782a7027205d405a8d751af20d841438976816b068c047815505f20dac05a914b017105d63308d7d04ee375205cc1a3017104e60408174819f019c0aa82f900ca0dac20283fd02ce08b40b28081010a19848e781bf019e04e40c981ad02f2063c134826b211602e2135c1931aee34648d480ed217102e633080d706ca412405c8a550d4609bc3b28d1f0d660292134c05b0c46019c825806506d6198c316914b04fe10d40a482e50966467c8b2418f880a13946fe4179a09634e46a080d7208904e6825815505f206fc8e7840507fa0bd4042861b0c5e18ac331866120ea05e401680eb01ee064418a809d20a608542ac8429031e068c09890bf0271063e13c8d3e82cf019c032816500ce0bd402d8167017e01da0c0c6631fa210ca0b3c06705ea016c042866120ea05e407b9023032105961b580850072330c660816705660d840b289130cee08dc65d40cf86de059c040822d02aa09a48e7840507fa0ffc1fd81750346063c05f81811afa35dc6ba908523521b7439a86a70d0202e406691ed01da033a0c0c1a3239e02d48a5818101ae0d9405c90490d3e0a143b888770d8605ec0dc40b5869e09fc05a83652242412205accfb1b36375414580410169063e8e78175010a19840bc80eb01ee063c6bb8d751a32071c0218219002a461436e418f8cc202140bc80f720ea05ec0d191cf0302035c1b2907a830336dc6908d9b038e41ac0524175a09634e46a08d3b0332035c1b29049050a0a1c8298d3e82cf0204116815504d2412c01c8cc3198232bc15981a306de2de465a816506ca414c142837720910596040904b007233045bc8caf196a068c1b28165195a03b40b381ad19b6110c05c869f0d461dc43b286c30d66070409985030809059e01c904b195e020483a817b03721b1c36487650ea21acc352813301721244221852119b5059601c8cbf1982198c8a580f719520aa480e8289133206b42728cda82af035c04083f70a6241fc34f41398102162405c8df701ae3622052c0ed0261019603381550072019409c822d1376096c0528cc28273019402f8067007204e466180e305ea01da09cc0652332017c03381550cc60db40ba82f92062089415580a5003a037c03b40a580ca466401c8ccf197e02942db8ce281df17446f340cf80860052052c039196a0664040919923d21c1c6d0813880f300bc00d83ac80cb019c0aa82f90072029436b8cc31c1636e46bf81970102033c116825d1b3a384c0e3807904ce414c0ab82df019601940c08e1522f2159c4ae4079810236e403c8dd7209a16dc36e8e150e6a1c1c3538e0d02ca1c2a067c039198635fc8258623010a186c330862d019e4684141802d203a05dc0d681911c220db40a48e0f0cba14dc2598fb30a562b7a067c0811afe055436b81971b720be403c8dd70b6e38543838e0d02ca10e405c86a30eca1acc36c818f0261029603381550c460be4042862b0cc203bc07180a503020e5c1b6858102ce414c8d0828305be00b40e2901d02ee064c0d68191019e052429b846e819f198c21980cf037e370c6c38e4d1a0e391c16a836300f61c3c1a841678c36019c825862f0c4603bc1cb865b0c5602942c0825d06260db4116818102ce09ac172814f05de370c6c38e4d1b4e34ac7258363061a159c4fd42efa096055417c861b0c5a19c40df81a305de11841e18191085212342718491026e1ad43a886db209a1002172c61b0c46196c315858100b6055417c904b0c5a03dc80e81ad029212cc29b83c705ca101c2db8d871c960fd472244078c36188c32d8d951cca396c1fac3630cae2da2135c62b0c4603bc2c0862f0c360974189822d01c6055417c826b07ea370c7268da71a56392c16a830d0ace292a1fac0e304d6412c0aa82f90ce206fc17783c30322027417943c383460214330907502ee44ec0d6802f0d6a3f343a882e50db64132135c66322960aac17941678302019c0aa904b05f2198c0b382ab229609ac8a88d871b4e352c695836301da42a21cbc06701de0bd41a4c0e30663016c03b42f58092021433087da85cb0b946ef42d58b9e101a0dfc1bf080909ae04086710786068c16a85b71a6a0bd4076826a85ab068c6da8d791bda378c6cc8deb01b2159c11a8b4a84d7020433883c32175029603380ef0e0e0294116825d00ca0b7c829816786da019c0aa82f90cc201e40b38d8704ee37820b3c4052096055417c866301020ff41fd816704f2068c135843322960bbc82686dd0e6a0b52177c1a31aee34746cb919d06c642a216ac6a70d6e02e409880ed1a32036469642798cc234e413bc36314aa09bc4bb41678c56186c331855b0c46196c6da8d79229e378c6cc8deb01b20d8c0e3895d14fa163453a40a58e0e019c0aa82f9010a198c0b38267234210cc2f6836d080a02940dfc3fb04d502966e180a51c95059e03380ef01c6016c33181bf06da059c177426b85aa29aa0dfc06701de06d60258fde831f003c6d0822081df055417c80850072198465d8ccf196a0af40408199011a338c22285b7197e414c8ca91a105060a1465c8ca9005a032c02080b5203a0fec0d68ad50cd2336a046c081007219843838cd301de) (ReplayFast.packedGroup 6 0x1e9608d83128eff048c18947798c520c4a3bac0f702e11dce2e7866c8ee30e0c1cb476d8a7a14dc1b886b106d91dae2a985110e950ebe2de8612874f0e9c00f83ae8ecb0384051475f80a610943aac37d07511d4e319833c8ea3193c803474f85fa0cfa3a6c2fd062d1d1e17e83128e8b080417d4743878e18ec3a0c62b0ccd1cfe31883c706ee01641bf83a88e7b11cc1db4737873e0cf239ac63f0ccd1cce2a480328e630ba41b847278c7604e2093c12706291c962a4854700651c8e09483168e3b04741db471b85c60dc238cc63b0ccd1c4617e82e48e1f04a417d470d8ed61d2a385c46701891c0619b917684eb1c8487c89b704ea43f237fc081088a123a1a9c32b06a51bf6713912920bd1bd61bc83dd0ddf0ee4375c40900d91ba60c280908dcf18fc31d82128dcb00f4069825307d201b2371c6e31cf6032476d46e381a2032c73746dd808e028236cc6070bd51b5e2e384348d4b1ab417841bb81221a940dd46d5834604c2369c1410942054a367c20f04220bfc18946c98c32199a289c4910a251afe2b885770c6d0e1e1c383850c6d0236835808c8d7b17741d446bb80320cc235ac6090ccd1ace1aa80c48d6306cc1a546af83660312356c5bf0ccd1aae07a81408d5301641d446a7835e017406240938376024c352d11b0d891a8e0258330821b010c186810c8d4317741d6469f806e05fc077469b8436004c1dc469586f63f8a346d069043d19762b185ee86b319741ac4685826600567f380148d070dec24f8fe28d0300c41d5467d87da01c233cc6390ccd19de15885670bee3fb410d4675895a0502338c3750771197636d83ff0645196e06e83308c3744dc03845e781c210a405145e186f60eb22eec38106fe18da151c2a30ccd176632b83248807017c20145d7834241c22e9c0571fc117460cb90a48b1301fc6b6456181aa45122afc43d0fc9157615991d88ab7110c874455980c20d2a294c1970265149e03d90ce807300e47eb409580f602520b4c07d02d1024603d8090812701ec04945158eda1d02288c76d0e7914363ba86ea8a171d943a244e78eca1bf2272c7650d5d123e3b890b6891b1dc43a7448b8ebe1d32244c75f0e8511963bc873e882f1c443aa440f8e221cda206c7110e61101e39a8746880b1cd436944018ea21cca1ffc7510dfd0ff63a886c887ef1dcc1fb43fb8ee61b3a00ac67d00290fde33a801481df034407743f581e2426a1e4c0e508dd028e04180a2878f18ec2ad43178c7e0c5a1e2c05f1f85089602f822487870224207422b80be08aa113c05f044d08a602f82288507021c141427d810e09f213dc08704f50a0604382808677198419d43b78c7a122a1cbc0610789050602e81408143020c050409f8106027a1bbc63b0ab10d3e31d8560868318ec2ae433d8c76157a19cc63d091d0c6631e8488862b18f424643138c7e0c5217dc63f06310be631c865a85eb19841a042ef8cc20cf2172c661067105ce042817282e302140b84177810a05da170c061078d019e1f9806685ab00e487242a98c9a401a13fc63f1fc909e61c18fe284ef017c7db426b8072336a134c03919ad085e01c8cd2837f00e4667418f8072332a0c0c039198d05e601c8cc082eb00e465f4167807232d20b2c039195d057e01c8cb082b300e466f41398b86199a077d19300d1033e29883ed227102e615980d706ca0b42047d0c90dc502360cf901280ef01841e4406780ca45c4032866106ae019c8d09067031a0b8c2f682e121ba01dc06782fa80ef0194330835700ce419c17185ed21ba0b8404780650cc20d741ab806720ce0b8c2f682e10182460c00e82db234206cc01c8fd7030243740af406780ce2b3c03382fb00ca19841ae81af0366064c01c861b0c463f5c62384eb1b96379c15b901314c61ad40ae8751111e1b6c0c5811b209a05244f2865d063e2bda033c0650cc20d740d9819301820d5c81c903700ce023402380b901de46dc2f682e900ed02e6032866106ae18ac31180b900ca19841ae80c10326019c0468047207240ba077c19301020ff42758d8f1b96379c07782b703961c1c2f88e511cbe158c206408d80ca19841ae81b3032602346ae8d591ade357c8db8ced056e428c6b885f1019608fc33c408d80ca063433083570c56188c09c808d01730ba42f680b8811b01940c681390cc20d740608193035e019c0d98357011a16dc10b87070bda14e41718159113a09bc43141598c4618b48aa816502b20524259408d811a35e20b2cd8f02fe34320accb2d04de270c4df8507136904e6032866106ba06cc33183fb09d6363c0778d0d0e0e05fc2198880819f033c09c815d11ee43d447941398cc22c72067cc6d1032175463140b98b020b84047c8190b9e0562046cdb519f205fc42a823f1bd5019e01c8cbb197e0adc2db808d19c5019601c86630cc2019c0aa806506d60be40478ccf1c1637d402d836114aa033c8cc8de104de02e415482a7008e037484b40cf811e361c04780651bea45ac6e1836b00ce412c6a58e0b06c229fc3308a550f72068c159840502aa0be406b80cf1bc2414c14290c10a16177c7238e4d035a470a067d04d04de428205cc661016b25dc4ba83471315023e040806702aa0be4032836b02ca059c11680b50dae35fc6f78197017236e48cc8259011e375c6ce85b7050e38541db90c08173)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40142f84733869e0f1c1d1873286d70ba41b54a01899e280268dc4f511c9320e27a8c829a330ba43074d1788c214e268ad00106e1344e230860a9a230bac06249758b4a25d2686c62905f10e261c4837d06ed342e46784ff17b9341e55a8cfb99f627625d2c1fd054d263e1a1836a92c313042668ba4926316c42cc89608e1b24c4386898e9a0b0c7c4934d018cb225643228ac699fb0c7c49248b78b3e169450647e18b3e169445b47b799f22ba2093c3a1024d1d2e3a5851112d91eae3d587e10f6d33ee18e8a6c99f30c7453a4cf788f200ca67ac6610e3133c632784ae99db113429c456f846215ba674c4d9095d338e26584cd1769263e2c9898e99bf16ac32c4cdb8baa164c8144cd7835203f40b94cd38e92333e3ac85fc9997115c2fe4cc78c8e17543354cc1998230ea661c64d0afd33062ea8c32997f173c2ed8bc498f7173c2ed8c7a986b173c2ed8c34980f14142838c06972313142678b90997700cc182847b0c6d32e609e84b897a331c464f8bd118aa0ecc2818fa0996b01641d646ab8d5605423f0c31d0fc130e62e68c388adb0ecc2b64cb18b9e167c5b14caf8b9e40a2336c31d14f1122e245877d0cd920e62ea8838995b07541414ca9817e0a0c0168170897b132426584bd174d32766c88e5d0a5a394a637c64113d531b626484cb141d06ee06581ba8da706c436940cf81aa033a232c58b08c9024e0658092965b191c596471f81aa1c7a430c23d10c127ee15989fa901b036c40646eb81aa1baa5d7c0d721250d4e15c8352811b0af40464677847619da58cc44d175d27461ee8b18906f06844e846e98b1a20da01fc03f0dd1162615c85888abf03642af455d81ae1572635c1ad0a391fae07187ea98d3162c3e24c6783660d6a293c0c90a4d31963308177005e41cc82f81ab00c9218e33080c3004a417c4314b4f835a2d3a32dc0470cb5318e161836e98bf0b0c1b84c57839a089a625c7a700d5311e12b90328d571aac0a946ef850e02e2339c6ef0ce52fee0d9851c9383072c4e04bc980aa04b245dc4ef09fa13ec45d489b91363c7a5bbc5a116ed2f0e2d085950b56323a5d7c3d7167d2eae5d5918f17912eae2ea85cf17852e065c085930b5a24fa5c0c9430b2e2f1a5bfca09172e042c4594b7b96ee2efc2d6893c96ef16bc2d5896496df0e541c98934949f162c2d0859f178d20be5df882f177505fe834813681e303c40bf80cb149d2db60e382bd04311b7606e86dc96d306b43ba45dd8c6e17742a6c54d00652d8e3208fc10cd52d4619f835c969f041480d4b4981a201a2527c19706c6293a5a2c1cd0455119629f87c50baa11925a1c053013d2d0600f8fe2812700fc049422f838e08ba28dc5330a352cfe59f83e307d23e7a59fcf8907de3e3259dc3e91c2d0fde03f81cb07ed024e0c2809296730ddc59bc63106292cd6030805f0ca2161258cc3d516312cce010801709ba04b2597c54506ed2cb62ea856c9643018402e86310c4a12e258fc2b721e52c762e08666845f08bc52c4b1b832e0702033c067037d2c661e78e94962f15141e345878c62189425a45838b0e18942c14b15832e3ab2589c1971e2d2c46320866a961f0af43f74b0d8b8e027421b4b098b7e0f0a377c013000a1bba583c5bd06ed2c164888212960708848348132954b005c01185c30b8e08523a9c7531fdd2a7e27a87c694cf018402f89958a8a161238fc68f0e3e0f5c4ca4a5985622572339c6730435295608180f9031529360e382bf0435292e1be83c2943f406411249fb86c2094416b49d189d605a24e7c1a50f5102960d180a4938b02f405d837d00ae00ca4e0c2b704410a5e14b89bb83aa09f24cbc63f1f89264e0c6819101ee406a4c8c6610ccd263e3218658931b11d41d54975872625b62a0855292b3190432c4955831a062c02780a28eab0f1c1bb80590ea91dae2e785410ed616e2499c30102320c5a498c5cd0a8616e2149c1e5058e0a4a496c36b058617fa488c5c50ccd23f6288875a91cf046c43348dd8106021c2e2820705551ece3d9810b0f311a7e0ca869e91af138480344d789ae1d4246acfbf0cd9230610088a98c663fba44fc5bf113d229e27f84f3100d2286268873c913f02240418461086522762a0855490c70d7403247e78fce0d1c3dd46f588821bd242fc083010a217c431489b9e0e060c776485f90be3c040c18ed490c7218c78c489985f6225e0da837090f713b43c847d18fa221dc279878490ef020c042818c90cf020c042818890c73bfc0c28ed090bf05f40bf8eba90bb16f43334857839a095c11341dd929a25141c8893683b7076c0ee863690ab0204221848e834f0af40d390fc908f047c17d4845809e037c14b80a29073191c3364295852a073e0e78280849f093c747823d1e99093e1288237049e3a2241bc5a50b3e2f12417c5930b3216345de47778eee1d9a20cc419082a3af2415c5ff10531a1c3b746eb88760f5c37583bc904f0f5c1de48258af608aa04ac04101290b4607680f11d5d023e15782d1011e345a40dc4490aca0ee204ac419051a025486582d290330074198480d8bf20b5a404c1a901fa05023fac49f05c11fbe0cb90c5026d1fb619b82808fd7096c17847e984de173c7af47e5813a06423edc7db06e11f76270865e8fb71ac429e47c58a7e1552232c56f08ca1ce23dac4e10a6d) (ReplayFast.packedGroup 6 0x26bc6f88a111bce284e8058a35145214246588a411ac6284a6f6d00b1bd937c65f58def8f4a26bc50e4ded9452131c5034de79bce26bc5f58a449bd70e6418a4de7935e26fa508c9af0cd628445214de180620842508cbeb181126be2768a10930f23fc39889ae8d9b103436648fb930e1cc447d4c2783ca309a508ca11201637826b4c54103d235a45434d3b9a7625643b4873b12ea28126efc90b0e6228e2508cddf0f4a19ac6f08a1115aa378c6f2c4c51571378e567864112fe28de0f48c190b3e2b446b18aba942328ec51b8a3d17d232c451c8d63142137866ef87a51842286c567897f0c8215040f48d691b9d24263988908934f131426589a69bbf13b43358ad29bb7191455c4dc983e607fc0194d53863a28f2665c9eb063a29fa604cc09199534be2df8436999719ac6a64c8998ea13d46174c7f94e20c744ee474b8e9616ea63dc4ef1591309e2d38c18851f099c1474c198cb23f1c44e4c098cd634da46ac8d50ead19ae3358ac909de35f455549bf9a5e309a4d5c9bf09de26aa603cc7b18fe3222335d011090619ac6be8dc88cd735f46658ddb09da13d43308bd31aa6301c6a081e9181219ac3bd873b200a31a460c4ddb9afa30826b7c4f5187d332e3308d6f201e2fa46658d411421332e2768a37147219ac2e7877d0d0e332c5024d6f9ade0bf418981291841375e887889c9bab077c18b4ccb8b42332a335cab90c9219ac2e78ace9ba713d46aa49a989da13d44d44b678a0a2d9a245c48b0b7715042dd4c0989ea30226e4c4f51b91373e27a84ed1725372e2768a3892e313b44b848fd91fa180a50dc4f5143537262768c16943713b450d4dc78b92199a6e1c51d0965370619089169b7b080413f4db987e640826dbc8290c0536d617e87a4943b28742778a34984313b427a8c209b670b2c2ff4c7f8b9a31fa241c48319e22f4a6d6c545068136ae2de8b1697c716f41a74bd397c62f4a60ac73112392f5600e803107512f4e5ea84f709da2f4a5eacbd509e230526d3cb8309ee2e526d2c203069d2416482832113a536863218aae9b3b15240fa833c9b332b7c2648a9298db0c7c48c4b619b322d82500ca01141e290c2648a22940336746368a009b3b281c2668a1c9b33133c5aa4d89955613345444b91933e244e18e831f1225130e0608d88897f016c02e8150897b12fc25e8b91098530262768c1c897f30246cc84be9b37062c404814e9813302461284c71729366626084cd174131367f18582897f2ee425f8c4c898730442618b9e9b2f19043218af29afb047426f8d7d076d28ee51d84c5144d36562a185cd0b7535fe32289da97eb17b42bf4bed85fa2fae094831297d32fa451e850314652fa62838505144d2c86061851d16412f9e2e78b62942313dc2768a1097bf0c0c182803296bb064406e814c9623115c7dc4abb89ee13b454d499f92520c6c53e485da0be10d2402c6451575193e31d885c8bbb173c58844838906402c28c44d389be197a241cbed133e0e7c3278d7f16ba33d423484ed09ee0e941ce839f0c7619845f58be9100a201c5c284d30b9e115c5ef850709863eb47d485e9090615143268d970bb92d764cf839f17ce193a4cfcd991afe193c67a8cf117ea2f9c2e78d950a0e1924335877d0d0e13dc4cf8d9b0c01267e27b899f05860b2c1b88b5c9b37115c5c24d958c2a365427b8bde9b3313b43274d7f8c9e33d467884ed17ce2fd42e78d9909ee35fc5b185ab170935fe2628d7e9b33141c27b8d7fa0162f7a5fac4f717d12d9e2838b6697db33c45f6464f9afe2b22269c3a5073a18ec330847317ea134c39e81171b32193c01983030c6d36662a283969aff33c46bf4d97860a18da6cac47309a60c626c9c5d50b2617f26c7cadf063a29ca6c6cfe30b0936260d990029b0f170c1cf83769b0b14243354d83959235fe2788a9c965f170c1cf834e91c3170c1cf8b2e919b238427a84f91199238661184fd11c133c631d8cf0983713d42768c1a8bbb198401983030bb935f6313901697eb11cc5fa4d7995b635de2768ace99e3170c4c84be789ee13b45f34bf589a633c230ac61509e213b45fa461598b613dc5f5430f8c2a0c3a6bacc6109da31d26b9c5090a0a3132509ca1309e228d26b7ca3d09da29125fbc27d067d2fb65fb84ed09ee2fb26b6cad709da2b2a6b5c31f1241317608e831497ef2fdc2788c5c96bb13b427b8b5c9ad3169426785551acf3f1c32c4d65823a2ce26b1c63d1ac316fc4c84d5f87d60f941ec8f889abb0e3418a476d89ba1db26adc4f90f2d2fbe2a481f5078d23962de8b2e91bf048401948c591be231427b88e491bf13fc27c8bf4917b237c27b84f91179237e5f784ff11bd2ffe63b84f717fd35662de860a871316f41c483c29aab2aa42768aaa9aa726a427689aa91932a5c2788aa8918f231c27684f31191231e60a84f9118d353e1ad82e49a9b307c2768c249a970b7c1564d4383d226126a0c5bf0cf134fe2e0899099eb16f467a4d2389fa348a5f2c4ef09f62f9269cc4ef1a7134f627784f5159134ee2d28a049a7313ec5084b6b9a6a2dac69bc4f509de316a5b5c4f509de0c745b54d3589de13d451a4be389de13ec27a8be29a5f13bc27a8c5c9a5b00c413e4d2b8c3218742bf4d2989323b1a693c4fb11891c8620387209a4713d44444d21863a224a68fc60b1a3b)) (q (ReplayFast.packedGroup 6 0x47426e853703122d3c1db415f84162122055c0ab02be19e26bbd16702f135b61ce847506290cfe0428087067d33e60448cf88c1f15243e8860e989b05e48b3806493fb27f46264b7d8cce2df40c64d69817e11aa6a9c05906ed057e0af85bd0c76199c0c681911a77455c1b64cfb8356406a658c863031a06440428cb101ee455c02b806519f30df40194ccf8786151c1be833c997304cc004848e964703b4099474385c60ab20afc15f015716f431d80ab0ccd057e2de874302be18ec2de866700a232e41c4806516461c6c0514cb982be18ec2de866700a2196c04e820d006207341b8905f00cd32c6018802d20da318e82f806497d704a418a8b798c6a0c4a585c11d14cb137419c41679b12133c0b3415f99ea057a3a9c0bf0a41175e230876482bf29940af80830b7a18ec2eb875300a2212443186668baf057c2de834f0bae057c2de8051041a15241bb4b01961616645804b218932228a307c6250c6232e43074a67a036062a532c0310bae007c2de815f0a8e0cf410687a50c5e1cd249dc0df17d51a9e190892a8baf16f431d809d0bae199c1e1835700c9183e59080328baf057c2de8547067a081c33c429b8a322992135c62914ce2f7a0dfc93709ea24ea0b3ca831512132c549416588d6184a0afccf500a6196c04185bd0c76183c58b8165012e07dc151815f10c60e7401980c5022e2d820b2c5e718c5057e3af8053010605ec31d809d012e0a6c14e82a307523fe443181bf00ca05d4836817906f6020435386af02be2de4157818f02ca09ac0b384410bad21267e48c09109131ee604831294fb244c53e4c63a32e184a52bc34714ad2dce5b98b6498bf0dec6044b7389ea2dca610c6d3029526fe61089be9893040431b4849822a0c4a307c849232e183a454c8a9078d309e08a8032982b0df482f4c0985fe0c04019460f909216f42f885e70c1d2fae2f8860e8bcf014c2f34bd183620542424c849053a16f45b8c5f10c19212604e8a4b109124162838c48909316f431d8905023a21243334b6182d6062a424c0651092062a482c5bd120a0a9c029809d0cb618ec1d48031044e019c333490596c204744824b6180a602741d48b4d80620a0a5a3cb4d0bb62d1a5adc0650ccd2d5e7de8033022e0eda532cbd11915291604e8432947f046c17d499f9402267c18e8a3d9b322ad24cfc99f16b62d942648b72933f2d8426684cb16b125be6cb865892270d1c532490585f619e2127c24f04aa094411f8e8481f303e407d86369003254427d894888a311444004679898619e2400c38f09923e4233cc99f13d1130e489890488fb120c25d896f0cf211f454784cd156111f609384bb0a6e130c29e896f10ee11f426687c7060911f609384bb0a6e130c280853d12de21dc23083050cae20043fe847d0fed28ee2e78ffa8cf3120c25d8a3b12de404433c4a3b824e12ec29b84c30a4128de230853c94231bf4219447d8bba11f43bd873b12d925864b08b9b098e30324fec6510b01270e7fa871092df1984093863d0cce14f429b842709860c64239896e936b20240c5496f8a4214da241c48312de402c63d4987817e0d6a0f3c1e903ce240a4b8c629200d25be09384dd090520d641a8a509077163c64d47b58b4a169c2cf8940890725c441d8483138618844da896f1ac21ed24b7c2fd0be627f44b7831f130d26d641d89c305fa26d24e1c83b0906270c5088a1392fa13bc4bf4a1193fa13bc56a8641184e30524fecab70c82309c3988918938720ec3d289b58906270c27789b4938725f455989d9156e07a42cf8641183126d65688ad50b3e269e657846313030d0c63147b589de1ed241dc98110760bf44cc84829303120c41d82fd19f520ee41d8971956213bc567483b930213bc41d848313021e946a9831d1a7520ee4c0883b090626043d284ef13ea2dc40f4864112e230624c0c981090519b6336831d13c919b633689fc933313bc63f49818f4a33ea4b8c5a516ad20ae2778a388adb37247f744638b9e20ac4ac4395872a118a26bc5cd0ad9120e24184d70cf123ee39d8cce907f0fbc65b483b89de266226bc4d7024d120e2418805900a13bc2788a96900b2aa43dac4fb1535120e2418678898705b4261467995a614162778ab48907049c241816d0a0919ae62f85fe8a0b14843da4483824e198433c818d0856138429e446387262e3a182c4630189049e09384831ad90c0e67c89e0824f141456d88050c6a23ec09384bb0e39049e181812711f614144c081e915c2360c3208d631832167c56e4303824e23ec282880505fa284c52241278cd61414402863511f620ec41f83050606049c30a48fb946a14166bb85052016374a418c731120d141641889710a0a23ec27689b5138613146f148fb89da376c6f28a368a0b25c450888311476269c4bf898b0a0a32c418f88fa947713b46ed8d6892e3201417e8971100a0bf450888310cd613b45f48d7f147628f46138cb11bbd2846418880505fa26be2768c7e906b168450748318cd620146048635060a0c0c2768615106a20c4093c12700660e6462e4805935e2b6c51f900b17d626bc51f8a11130207a4402859f15ba358c6c14805900a306425d8c7b823a366a5f5c9af0cd62b7a2a6c6510c6e152c2a64a3f935e28d663d8aaa942326bc6f78a1117d628fa508cdef142226bc6f88ded1bde) (q (ReplayFast.packedGroup 6 0x18f470e8cd11c6201342f045358e6218e431e863f133d132e31d863d0bc112be257807508ce3342257c4cb095e234c704853491a7132c25785370a2e1c2a40fc6390c7a11fc5cf481d89de2eb240bc81708fe1ece31d86390c7a1eca40bc63b0c7a11fc40b85a50b5630b240bc63b0c7a2e5c2cf8b9c8f6730bc62085a1173d132e08486390c7a18fc43387b3102d12be30c861f00ba018425a410b821218e431e863f0cae28c4608810b11a618e440e863b18a2207c25d863d097a2e9c2d085370a7a062c62981ad0e1512062578481126d12be31c84af0996241c4a984cd1271241e31d8639120e31442d48ba6920f18ec26685a71745132e31c863d1bee3042257c4bb126e12bc4a684cd099624dc31f89070216213a4a6c4af0c7212ec49b863f121e042c42d84cb82121322257c4bb126e12bc2d385a9021218e431f8a0f021622e4264c1910cb6054a257c4bb126e042431d86390c7a18fc25784cd09920fc45bb8a4918ea324c08588eb032214f432d8461074e3312257c63b0c722efc25d8937021218ec31e863f0996166c257894d095a2dfc0c8865b0299382628b80c4929b12ec31d8537176112be25d81090c76187430c863d0c7e187c25a84af00ba06c45d88bbb16fe16140c88e0901c214f249bc63b0c7218f449b894d185e16c45cb494d8c7218f42d385a9173d24de31d86390c7a25344a885a5126d37de31d863d1816169c4a54dd781b637da3b9cdd70ee538ce819822503ae3fba717c49f04f138b607c80328d0300743404e238b8a081c58b4e1f83fa386e2e283c691fb0e7c18c459591fa155a26bc59509ad38660ce81951ce9037602380dc9c2701443b24e1198c60df40324e0f92ea13346b34b738b8a2dca6abc5c3069d33be230842e99d70af410f41838ad209d20bec17d1aae0614675417d830605f467741e592ca243c0f4890283c7078c0f28a489c1b16a46494e0b8a7a14dc0d8805d06e21f441a54e09818a00a4112425384a601c2703c2390021380e01583aa9c0300dc0208e809bfb039c2364dfb817e11b26fbc2b5208e2032047c1c9050e023a6fac5bf0bd937ce07183709417065c50581309be30abc16b4def83aa08926f6c38300ed379e073825b066109d613a83b9001a004c4ae45e5889617926f2ca6b063a275a22dc43908b534366868fee918308042de88c1078d378e604803302220c4a6efc54b078216121c0c5bd04022fbc7ea83c7062e0e0402b8111006512ce31a8629096531a62e788fb113924b62ea87c518d21cec1a187591259376e09182fa9ba7167c1c984cd0aae3f1c66f4dc38b9640a23bec4890ef931a641c910f18d1334e13b825e8e07036c21e90488cd7173c320836d06861dcc3be86870cd50cbe381832e8b73334c2dc4da78676188417780871322171c801441181b610426d2c259206535ce0ce81329acb017402d8d72953f35fc3e98a9f023a35926bfc05d00b6052a6b9c11d02951e2e27a84f90f151c161e88f92865b1c141964d6589f21e0a6b0c50102c92d6e3b4838d16b5352e02e805b1647052c09184e288cb191c232480d856a20321a9c19f06a51b5e04e86d6918f348c46347378b861cda01fc0cb007d27ee2e28d7e8e3f0acc3d490b313f5102e0cb8b22868b0f8c1a240118db61a3c8f940038e3e0f5c7f385290022000c20548a380fa228a671c461078532c602581d096e707f458b4b6789f62ac25adc73b0aad2d5e0fd8fee9603039c1b84913911e13f4558477783be155a3afc5bd078d189e26e83b68c1f07ec13f4389911e13cc567418989ba14da0b5cce31736133c61141658eee2562055c5bd0156059410088a882cb02ac2de816502d602740fe8d4a82d7059405581890712183c3d5816a8c1f16f4230860b11ca17c20b5c5bd015605940c48461113e2d5c5f7839b006616f430982eb0a7a182c08784d9018a05ac09d86270be22c5c2a282571b190a6e0418089086906260b285bd03120e7c6b24189815605941c487ab0b7a02ac3af83770a8e18cc31888e503122fbc140816507122d5c42e80830066043c5b9860f020e04f427180771226332c14d49138a32138c1ab89131b1e2d9c7ca8f671e4a3e0c7d78fa106560f3c6e98b008c1f043c2de80ab06ee2d5c0b580fd16b6151c47283970a3a183a62dc9af1b1d2dce08786250c6618c425d84bd027a370c0b581068ebf21dc3af4913920a2dcc4898f8296b7138c0a7475f815605945ab85bd17de0e6c019810f03120e2431d8b5b0ebe0642313c6270c52041a5abc5bd074636921c4c5bd0c760ba47ff86670c260ddc2148cb08313059431d8d6082cb02ac0b287310b7a2fbc1c48da716e218ec4c887ab031213740418b5682cb18ec2de80ab02ca2aec6c74b679ae62d9a06ec0dd01450596174816496e3151c1ce8376871316f4055863b071215143aa89910e622d6e1ab8b5a871318ec2de80ab18b6376c1c48b710cce097412b8066900f13bc27d88069b1f363c4ef4ddb869e0f1c2a383a898b716f4055863b1b4a014c62d4dd3863a0d1c4f64da78b7a0e946d2458789b2161a5bec5790c6d05960b28613017e03845be4a3d9b4e13d427d8b8682cf059c51e4d9988ee406a6c4c11d10cd35fe2a481f7078d35ce18e8be898b733d46bf49059ae6241462d4d7f8cce06440c6810f19f6212671380648313) (ReplayFast.packedGroup 6 0x9ec4308eb484f709ec16e8dee82af0cdc0ab87631d81055e19b81b31a92055c762849f169a3f8a0abc33702ae05ec6544a038e5a1cac8618cb882b7016c0ad4a0187ba3b22204c3dd04aa0ee4204807093ff01fc15c90fc93f3065c4fbc1471d5924061b381c09033051c76244a38ad23b22152c1cd1d6620640ebcce519ce00c40ec81d7094607540ef80e501c63ae415281d51d6e0a1c7628ec31d6214c40188ce719ca3f8c253853b1d92091c48044a389463f8a4fac6af1a5127ce0e68259044d27c600782189037035403640db81b617ec22f47218aca3af43b083cf10361c842d949ef828e399a4e9c07f21a11fb60038ec88397035c0cd81ca8cef16fc30641cb8bee159c11d81cb00fe01f40058eb71d5e19dc19b828520c9072e158895d223207140e582851d6e1fb4140833317ed10466738ce50ccd001e128856507aa17e406d843b000e0ee487c8410800f17e406d83d50876001c208c72d13a5001e1ba8ebd0026001c2fc82b501b6104416982850aca0f5489b913f0a1601b410d85b31cce3ad42a7804d13de3acc14389bb1d6d27be12c81b688230f5421d86f10dee43e4206881b08220dcc1bc841307863b024e9c41109ee117a4a9c2d712970d9c75849399272399c0a38ec507b23b2249cc1af07b60f5c7628ec30942146a49bc9371d2e0f5c7c8493787960f4475140438b820b7c021490d94ea0d1c52f44ab94ee0d1c53044a38946126c31b44a7894e12ac80c4907920e08a2484ca7d15fd10766d48d9f083a33ca483cb4504c9239e2bd82e08837239c784841b1d85239e20e84151d81229e7f1801f1bcd21d621d853107a6117a096c0570259116e20a845a827704ec2b385691c7d04ee6e885651b7d041e09d810690e70134198487188961742437c2df0c7218fc171867880a7014c265486d8f5e0f541f78cc8906320c479e82551cfd20c6124824b1d1105c6081817090470f5c1e58e9881e33c8c7c08f131e6603c477b481187c23e72403c4e109b61462401c4fd09fe2f623c8c12910cd1e2647387888f1b170c40347898f1213f427f84f91006227c40847898f1a13ec27a8789113e1e42407c4f909e6229c44f8822900f0e7c14d47e1900e203c27888028f6718a4319857e8f630f7459f47738bda160a3b5c65f02921de417c47619d66154475e474f9d0616dc745455b890e0eb2043c087010a1d3a053c55b014e20da399c5c30e65187e018802f060d14d62e18376897307ec51f4437873e2cdc39b440b8b4a191419fcd6712d90c362d28e0e84bb346c46741f7886e10cc1c683f30ed5028606f80a082fb15240fb8736808707ec15340158c7218f431f8015061a010c18e817d067e241c12e8ab30e62341a12ec63d0c762ab42cf884b0c7a2a0c12e8aaa867f18ec31e8b5f0a6a302c1b687310686303c609859f0c821dcc606417d82fa13bc55c417d909618f427a8a348087010c31c863d02fa30445b289070c7a18e44258c250e622e7c62087b304bb115c729417d8c722b1442586391a6d042e32d814a80870d7c31c863d0c7e2b14683884b1a6d005631c863f002a28c431f86391096290c31e86390c7e13d4511401582160054021863f06e227cc4f8863b145618f431c8a030b4a09741b3817d1b15097631e863f0c7628ac50185a506e227cc4f886391bf205f627185390a021ec2021c63b0c7e278400a810b0cca18fc02185a50b3e184c506404386e2199431f86131bfe36447298e5906ce13644f7895313fd0056084863f02fa00540a987610086136469a40438c7e276a00ac35f103e01cc12d825d06be042c31d86390c7a18fc68389e10f5a27542d283931cb237346c88daf1c52051c0e38043075a35441b980ed002a102a0bec10b067e20c4438817d0a7218fc4fb863b13f227bc2d28c9c82fb038c02d836d121201cc39882db097205f404280c482fb14e4084863b0c7e062c8ac817d10ea21cc3f08c9c8973042430c863d0cca18fc30f813f035612e40c584cb22b210dc0be886d09f621ba484c36d021218fc48481ab0316196c0be886892130db4071805b06ba1f4435948718a7218fc4f98a2906da21c41a18a3317d20592418c33f0a72042431c863d02a6052c41884e290e318ec31f8a2b1272169c48448318c7618fc252894b10e2243450485a7106222da486c63b0c7e16942d885ab121a1cc452348718a7218fc3d78c9d140d1ebe66e89371ca50cfe08487af067e054c250814a867f18fc19f836d13a50cfe0d9835b0366038c02d862106ba0cfc35947af821218fc4f9836d10e21ebc0a548718c7e0424404818b10e213cc51347af8366038c3d747b182ca28ca3d7c63f0f5e1ec406249f186c60d846bd49ed8a5a066c0e04527a212149a4ccc4f91849254e22b89f6929718fc31e894b13e125364cc8d06929713bc4fa49398c7618fc515859f145d24de1eb8e3a920f18e431e8ab50c7a31b43b048d3863e277a40fc6390c7e19e23b0c63d0c7e276229ac6390c7a18fc4a58c11063e286223fc7610aa5042e23f810b0976042431c863d0c7e14d41b8814f036a382c40f8dae8a6b12ec084815288ff11fc29a481f861a280240bc68900d105764f6886b02ba281229ac6390c7a18fc683434581aa0d12257c5170a6d12060d98536821712040858657102e207c1f583f1097612bc29a45e18c76)))) (q (q (ReplayFast.packedGroup 6 0x2b40b08ec7088e3afc05c8c4e82c3023475a8193036206cc75691bf1d7502e684080b7011a3ad405c8563043d02e685380ad011a3ad40c981611d7602e476381b1237e3ab20b0c1af035606cc7588ead05a23b1c2948443092237b476040b98886068a046c1610326023475c825b1cce02e437a86e11d763b1c347913707fa3ac406883630382174406a85231d5a3b0c0d48eaf00fa07243038ecb0a36112c87e41c9817e11ba046c08d01d3035c75840b984ee429c0b08193035e06ac1698ead05a23afc16081331d9603a4412408d929609dc8538161032602e437886f3226e0ff43708e6704b23ac475981c1011a072475f408d85a63aec0ea808d1d8d07560d881ad1d5a0b4436a408d9d6214ac762808d13ed072629181611d9209dc2468a050ac615ec0e48ecb05823ab40d781b11d763b1c334844b056a178a05cc2c302c2076405c81d51d7e09940e688251d921a3476541d58172399c370913704ee429c0c982d31d760acc0ea8b451d92158c37a8ec7088e43f4006840883ab0b0c1328160817309dc853816103b209647588ec91d661a3476586e51d6e07541e28ebf05a63aec05c828504f90b4e0c981af035606cc75682d11c9e3b1a13bc16103b2064c34486c30dda1b84733825b04b23ac475c8eb306ce035c0e0852305a609dc75b86e5855e0a1c5d742d383b20584764825b1d723ac41b380d70446072416c8df1050a0b4a0e4c0bf0be617ec0e4468d856a1a32370c6e11d91034e06982448dc305840ec86e11d72095c759803b16923ac2370c16101a61b9412982451d7a0fc41ee8eb31d8a3afc5a2857b0d2a3b2c25282c11d59162675e8fd31d7d05862c481611ccd162640d88171d6203440d88ec703523abc0d78ebb03b2064c05f80690d121a4489b86e1216608946f781c5039a3adc75986ef13fe162475c844b087a0a141788ecb0c0e3b0a40dc03b20663aca40bc161092d1c2605f8b410661058605f816083b31c246d281d91d651c861288eb88e133b2412a8e668deb06c424bc5d11d59100e7638e2f1d810b0611682c108063ac2160c22d03263aec16085d104b63ac47648eb906ca17dc06b82d70de21bb4861870907ea0d4475786690e41100e0d581b31d5e3b1c03e88171cce146c20184970de9205e225825b1d923ae415a85f701ae0d9c4e790b305ad100e0d98ec7089606ac757807d0326399c068851b1642100c75f47ed80fa42ea390c1ad1d8d1bd60e68eb28d1b17dc16b45d1825e052a28dc2c11d7606bc0a5440380fa228c2018491007a1a5475e44a7857e159c4ae848f000a205a24bc1b31d6221c476340e983aa3adc0e68eb30052008c074857b016627d475f40e983aa3adc0e68eb3092200c4014802300ee3afc24c84971d8e3b1435781b3094e146c07445b383aa3adc0e68eb3092200c4014802305763b2c2d986af1d8e126475f857b00ed16ce15d8ecb055e3ae405984a68a5f1abc763445d835e050206ac0d513d9109e75e83750e410cde12d87ed1d7109c625181c71d62065c02d821d0db63f9c138813702620d9c24c82d11d723b1c04280e30d5d0ae60e384a3043907661258ec8811b023476181b99d62065c21d80d903723ad41b182710572430c36381d885733ac40cb81370262126400482d11d8e058c04281ad05663ae4071871684e33ac406c819707fa076629781c08373071c11882bd04321b6c89f8fe721fa0024098408d9d62065c0dc8eb5038e08c415e8219011a1b6c7578fe7026e124424c8ec7035a146a0dcc0e51d620d8c1a182711d7a4094116825b1d720da40dc82b903b225dc14382d384fa3ada0dcc0d706c6065c14280b90de60ff40e084f903710ae6764822d06c60ae453a8a690b4216942ae832507fe1bca15cc1df078e16f4213846c84e303947588363068609c41b48a69079e3b22126c7d1018908ce7e6801f066107b6346813683471dc4760400f8346002c87e912f227e003c110400b8012002c58141c988de3b0a059c07f0af63afc76480c7017e02ec0598e6701ca056c7618eb11d7210ec2fd82af050e091c88c82d30dee10344fc88751d8902ce0e481df0af63afc7648563018e00ec1ee824d00da1bd4344868b0d223b0405983fb21663ae4157828703da0b4c3b085fb06fa3b0c20f83c28167039c76180b3087610fc75f857b1d9502ce75880e71d86031c05f803b0ac601fc6738ce504663afc1eb86eb1036124434783fd066e02cc15c82bb1d763b2c2b98579080e3ab424c8ec718ce147c1af845c880f050407f8c48866f17442478ead032a202475742339d62039c76180c7007601fc2bd8ecb1d920aec1f785d1091e206c756819b066e158c0ef86890d22420420382331d6a15ec7658ec9049a0fbc2fa85b30d2a1d82119c1c9056e08cc10d469381ce3b0c21c843b087a3b0475f8ec7070612b47f144a781c6399c75880e71d86031c4308eb50d26129c1154693818e038c7338eb110c23ad43498ebf140b281411546939d62038c733819700fe039c76180c7017e0f5c00184992382124476386890d26123c20682bb1d9617bc2f98d470a3d28160188396894f339c6728439087610f47608ebf1d8e129c6f64861832e0adc430476383363ac225bc3c504ee3afc2b18a0107790cde2568ec684f710f425b4157866e01840d98d49018e055c75c80e31cce) (ReplayFast.packedGroup 6 0xbac11340a7804e008406a802f0036339c6728bdf014e17c4082c57316f9029e017832901aa03ac0018101020a11ec756905f1d5e3b042f885630af63afc053817f8a423b1a06ac021004e00b40018eb5057e0ac415b8ecb1d723adc13e91610bd9033e21f8449088a3b0c75f8ec101121562036c03b045a035c03180031d921f441f7806d0e2e1a3c17383fd092e3ac406b8003130e3aec0cc836301aa033c0e08ec71d8a148c250851e8183030403541619d623b14298844d02ae3ae4280819b0a7610f406b81610ee2158c2bd8ec91d6a0fac3fc822e82c3113476081611d6a15ec1cb837b1d7a10c420c83df170d0586040843d01ae0ac411788550ac61cac1cb837b1d7a10641ef845882af000c3e8815a826f034403540d980b602be001824c811b3b2404683831d8202041bd8ebd00563ac400180091d8610c420d843907c202bc4fc815b1d86035c02d8eb90bf6094438f89351d7601d435740af9d860f847588ec50a6214f45c3408d9d620e5c7f18491093e12b47628ead011a3ad42bd8ecb1d921f4409780af01b23b0a057c43f015d04be00182b5016d03663e8800301ca1c5a057c19701ae14c42fa83eb1406117a046cec9015e00247618eb100061f4401a808d056202de0ad8eb8811b0e5c2b18fe3092212b47568197011a3aec06b89d311463adc0ab8eae815f3ac47f184ad1d5a065c24883970ac602dc764803503d902360bf8cea806b08d411d8eb3036a3ae2004c05b0006039412640038326023475a80351d86035c0048eb100063b1c0d881b3035a3ab475d8eaf05a20af403e90bb089e02ba001c0351d863ac4296843d01ae023475a819300063ab40d781a91d763abc15e807d02c60ff40974003806a3b0c21e81371cce3ac406b80031d7e023475a816103563aec15e80d90ac60b843b884911d8202043f74161811a3ad409b8e6702c20ac475c81b51d66071c75780351d863ac4296843d00063afc0c983f504621adc35c89b7081e08742b182e10ee2124476084eb0a1d0586757807d05a200d4761843d01ae064c85d4137801200d476180c187de3b22004c0351d86002421c8ec1087a3b1c0018ebf018238bc76240c1806a3b0c004843d1d8e06cc75d81b11d5a3ac40d682d101ae14c4057c3631415002601a8ec301ae030475880091cce02bc75d81af1d5a06cc763852d03560b44757808d1d6a0fd450586b706ce26dc75c81b51d66071c118821c815f00d476180d70182002473380af1d62023475a8193057a058c1fe80d91d5a06c4763852d025f0d8c0e040d9811a3ad401a8ec301ae02bc0c982bd00063afc0078b4b092208b438440af806a3b0c06b80031d7e023475a808100fa02bc7608eaf070606a40d58ead1d76003c2488fe2801300d476180d701b201f400080091d5e06a40d58ead1d76312c36a40d9806a3b0c06b80c1011a3ad40c98ec9048236c415e8ebb035e06ac7568eaf00e21a2485383f481af036475840c18ac63ac40018ebf006a3b0c0468eb5072e0b843b8837b09223b042188081083204fc7568b0f1d7606ac0d98eaf1d8e13ac5c24003811a3ad40018ead035e3aec15e80351d863ac406c80c11cce0f5c21d812f0ad6035c765412f847a19ca06bc0351d86000c7568eb101b206a4757807d0326023475a81af1d760af40d88ec70182399c1eb827b0be61972060c0031d5a051c01a8ec300063ab475881b11d8e14b4762853b07a6124c09f8ba0800700d4761843b011a3ad40c98eb101b2000c24c8ec7036606b475d8eaf05a20af43f64003806a3b0c75880d90876030475d81ab1d5e228c0468eb505623ae40608ebb006a3b0c758843b01b2000c733808d1d6a06d4759823104e1030601a8ec31d6210ec06c808d1d6a0af4251800e806b023475a8ec9047e030406b8eb9006a399c0468eb5025e3ab40d78ebb16da06d4759412f826e04bc0a741378182035c75c80351cce023475a80bf036a3acc0e38219043a0ae415f85631d7e3b2c170860709b211ba060ceb1011a3ad40c98ce719ca1b6c7f383ff238a058475680c107ea3b1c7578131026e06ac075849109323aec75f82bd06c60d341708fe306a20c8c1948031070a19a418483070d7e3b2a0b0c1af1d76068c0b08ec4834700d44f741618db60ffc7648eb106c6176206bceb101ae3b240468eb50476064c05f81a308de148c0b081a703923aec1b281c10d8e139c6758593064907262918eb101ae06bc0d58ead05a20d9c50541a79d62035c0c986db07fa24020d1c5f302c3023475a80351cce3b2411d8eb101ae023475a82b103260d9c16b86f10de6430c89f83fd03820304763852b1d8a051c75689f1026103060d981d51d7500d6764803501a23ac2056c60708dd00d6056808d1d6a09040c980351d7e15a41ee8275057a3aec16987a700e100d67f88ec10102023475a824102c23b1c0568193018603046738ce5094e3b2c0d18ec5034e478c8da80691d7a3acc01a80050d2a0dec7e986510936158c2b8863712ba29645ef82b71d720a5475b41a78102023475a8689226e429c0d38ebb035e06ac75683f51d5d068e0468eb50482058476383f100e21a2489b90a7034e3aec0d781ab1d5a3abc24a82d11ae502e60ed8282815b023475a8241017e02b40b08ec7088e110c75f8ec1070602e41f48ebd083e35a4671846c8173)) (q (ReplayFast.packedGroup 6 0x55c75c8ec90af63ad411d82b101b2039476185fb0161001e76480070ac6159c75a800f13e63aca007cec9000e159475f85671d6a158c004800f006b075c113400f9d92002400385630aca08cc75f4007800e3b0c764800f1d7e00248128ebd079e002481280e51d921a8c7598761049624f46d6893e800f003c75f8ec9000e3ae407185f5001206d44398eb30496109a007cec9001e1c840078ec90fa2000c0718717006a3ad2007c009001e3ad41528009044901f61b38dd6801f3b243e8812f1d620234763819b00fa3aec05b8eb901d217dc007855c816f0234763807d1d7619a4758819b08961f44097805b0006038c6a48eb7163e274c36d86df01ae100420b8ec30bc617942f985b708de3b04291851304f101f62258ec90fa23ac400181cb016d003e3e8805b00021bc4376913f0dfe086c5268ec1038a3acc1c1804b0065002600481571d71002600780091d85003e074822d1d921f44758805b001e3ad412c8eb306ce03f4756819700fa3afc0dc81031d7614b403a852e80fb3b242fd80e91d6201f40e086cb216637c43468eb7078a3b2a03eceb10a5a01f2081c3d50876070436680da81fb029c758800f1d6a0d9c12c8eb31d9217ec074822d028e3b141f5865701fa3afc43a872d0e5e139c28590b3064e16d40f482d881fb3b2476283eb089a3ac40468ec70a7610f40cd81610ff2375c765400f9d9217ec1168eb10002000c158800f1d5a029c03f8ebf01621bdc20681471d8a0fac2af86751d8d02c6074895280ff0ac421d83d50ad2036c39690f9227e1a6a007c2b101d208b47648eb1032e003c75f843b07aa060a007ceb1032e0ac476485fb01d208b4007807f1d8a1a5c21c843d080501fe0078eb1032e0ac476485fb01d20fac13d807d811a3b1a007c0811d8201f4757807f1d6e02c415880e904f21dc42488563001e1c0475d40cf81d22402060c70106d1029e7588531103101b621d83cb0ce101ae1b3880c804f215c75980e71d8601b41144021807604dc758400b847203a430d400587b60f9c2c440018006009c010802f00023afc0028eaf0016111c220843b1d8e3b0476183c3060a31aa005c00b03da01ac07e8ead014e03ac7588197225d01ae248806b1d8e008401380030ea60312059c22d00e101ae07e8ead034a000475f8499014e03ac0f6912f001700bc04081da800b000475f80fd1d5a00840138003000a10ec0628ec301ca1742002c0fd03da3ab40ce807d014e03ac85d40018006000476180050166399a002c0051d7200bc7f1847b09220e5c07e8ead01d6002c24f8ec7034a04cc7f380e90ac603f475680a719ce33947038eb5039215ec0818ecb1d5e112c451400b800a3ae4074802f1fc63b140608fe70d1e3b241f88252800b0004761802700061562000c02f072e158c7f180a701ae002c763849f1d8a023473380cf01820fb475c86b71fce00044db868f1d6a01ac0028220819f00bc7f1800b1d8e127c76280c11fce0fb434780ce8017035c01783970ac63f8c23d849101fa3ab405380eb19ce33940d2843d225e01f40058eaf1d6a040c0e440cf81d2094c7644001804e00b400180010e2e033c08240c181fa3ab407584910269000607e8ead014e03ac0108027000603142ac815b018e3b0c7338eb1032e04c485d8fe700021a3c06041059d9615ec0cc40fd81fa3b04080c02f20bd03f60808ecb088a009c0108003018a031c0b48ebb01fa3abc03e80ff014e03ac0828ebf02c63fcc1ae8ec706520684394883682c704047658445004e008400180c5018e05a475d80fd1d5e029c075816302fd04160808ecb020a3ad42b581a68203040407f802f19ce33942f885630d7e3afc0ed81a783aa009c0108003018a031c0b48ebb020a3ad407e8eaf014e03ac22081631d8e069c49c827482c701f40d081630d820d74194883683ab009c0828eb51d92067e001823b04823ae40ad8e6682d300bc0ed80fd1d5e067c07f81d50d820d0c075802d03b23adc19584e902d1076e82f8ec083ab07540f680fd1d5e067c03e810101fe029c0178ce719ca058c10c8ec703b610ec21c8ebf1d8212b435f8dec83b703fc0ea80fd014e041475a81ed004e008400180c50de61b6c1a1802d1d860d2c0728eb11d72399c1b2823905ae17cc2f78563163e076a10ccce719ca111c75f86bf072d07b60108027000607b20eac021004e000c0ea81ed818e03120edc1d91d6d075676580fd1d5e067c0828eb500fa029c0ed81ed0f5243f44db90f903aa124410c8ebf0ad60efc0098220843300bc1cb41d5820a3ad401781d50ad601dc75f41ed81fe03f42258449088a3b1c75f8ec11fe637b20edcecb0ac6075607e8eaf0686041475a80ff014e00b40ec81d51d6d076619d828283ab067c1a1807d04ce0cac4e082f514c61b6c89f91c521fa177c1a94105820203fc0168ce719ca08ac0828ebf039315d42be8636820b3394673810101fe00b411581051d9608940108027000603140e48e67066e039476141c9804e008400180c5018e3394673810101fe00b411581051d961124112822d0ac603f4757807d014e069c500867a834f065475840d5940201c2059c021004e039406240a781aa029c76582bb1d6e0ad475c89bb05321042053c0d50042009c0168003018a029c1418eb7055e3ae40cc80b30347311c75941998bd6) (q (ReplayFast.packedGroup 6 0x18d423a84771b921c8a080c1ad0202407215bc6290c661602159c433168610ba158c8fd0c621cda157c4bb029d0a9600c8e028533217c3cc42959a4221a2146cff90259032606490de851313dc27f88e2850f22dc41a427b9bca2a8a13bc90d15d5099e314862104cd09d64ef84cf13a903fe07f845c84e318a4133c62f0c6a02e212ec641158d094e26a8fe284a32414638424d8226237a0ebc58b03ad092e1ea8822815b039c05640d78ca2035a123c5bf19dd091626c84ae848319446ef423184622db211dc5c10e8508e60d4904e819b016c6584095819a025211ac5a5126108ce1bd8385062908be63f8ad283a301540e840c7818e24dc1ed83d3079a3a52063c0c7045e0f9c1ef8e9a845f3e241f68e92818f031c7c540b1824602c2114c21b024d089e1738370820b170417181050e8508863ed836c843f04740a9421d89ba1c7210dc5c71321086626e853c818f031c7ce42138b8a0b6c5d2420593ce07b653d831d15f507760ee8c9b0bb632820eec5cf0baa32620edcccb15fd076664f8ca50b9a328a052c231014a41a45b641d78a7e331c3be8b2c83ab173c47d896c839b015c2ad41cb83560d6a0e2c9711fdd06e606e814a834f07a439d86f9061e15520d2c38d0815067e1a3917e820b083c10985c12345040e08181048333067c0cc41a3806236320d0cc4109ea321a0cfc1b30a3a018402e81b30a42161c59a85f0833306cc0c68bfb0a4202142f6870b109505a60308c5e82c7058c0b4894683070e1c7f1417f805a00c45ea8733075905a60ee8163071e24f20b1cb6f03b9058612d822682af3c9c769828b1e5504de7678f1d05163c6a027c18d009e062a09ac26f1b2903ee07d8cf68267048c1db863508ea11dc6e4831682631c9410380ae825f24146454103847e20c2001c0031786040c2d285991919040e5e1810319250416418823d04623a02081c54f178620ea01ac0350b4a359a07ec031050103a622a85fc81b70d04319831681b30e8418a40d78a960f042bf40d589fa22ba002c0051dd63b941438ee8819f18ec48840c7926e0f8c74e40b78b82171c23640b388e623f2058c4d50e7902be2e2833c814f0e341f986d6811b0c5c03fc38d0eed01c608787e480db0b6c1b8404b8c521e9201ac5a50aad009e102812b062d00866ad87d28027097427e8998802300cc7de8dea801b34dc6a6400b81c2027a004c5c71489001e2128a4a800b00147ac828b1e81001614682891e7d000e41786e9149e2f32000c0011d5a001c2e840018002000c00480071cce001475a80270ca2002a002c003000e00d40029087001200040738ec3000612440038e6707ae10ec25183bc8017001484380090002039c76180030922001c7338ce719ca009c62385631d6600ec0058a1f09523afc3498826801700240038e670002009c2b180e71d86000c248822d0dd600d2002c0090002039c7618003018e001c7338ce719ca1a240028eb5004e19440058ec5094a127475f901907ae02cc112400b8012001c7338001000a3ad434480e71d860fb401081a2800b1a240038e67047a002400080e71d86000c06380071cce19f476284a51d7e0f5c03840018006003475f84a51d8a3ae40008eb50562001c73382390012031c0058013000a0ff42b180108017001c7338eb900023ad400586c70027000c0068ebf095a3b1c2528ec51d723ac40cd852b019d003675c80011d6a0ac40038e670472000c248804b0d12421c840800d0946086c00983ba801b012c3448eb900023ad415880030922001c73383db1d8a128c250800d1d8d012e0038e671d72000475a82390012031c06a40018006001c00080359d7e12940a940019d72002406380071cce000434482451d660734112822d01a9000684380031d7212440038e6700023b1c2238035056a0abc76584b71d6d00d6003800d0ac6241a006c447210e002406383bf001a1d8c2474001800e000436940038002000c0a0400980123b22007c4050d2100260578061000e399c75f83dd0f79001e06c8ec901c63ae41288009000e3b2c01a8eb50af215cc76480e31d720394761800f1d7e0f5421d85630006339c672804b1d5a029c06d872d21f20ef42488406809700d475a8ec901c63ae40728ec30bf6003c75f83d50876031c00485631d62016c00081970096036c396872f0e5643e485983b900da0ef42ae800d06f23af475d848f1d8201342d98cf8809700240728ec301c63ae40638563001e3afc7648eb10a4614b4763804b05662fec75d404b832e0f5421d804b210e123c00683b8809717ec1624035801e3afc76480e51d860f5421d80e31d72031c00485630fa23ac40cf82b1006a01fa004c00f1d7e3b243e88eb100123ad42b480d9018e038c072819f1d723b0c03f82b108760f5401ac0a7162a09d2004c0090451003e00480d9001e0234759804b006a3ad2025cec902ae3ae406c80e51d8617ec0468eb3048e3ac4025872f2166157475d80e905620b5c1af8986811b003c76481571d7203640728ec30bf627cc75a82b10476012c39790b30161012e0078ec902ae3ae406c80e51d8617ec074808d072d003e76480071d96055c75c80d901ca3b0c2fd80e90fa2016c00085630af63ad4158823b001e1bc437b913f081a086c0e281c71d66012c019808d86f60e0c75e8ec107c2116a007c0071d96) (ReplayFast.packedGroup 6 0xb4600b8fc8858b005c7e540c5802e0312019c01700650ad600b8fbc855b0c744ea42ab963a120a153c21b08f9093e27c8b94849713f427d88aa8447077c44e420d89fa13d445841ed9bf614e20e6c4fb171d072608d87e4838722b42798b9281ab13bc06a41b98b8e027415540f99522167c54940cd973e0e545df40c3822202f600b856c812b0e6418c405f802e0494613405d94d2016c08d89d480b70c7454940258b1624b200bc0f9002d008e2a184d68043180c4148658802f017402d8151038600943d1805f00b6098400b82010c76218c0108d65102a13ec153880a8043070c01287a300be016c1308017040200845998d7e802f009412780cd03861e8c16d805f00b6098400b8023042a092c3cb805d00b6052c09181ec804b009425f4061840e17144544025817a092c01284d909aa0832012c4bb017a0334125824f0586070c030805f00b600946a58d7f0372088c17482610402073406181c90ede1a1c15687f71026025430142ad80c2016c27782ad012a180c41642ad89fa1e1a061c201018616ac2cf87fa8187033417487fd0b4a03341748201108102f606180bd153e13642908538817b093c0668863017a017c02d801700460ab417482db04c211b410a8aa50e310ab60e1879c854f2a94333424f86e20332106c78b0fa5070e02f805b049e08b443180bd00be016c00b802303861cd41068102838708b402f805b0386040a075c12901d61c8a0e4c1c90cb1098e1ae836c841b0a7c13182f08387005c01181c304190a1e2df87348387218c00b80230dce2c120dec1c3015206f2131c64f0421094e137874a8373137425f40cd837203343e3824b09fa1e0a125c05d00b6046c0a540cd81f212fc0dc84dd09aa0332111c78109fa1e820f6c4fd102906e63d580f98cbe138454f40cd80ba016c5918150810317342fe407d8a7e162c2a940738c7a1dfc17d80f90fa218d431786290c660c040ef84bb09ba137c26a80731b9203341298d650fa6008402f807d039219640dc8080839319143e541b98ed21cec6ae8556810313e43c9407d84c61614174800280e703e426e877f0c6a0b8c6f5807d00e61cc404082890b3e22f2040c0f909be13743bf86351bd60b8c040407385c61dfc31a8deb00fa03e426f84dd118a0b8c3bf86351bd601f407c84d500e6191454c84ff110901ce17d81ff05c61dfc31a8deb00fa009407c84dd0976077c3e88073117a19645ad832a821b04343e8877f060218d4039812305f60c5402c80331ada1b3a0cbc1970372323c2d48bc6837316742c88bbe832f250c4b2858f12d104f604a8ea50e0a3e7a089c1d91f0d043e7a5823d1d19043609182fb0efe18bc1b8829f202903e6091877f01d718d41db40959632092c74f4081918a01f6091807ba01601d60c58191101206e2039c2ff0efd01ae2e1839f167100fe7c38f7f0b6e3d72002c63d01f212140e840018aea15f42bd8001000a039401f80490662379c11183650fa20b14332860c807f1f44000857b1fc600fc12d800501ca0b4409f814f09b219dc235403f80023f8c00280e50662006401f813f0e2d00fe0008fe3000a03942bd814f09b211ac2df82730c1900162bd82730c2100067f1805b070601cc1118001010600cc12d80750aea15f4089847b06ca03147f8803f000a32ec0e48a551b4a1b748ac85c7195a0a9a002c665048a2d84002403f81060b140878665048a001636e83c9085d00067f88da50706096c7f187d106ca088c03985750afa016c00089bb195a32ec33282ac8003016c2be8575070601cc6d2857b04b63f8c1b187d1044601d4062811306ca08b46d68001000a00fc2d2859f152100fe57385ab151500166d281131b5a3f8c1b1838300e6088c3e8805b006601ac0028a491b4a044c6d6836304b60dc43db40059b4a3f8c1b1857b0aea15f41c1822d00e601d412d822306ca1f4402d80c5000200cc0358287000a1684549400586e207b2000c05b006601ac09e80eb00020524162824d06e209144cf8e58800300140a784d9093e0f24000803f06a63c32035c11118f500060008005007f00fc7758edf1dee3b3477d8ef51df20d9c0cb82b501021c0a01fc03f1e5a3cdc7948f331e620cd415a8094807f061401f86990d3a1394859810d1e923d040358f44800300047858f0d1dfa3c0c782807b032e01f21c1c38304e60dc21c1cfe306c638cc33c43658cfe318a1b1c4db05510d6e1ad87b516f62ef42d8896286b70d6c5e68e0d12d50d6e5bb8b7b0b46250a1a9c43f089611147d3411386f60e5c139804d1b4a016c1bd83530afa132c7f1847309aa0d6c089836320321f4401943638cfe38421adc73d06a70eb41d483518b862c5a1a6cbad09da2ee219dc3cf10210cde7cb8fa307963eaa19ac5f70bf23cca12ec64504b90cae7de83148653191460c432592362b141908a6e861f29b41908918860f2ba4490832114e90c16426887d0642224a124c2491691067627b84ff111106561828195033a3c42182cb131e1d0bd670c8e77032e39ca171c1fb05f50b666038c8085130a2446184f917e505c60d5833502e10b5e5c58bd907262fe2169cf991ec216dc7c742d180b601d406242c580b6012471642c189fe13ec45642bf971213fc45942bd9a1613f469341dd835e0db48c641d983ba076215dc4610c2610cc06f82b28573))))) (q (q (q (ReplayFast.packedGroup 6 0x247c249c4f910990cb62498175091e124c26d817509ca1694805812704ee260c5728ad715d62af452f87a522fe09bc17b832d0ef513962d28302892705d424684930b4a16c43e884dd026628dc4a384f112ad124e2d28491911613e456b448d8b4a13921ddca910b5a24520bac3bb15060eec0ba85ab15650d461008350888b123429e43bb8776111222fc4d904410eee0ba85ab050f13bc5684175850e36ac0ba83bb0caa341c10083bd0b6224621ddc2871b560eec10081750caa02ac27e830483971c440e58ff6877705d432a8287015613f414ac29510f90aee537831d13b508363068c47092105d60ba871b150605d414382bb05d21954055820d08be005a15dc2870b7a36ac1dd81f9044a239415d849289231a542c143bb850e36ac32a80ab0a8a0eec69141758e360a1c2de863b13220a1c4728dab0b6213ac0ba82e90caa02ac463845f119105d60e78491129e23fc497826f02ea193a275c2870caa02ac27582e90a36117c45d44eb8b6213aa249c4930c461cd2275c2870caa02ac27542bb8e360a1c32a80ab05760ba446383af0ca236ac47280590b7a1f4422f846707521cfc06283c10a2e33a215dc2871b56239402c86550156146c15d83a92066090215dc5bd07360aea1ddc5bd204e0eec15dd05f0575146e14386550156231a275c4fd10990a1e32a828700ba1694156c5ab15cd0a1e32b8287055a1c6c2878a75063a09c44f042ad850e13ac28d82ac89d71c6c143c28715160a1c28f8aad09ea2b5c27584598c7e1e9408d8a3f0c5e116228fc28709cb0c0c26dc5b10e62136a143c5a50caa004424184e50caa16940088661050e005a272c4e5055b169415644e58e621392274c4e91559147632a871b00b909c631f81fb0c1e010c1388fee8a3719542d2805d00221c6c30783bc8a272a2c2668aac8a1f24842d88a8a89cb1694272450b985a13d463944eb89fa222a274c4ef1595139626d85a7063e282226dc9150b4a248226bc0dd032113564d489aa89a30e6c29a44cb80a201540c844938a8a26541bd8d8c83a3170c24940db8402036a08bc5c300d6355c08b81d0897f11dc25344b789fe3002257c4f5173112a66e78bb6894f080c0fa8032866b0db429b83350a7912964a284ff10a5128e27d885081b71f441a080db0943151c2a48118817f02fc178449f893e19545c089410b362f1224fc5b10b5616644b3449d856a0934313434f80360e941a781d196e218ec3e883770c6218ac31281d08937005c2cc8802892f019406743bb8b7a2c1c35483c6869f1f441a783c7074a0eea24ac7d100660eec1cd8b0689271f441a7839b06c9124681281b5075d02ce26a80b285571984155448f8c7a047426e83c3067214f469f848d8bce0642245c661050d107e27d88be858317c42214235846a0b0411a841f127912160a7815100923f42095c0671aed04660958118874311d415a824d07420ce223dc099018911e6439814c88d713bc27a8b30888716fc68941d183a20c520bbc0f702ed046608c8032877b110c53440f988d621fa02ec0f900b903ee3a382fd1fde07cc0ff863f0cc203ec08883bc80bb2a4454a805d049719ac54740e988f20ef200bc24b002d03562e780e880bb11cc02e80d52012103202ec473081a01743a34441888222e2239c011152511661808458849f281c27c886a841b083427e824e841b0834456401180221042235c4ff150104ce26e813288bf16fc900440189a214da008c45f002210043988073122a0c7c4ea445f8802004422d836d0e360d740d981ab0a72345c0c6804f0ec911768058fb480231004206805d147e18fc3d2862f06020bfc22c845d1b122fac02c801108a9117602e840d147e18fc3d2862f0602116422dca8309ea2a2222cc191163a1ab470980dd184214e2227c09d0319111e2808d16882f173c137848a88032a4c22784470802105c3e08362889f03e422384010e26113a22aca8109ee2a22227c7c1152a402c1b18a8515123ed4283816488031034208844700e629a43c881290642376c189891503f607cc200444b8c6a1e92110c8770387088429b40d581aa070a224c18b0472053a223ca83088b13bc543444386422452213c11b084d110627e8b9e81f303e4545443b887629a221fc1910316196c11c814c884f06440c5865b084d10f640e8b9e8877295c54a44278472052a212c0590569107e2cd8bba88370b9c0624073824601cc0864419916613e45d8441790fe13e4544441190fe13cc543440f881e13fc27c8b86881f22c427b88aa85bb0b74062440d855a2a4a204c84f09fe24d2203c11d09ba064429e85e706710ab61568a68880b363c276822e88030c04200440380b21b3a200c129147e07fc0088401017e028c0c84401a03640321edc25f02b609821e4c1ab03da14e4215818c878b06ac0c543c3843a047426e8537169e062a160c5a70b1a24fa00bc2c11705001600b80048657005c195410d802e04320e8c01703a10ae600b82b8849b005c1264221802e08821dfc0171a2104ce00b81328263005c098417f802e05fa07dc01701f50ef600b854c8697005c1a54011802e00421ddc0170e490e0600b83808773005c6f14397802e33e20afc01702bd0e5600b86b2870b005c6044383802e34521b3c0171b910d9600b873286c7005c3b64353802e1aba19ac0170d61) (ReplayFast.packedGroup 6 0x224403fca3f00fe2faa07dc4f915b902d609184bb076e112c20f408f805a02c41438ab2810b13045614083800a2f2c5e08329175100b632a805d01f6020c3e8848d005a00c4017808505fa36d40ba817317ed021604180730446097400280850cb21dbc34382c10caa138c463811b1b350216002866b12c1020e0b7822304ba08b40028417011e067c05a8357024604cc26e808501061e443f887e711361e520cfc00504ba19643b38fbf14c62b6c53c819f1581105e26384cd098a3ed2111c25d000a129420b80730a2619643b4876f0e761a1c11182c186e20db4161835d0c0606cc6764223800a0b0446382cb044628fa252c00505fa402413f87a503be144c32c87690e76129444e8c3109fa23b2289c4c7099a304a20bc25d082e2bac289851d156e0c3457c451d86ae048c09984dd010a020c3c8879b0fe61f9c44d4513800a19643b7868715c2262c5888a7e882f131c2668fb5104204cc60942cd89e62b52165cd6f19090b0661884f518ed03ee32a805d045a001428e80fb093e0b0420b85130c82023c05ac91315622b9451f81df1ba5023e4ac87690e92190465785cf08c609dc05a85bb059a3064165826f011d144e294852a882f0b0424f80fb099a14ac320851314b625f45588a6d068e105a160c4d901f61f44160452b893e2ada160c48d06da00b41ae83c1058114a62778ad48a3f1cec57584a512ea2ada28ec0b10955146e32a81668a1f143c27e84ef110d143e55484f3110513ae0918b790c4d13163e68133154d12de31a8deb01b112c644584f3159512be55684f515ad03ee04380fa823304641b382fa81b30bfc08c80d90709129e7b483591ea511ae26a84a7224609bc23544a7894e09bc59284ed164d12ae69e8d54894f306c61144a5987e13f447b402d870a00b2251c78509f21f5a05ecd0513cd00b61dc802d0179127e09188a0893706cc1ae449589e62b42061c0c30e8d123e1b681af8d5606bc0a8448d83fe211a22ac8830982221220fc41f11c613cc62c441f898a13e4468441989f22242207c645158503d60a980f502a106a631a8629143e0ada0c3c1a9030e052a204c4ab15e510065f28bd709e2305a1ddc643091d0e0e53b831d13c50d3e0b881ab0eea0c4a02fc12503fe07cc02f42df96d6341a092cfef05f604941c242c1836606bc258405f870a017c1894107820e13e41c142bf90fa13f453641d18d4e29fa0b7c2fd02de09fa0bac27d06aa1c42083c88109ee222207cc8bb152e13fc44140db894a13f425140058582164c0ba82bf000a03e40e88b8d057e03e4002865502ea000c24f80db09f6041a0e8c6550006074424f42c1881e0afe0ba800501f21954001849f041a16ac0ba8599000a23c407c86550006127c25b81d1840210040e8417581f205d422c81750caa03e41a7800505be049c1dd417581f20afc460834f02ea0b042cd8408858300141a78a8c82eb03e415f85bd0fa205d215fc34f000a0b0420c858d057d106645a84ff17150b0607c834f0caa004400282c1083e163420c441f97664024257434f800a0d3c2cc85a50caa02ac57142df85be018411a42df808607ec16f8cd2869f107c2cc85b101f200143e884550b7a2dc41a78385124608045f7848c891f191455f448d82320c5a22ac5990b4a0014571441f8b32001422a849b083e232a22ac8c7000a0b02200c301203d05d6454820b03f2125401783b881f303e40ba80f908aa166c48a80f90801115607c840e822f0e7c08b440f800a2a32200c6550e62103216bc38f05ad0eee055801082eb001454685931521041e5cc8593173903e62cc80f9000a278c2cc85ab000a2bbc398831d14ed03e600280f9122a166c54640f98b6216644914005820e03e40ba80050caa388c8048010820f195408380050819041e00280f9020e2dcc38d83ba820f001432a840d000a147407cc17501f2001432a810700ba2384203845484e311dc16840f982ea001432a810701f20172083c005020e1954055817501f3238407c410782ea041c247800502ea19540088d6301f1041e00286550022049c0ba8d63081d00160ba85ab000a09c42d88927020e1f44099832d8caa0812172c7530a710a2650a84ff10f109c60ba8107039f1f441b14107800a16ac2d88107039e2dcc493420d840228fa06dc7d101b61d1480f839d05fe04620e7c005020e05d42a28d870b560a2403ad00b023a01d2083c5a5055a001600281cf16e6388c08384c2839f001424682710b4a143a0bbc7b113a23a4c1f08e9a820f1c6c002c1750fa20cb42de88e51b562dc41d28107000a05dc0fc849c82ef130c3e885bd16e223941d28bef09390016083832d1b5605d431e85bd1322073c4728655015600140bb820c84d713fc2798a9a82ef1f4410c818908ce181c1a98368800b18f42de899111ca2dc46d587d10a8a19444508401000a05dc28b862f16a238420b7cff50395041e3e8832d0a8a05d427585bd16e223941d2826b0caa0b946c38dab015616c428d8bef094e093415a81071fea353a083c16f020d146e42684ff122d13ae19682e502ea15146c388e506ae292c272c0650c9d136e18e887c870713fc54e42e5865a16c4172436b84020432172c17511ca0e942de8b711b561f441b5826b1fea0b941aa838286d705d42a28d870caa02ac26d82e906d60ebc6b4835c89b7)) (q (ReplayFast.packedGroup 6 0x7345cf41d3842200c40e985ed13f90a7e0ac829e80b304f413c857700b20b02194c4e3091d0c9617d804904ab37cc198423f9aae0e6c3e883b883bb05440ee86aa821f043c160823f0649016609e8279021e0164194410f84aa08f40878f570b6e3d3a1b0cf3907ae3cea14fc29f0e690ce6189833381fe052a195c6fd00c907165d581c4864b1d3c74342f5829a231a0bbc0d1038104f60bb813c855f0324157429585ea0c9c37d90a7052a0c9406581c080b31a3c1ff832680af015c02c82fa8653032419483e307de3bc2194cef707d23bba192ce6907ea39aa18bc0c905a30b441f783dd1de50b4614183d71ded0b067508e8d0b6e3aaa157cedd07ae3b6214ace7507ea39da149c4f112b50a0e7d28f9b0b6e3d8a137c21703020f2c0c7425998a231842848c948493121c10fc399043d088e319838a843b43ac4e641c9951a162c54541c5997e2f3a0bec26f1361059e27e84ef11b505361b884e1038a06d42474025986630ac0128c3e8217042c039c0731bb504d65cd84f5176904ce47a810b89fa30f2080c8e911ee009447740bf86e20db405f835c80a310dc3c6839f0b8635b442e8051065605f404f80e120be3ff2058c11d0439008e0118389015f008c057810b14f102be09a8023015e2be453c800515ca02c4099811b03922ac40a681910316261423e8ac10116040453184c115ea0d1c4ac8cdb0ed22bb4286802d0526249209ac023154202bc0928b66821719b4190820d124902c6011866c815f35e4011c0af0046143a042c3610bfd008e058802309b202140b3811b041a1322011c0af000a19540b3824902160c9409a84fd08aa0c1443f8659005a1dbc2448022826b059c192810b010a02bc1248259156625f4111830f1506337c0168dbd0ed22abc52d87490269096616880f88493059c05780850162195412c80ab04730c1427e830e84472a9c2638a828217059c042811b041a062c0c888090215059e11c80af810a02c40928167015e02d20b3c085016204940b380b30169059e0588085024a137432a8249052a13fc13d4125a016088a042c0b1010a049427480b1010a059c092850f029b136408d8283029a11f42244283839220120b3c0b1010a049428780b1010a04942748085000a0c940b3412589ba127c0918339071a04cc2588411024a2ae427988848267127c099408586061954042894d0caa402c14140858162195415d8645062e1954042828385060a520b3c11b147e062c0ef8809055e3062042c65509ba402c08e82bb0672021420640b18caa0ca405884ab015e0e7c3c68b2f1b1e19e410181f509f20ad462e829481b322242798ac8816319541b280b106ce059a058c365000a02c446384af147e077c60c864301b213d45398ad9064200b448f40d994da0c8419940b186ca0ca400280b102460c940af82c10922128c60c80d91ba90d9e0588fb486cb195462d4333923200b46d043258c8a1954192802d07750ca655d8d82815f1e3409180ae837306e427d84f517e10b4646e820705a10c5e683830d081908e632a894c829b136408d8191031603740a682390e9a0144051898713850b462e18fef0c660c0417f833d07360e8c0194133824626d409942c18f22048c0af80d90f4909262e1828705620a3c111839f204e0ce4124885c857321e42798a38851f1e340be83a111f90a1e2e1878d073e23f46ce83a084b3080412c8be3003200ac44f83a8850713cc63f42718a8211fa12cc381040218cc3af40af873e02bc0af82710629092681f91590d5508d60b982d1030d040631f848b0b7e345c333835702020192099c87709ba0ce40998b5d08f108760c8809b0fca087426e898d0671088e08e84dd1b35087e06c8312804f081c46e8027073a0e94111408f811e087a119c27f0e22077c1474223870a3fba047cbeb0f220e74047421f8e1e04a42018bea83732f6c27b8c22834b16f47ea40b584d622042788886815f1cdc3c684a1086d008e448888500462232013c933016a02bc319802681b318d406c419f89ba0882061c2fd0185017632a805c832f137410f40118caa0042098c235032d00a60148130830f05cc1b2407386d601ca0bfc4611a5d05d601d824882e7151c268416f8666099a0afc4751bd504c600e817e824b131c20540fb87062bc205ac8dd0261008e3258022811f057c092402d805a023c5ab862f132d023e01681fb1bb612e407c408d850606e2016c02d040208346ed8b170b8603e2016c02d0e6205bc01680050caa023422c808f002202d425d84d904ba03e432c84430ed2172c28f844716c502d651b80f8811f048c09984dd003200ac44f83ab067102361ab80050caa0234047825d118e28fc0ef84bd09c63e1413b8c1922f5023e046802d17a6231c3d2811b147e1e241808367048209640c8818b030e11ea046c02d024602c40478fb5011a1e44407887b0f1d0236002825d0cb21da439d80b50922023431a847708ea0d9c18b408d862a37ac04640b5857237ac02f408d81b20232047c00501623ed408387910162097432c87690e76048c3d28a3f0572317402f81df071a08cc2ab87b317fe09dc6e14085898e0692016c02d000a023c20780b5010a19643b4873b000a2b9c55984fd112228fc0ef889d15e902160428ab2816b02d43ef8132816b103c00280b515ce19643b4873b01f6) (q (ReplayFast.packedGroup 6 0x3e068802500920344007801306e2136403681b50fd60bec7f781430fa212cc28b83da8093004c02480d1112e28fa009c01301a101260688049004a034400787d1203e08043a282c50c5218cc0a48143096a015c1a0404981a2012403680248093034444b80d1001e0bec024901104aa0dc43e8827f08e608b47f780d105f601241c282ff0c5218d48ac800f06be0c2407182730502090403981490286000c25984b5094e2da42f7846f00ae1dc40ad8431036603c402c83df05a605aa068c0d10f4a040c18882fd06020344007814b027e299a081ca3f01a10406235829109a903ce257846b137e45ec2e7874a81d731cc16c8b3d138e094c64040d186e21f44068800f09b20cd206dc6630655034603988c680af015c0b4402d8a7a039c35a846c802f00b400b83f107ca0fac74a40b991d613cc630402d802e00b41f383df1d4900b674c83ed1f25003e00788990059003e08d800e815306cc1e440a18f2204a410f4083874e0a94340812901d610941db4017802e020c1f083e31d4d020e75183e91f5500b6007811b005901be48185a91395003e039800e80b33ec46028c4108a2321a02acea9047a3d5200bcf971f220fbc74b400f801e005c009c8970025005e007863f005a005c08f8fef0c520bfc17c86330ebe18bc1af871b0e620dc41b682ed044a05c404f81030d5a0e9c0b18055000a0a4c4a440559e5e3c84778869f1d31005e007802d0e62005a016c33906d9005e007871b022201642f8863f001e0dc4016871b188e01bc02c80550886182c29c85bd0fea020c00b406f88c218243338e2700cd0166007871b06e2311c18880550c7e01640378605014209e47f1857700ce0e1a050d1650e6901be2c1860b0b7a08440188fe280b3182430386670b0609e4033402d801e0dc438d8ff500aa18fc27182f9200a188c42b802d037e04d435a85f10c16356410880311612043a016c00f06e2401417c86230e36015417085f1005a04f46ac8082805b18fc35a401385f601243988254801f004c007876b06e201bc0994025912e0c92009c059001e004c0a680251fde098417f822b005a0282012c013029a01640ef8201001e02a4012802d026502a647984fd1875009601284fd020101662478059001e3fbc17f82250206216427e894e810737841d640598976003c041865509c60dc41b6834300b20bc407380050a7214040b28af880b3016404140a1821623d2041c00f02661384009c8cd001f004c00788971fde0bec17f811f1be60cc4016806f0456097a037c89705f6047c13f8df3066208b40a480050caa0d7c184825b05b6419425380d10979003e00980831fde0bfc007802d00d308ac130400f81063fbc17f82250206003c03480da801f004c041805d05f6047c7f782ff000a0d7c1b88225001e040c1d380a102c60db47978ef11d3205c434f8f20801f0bec08f8fef05fe0c0417b862f000a19541af863f06120894081806f0a460db439a899701fe05bc0b887d10d4a0ee406f80e706e637d40d483bb05c204f41c689c505820a0c18b800f05a20f5c34582711c023d947a88f2301e60fda037c4bd09c63a9c79a8f471ea606bc0ba8f850d124204118406985f6047c7f782ff047d003e03480a9028a00ec0e3806f001e07ba054c195015200ec037868b0d1e0fec1fe81f102ee055a054cf271e361a7c7704069826e051401d81c703de0fec05c868b015201a20a2c32306b20ffc771868f019104de0ca8361007602e40f781f104da055c09b869f1dcd02e636883fb07fa1a2c0bb82ae8107020c05c8201040e04460d781dd06d1005e09e80168173020c10380130caa138c1b8820105e2039c1724083810607ec0ff8013005a00140ac86550c7e0db419c8ff5062202e432986a08173195401680050c7e01740ac86530bd2060c09e86670b92108416082d307a20a0a041c48f0026077c00284bb06e20db41a1833900aa016410882f1036e00c407381d3075a01dc09e81c52052020a02cc371000a0a7a009c01305ea016445485c30579016600982fb04fe01640a480b901a30db4240835c8173004c7f782fb023e016413f8df30662052417a84bd06e208b4314862f0c6a0d7c31f830904b602e405d8003094d02ee2f682b680b30d7c00982f504fe11cc17d811f1fde0bfc1848059045a0994130832705ce0b6c4dd84e707fe08ac04f86c70d1e0ca43e8822d0c6618a41af852306da0d742f68bf5032609e40b480bb01a2044473e8e790b6e39ea088c3e901923b5a068c1c102ee032c3718e710b6e39b205dc36b058101667f782ff044a040c4a884fd10b5004e17a801300c20dc4100836d05e202ec44b8339022208d415e401386ca07fc0fd801306e20db40da825706723fd4188848f06be0db419c8523061208b419384e70d8e0bd40a28059000607642f48f371e2a3aac0688b1a80b30d7c1b68339028a0dc4113809f0a460c24116832707fe1a3c27386c705ea0d9c01580590ee60dec1ca80c5069e064c14a817701923b5c1f4847280b30bd402c844086cf3f8c3b9405982b2148c116835f0c7e0c242a5836700b20dec3b9405980560c9c1ff868f09ce1b1c02c87730bda09e42ac82c103260dae06481771dbd004e17a801286cf060c2c24365912e0dc41b6833900aa0bd41ad829f04220bc401880e7075a3f8c09e8440839b) (ReplayFast.packedGroup 6 0x23a07ccdb71a01032650d8a1c811b023439880c8811b012c04681910116146c07c837112b21da4286812705860402046c109011a0dc207ccae1022a1da432c84f501f1045639d82cb09ea22744d981e914490236161851b011a1da44ac89be811b043c8bd89bf08c60232064c0bb09ea0322087c1a7142504360c58d990629042e31186c88133345c23085bf10ee0ba468c836f06a602640cc40f98c822ada079c1ad03d9012e002804a814319540e8800d03b5012e02582cd1129012e06c8119009631fc05084f309b5012e06c800f01f212ec079850f0312086451b8501089a012c32080f7147602f2025c0f901e612ec51b850f043211340c485010c8201b4050810b009613cc7fd85cf111d042e567897f15a207a463440f9801e143c07980f901ee062426e8a370a022f9c05e40f98a1e042c4ac87671f7e1dbc343864101f2012a085c0f30b7e0ba42308d190b96263c8144103846e119207ec66b01ef33f44f240d981b213e4276888681e703cc07b800d01fa370453540f38caa03dc07e800d01e503f600780f781ee09ac44040f98432062422685010c06260433740f781ee0c7427f886881ef13fc07c819d0f0a0d8c43e40f389fe0c12078c53f0a2214542b787c481d7275c18f891681af24ac18f89ea80b3016406b40e99ad6278202cc31f00b1035e69c89d8812b11d404a40d5831a064407b8cfa819b047426e843e81870e7418c408180fe195405a88050186379409280808187201405a80cd08ba033403f8655016a035c40280ab018202f400280c3063e0352061c0c313c9033632a80b501ae02ac2e2807f000a18ec1b8836d0442199c4c882db22e20d7466780bd031606cc06681490071030610982db0182403206bc0b500ea201206ac91f09ee245a066cacf0cd62b52061c9d70186277a064cc6d13b1030e63789eb0cb220a406a40bb91a6247a057c275063e247c2678914814321a427989dc811f20ac510408d944213d452040898a4a17f2043c95915f9020e29380c8810313dc6c7407f947e003c32a807f001a08e203fc00d021a008a03dc00d011d017e238871480b3246427d89168057040c0664019803200ac1d6829a80af02046dc870c8017002c217404b892a2242024cbe109f63042021c0e705e500fe27988ea804b040c097859905ad004e5e886aa801b03c400684590186004c00680f1023613842244013802617a4078800f015e0d5c484820d0215004e07887a5002603c408d8a3f031620240a58da50175004e078863f0026198404382fd04fe1d1c02f81ff022a03a2009c00d01e2046c26c8448801b03c46da80f1023e004c0068b5704ce010a006c00f01e2004c02580ab08e600340578909005600c41ab828100f60df41bd837f00ae00946448049010602242c7803f190501267c38f5f0b1e0224075402582520edc124831303160bdc0aa84d700fe0164024858f004901fe7c38f7d07ba3a4203dc0310502003c057835717d6069402584731212322403f807b01ae020c1c980890b1e3dd203dc4bd09c63dcc03d8f5a811313d463e4083987a30dc2ed8c4480ff3ddc7af807b872603aa02ccc95191e176c6484049809201fc197873880932d1c5a94025980613dc63e40138062003400780f10026016404180fd02e601241c680a100f600941ab8f871ebe02340798a830952162c27a8bb280f7102413b807b0b1e10ea024c00d002603c402c8049011103ce2c785a1043a325a044c00f06ae05cc057804b021501260788beb001a004c0b98059001e10ec13b810f072601247cc8025811213d416c8c07004a0b2a075cc3d02fa2caa046c50b15ae13d45948c3118561fa44d64089826a30d4660408383f6023203dc10f01e613d40754059801a035c009835101e2003c0578357200a11cc484805706f62fac25e84e3034232242d08f8480af1ecc3d2401381e2004c1bd8136802703c410680f1001e0d5c03d8065002618fc041401380f600c400680f1001e2fac02c8b571fde0a04100801308d20d5c04480571479022613b810f087601241c982d30371004e2a58cc3002615fa041c3a702520b8c6e340598c6a088a02bc05900ae3dbc1f08f7880b33dec02c8f8080f70df409b80f0802719442718082801b03c408f80f1001a0dec5f58d1d001e02bc484835700260f042f8400d801e0d5c006806501e201ec39a8089085a475a044c0f10f4a046c31a863310ce0e2c02f400d80f617b4006875d1a810036078808900be003c057837d17d60032025c04b05f101ee078813d0f4a18cc25c86350236083403d838b023f1f4402f408388d2020c08f407b80f60e9a09ec0f10112017c1be813797d62f4a08fc11f08e504d66218c39187d04ce27e88f8825f16642d28c2881e303c4061c27f010e030c018860f05fa003c13e81ca823f04bc6af811f1f260f4c7c6412f866e0cec7c883d51f15047e1ef83cd1f3d044e62085cf1889042e00181128027138c25e851900263e0a081c103021630ba078c0f1023313ac3ee800f0223008c0b38c1f09e6233a087cab714da0d1c52d40f181e2231a085c38f07262ff2081c39107262f72078c00f06ae048c6ed831303e618a418080d1202e242414c811902be2312068c00f004501661e58f7480af0f541e78f70809310242c78276804b175463c4013920a04bc128850318a9)))) (q (q (ReplayFast.packedGroup 6 0x3e4276883281ff03e441e40358956021c05086410caa012c2a7900b01fe00343878bed17d63ecc0ef803508e503fe32a8087135e03fa093c27b09e208ba090c30315d102564de80871371014611084aa80170a3c093809500a20e7c2e18121001504fe1108022826b0b6c4e4412995e2021c07d411f9306021c4c440e581ca2b1208ac007095504062d08391020104363c6811481d31914186406b81d2130a02cc78d00d5006e02c8a5080274044270853d0a6e004c7e88485003606c40a0410b89c2088203ec00700b9016e02e800700b60c7c07c8a9280b7017448a807d0e62016a07fc0871b1d03e6060865e81c3401c060c4df095502f666e809d9c7601961e88e28805b001457840078b7a001c3118718800f001c2de802d09ba03041e38377017a0ea4032800f0e361cc481340658b7a0304003802d09ba1d5427280650b7a03041bb8007005a137405e83a90eaa0f1c39f84d909c2027431d80ab025218dc2e9833280cb16f40608007005a13743aa80e122be0192070c63b005a136400385bd09ba1cfc060809d06ee3fe400683c709c202f41d480ab1792052c66b81fd17aa09f431b80ff05de187a060c62b0c9d02f66a983c6805b00b429b409d805a001c2de863b013a0f1c5f1862b0c66189402681890d7902762de81b5000e18ec333867f021900b6060802d0cbe02aa016c0071c4e038429080c1013a16f4003863b036617c4032802d0c1902760708007013a16f4060800d1c4e23943e880bd036606c40329015051a053a070c5bd000e18ec07083af08ce1f441a9810c81c3038404e40c1813a16f429986130182038628b87d1077d030600385bd0c7614840d9810c813b001c71380c1013a06cc24b409d813a1482060c0c1013a1f442de811f017a184c0d88533090903061b68cf5093502f63a980c4813b212c2de863b0e82119c0038e270b7a18ec1e386a30252199a003c461026a02ac23085bd0c7602f46d58667021618b4315862f000e03e460a809c817b11842de8a11145a184a05bc35506dd02762df843312760aca047c5cf0b8e0272027c18d009e038405b4059811e04fc1448655040a0164523813f017a030403a413f827e291c02cc059065904fe09f8dcb148104fe09382b88017417c00541398062007c10a41378caa012c18340b7885602dc3b24071868a0fe403841358b7a347a053cd331a62199a04ec541013a07dc22680a68113022456c40e980b203a2044c5cf01121772095cd07001a0c3a01cc0cf000f18ac70f862b006631942e281731c36361c1bb812b145a001c214865b075e05e410b81590bf62a441ea83eb031e09a43418039183a13f446c412b8256046c848412ba0be04a60329033025500ce43b8032821b212433341058476132c08241098c92173c6c240f98c760cf4331863681cb0c7c4ed40db85762b12033c36d10ee06cc20d405f841e36bc017c1e5005e078c0f38972805f25940f189ca8023007c018805f002208940178067189900be00f802f00620fcc1cb82d503020f3c0ac40118022188c17c8a9280c3418401c405f8cc2196c19880e5206a036a008c6610caa00440028023001e0174055805f026a057202fcc651ae1017603080f9026e042402f805d01022a040fe84ff10fe01d427d8a8280bf04240308b8f0ffe017c27b8bb906c60732084c0610212017402f87ff103a2e7c1b1834c8213042402f8a91152a092c00281098212018421e4109822e104207cc05f001e275203ec2f90fba134c3118639027228f2030c4d30fba116a02fca9100c2017c4ea805b0fba2d6427c88a509ea35f45aa405f93aa016c3ee8a8900be13dc54587c1150213d40358a8280bf275402d87dd15122a543df854f028a050c54681c90ea2191c29f810d0212021454284f5061607840f5807d0c2e13dc07c83b500bd016e02d8a6880c32a5400683bd1526245409f8a891522018454580f10299018609f8a89001a245454883bd152601840948597029904a609f8a8914d22a440068915059e0ef454989790252053654681458552050e26f8dce825317543238128827f00341de87dd152504a607e8085068604a452b413d840e01fa09bca93026b0c7c48a412f810e008a094c50d0465049656984ed15be13bc2798ab5024a224a038c439082a1582019c17300e227ec0198209030d0236093808c8187137424e82b50185045626e8114824f04741cf8a64823f4634290411b81c621ca08ccd930a4a331a02bc6590ede1a1c02b406b80d615246c3406b82e609340354115812a0ac425f88fc821f0e5c2194103846e3db2053c1d5014e16e2078c5a30c8e1754078875b0bfe090c081410d82121f12042c7590ef60212084c7390e763efc3ac80848203114c2ca40fd91aa36ca07cc50703ad026613c8695086902162ea80851071002e0058434811b047426b8196806b0e3401a4087801e0166002805906e21c6c16d80bd01fa035a02cc04b011a021c11084bb06da01d402c822712aa06ac2418262811b012c04380750119021e0258087033e021c025811d2016062c404814f097609740938099071a04341e2836c813319643b4873b067e155c6a189e4810f012c046836d04420d0c25d80870132345c6b080d6810f012c23e808d0096088426c84bb06e20b0c1b68263078a06cc0848539089a03e40438769021e) (q (ReplayFast.packedGroup 6 0x29c01e84e30a66027c1f48d0f1cba010c6c8409f8c7a01fc31c805b014e00f4271853301ce33fc6c08e250087027c2eb819b02f6010c1af80ee814f0fc41f38e28807b38841f48e58807700f401d8d9e805b008402d802d0bce011e05e8045808a2cec6644045879e0f74662402d9a1e340c1ee8ca6804318ec30e86190c72096c0518585004200b468780030c7218fc1748607027603ea016c0470281008630c861d0b0a18ec31c80210006181c09d802c8043016c03f86390c7a19946d78d0f1b9a38ec72485e7038e0de471483cd008a0082051c25b00fe187430c82e10e0e1602026c05f004a0a1403f8665009a0304051825b01ba029c6e28e530c76187430c86390c7e38c42c2856901fe000a051c0c1004a0134142805b0146334471883dd1ca50306012805f009a0a1402d801510da028e06f807f0cca09e4029842f1682028a00ac07f0cca456406e8015014f09e4042c053085d005612d805b0c76187430c86390c7e161400a8e3b00060ba407d858f0241005602d807f0c7218f4332863f07aa0f4c72c84e3029214e40538055002a01961d980fa809b016c03f863b0c7a1994684806519fe0e9c04c84331a060df41eb83ad009a329a032c05b07c2343a02fc025050a017c02ec05b00ca394c687865b0f5e3374029805c80cb016c31d86390c7e00140178cf31b52196c41f405f804a0a1402d807f0c76187430c86390c7e019402f835b0c0e00146958581005e1a5445380c080bf0a1402f406580b601fc31d863905c204c471d8d0f0cb6179c0328cdc804b0a14042802501c2017e31d863f00d6017a070c07f0c76187430c8639026209f44dd81a2818f0fa41f08cd0804b022c1428085018e009407840c580b618ec31e86651c620f841f78e1701c23322012c05b00fe18ec30e86190c7218f407680c51c2e0fa41f28cc91c6a096c2718585000605fc01240f1818e38ec076c07f1a5a3f8a063c05b018e0f741e880c51c51031e045805b00fe18e431e8665018e03ac6d7804119ba031412d8e291b9a0f341ba81c70043396427181490a66051c0538e5d1b2235440cd80ed09320082075c05b0c7618f43328e5319ba0f2c71480e1874e01e4014804d021d031e02d83d9079e0ec4045863b0c3a186431f80c5198a367c710825b029216146dd8d25032236042b4818510c9031631e802904f90216045805b00fe18ec30e86190c7218f43328085074e01e404c80c5018e0f7401480e10236096c0268585072e000c002843315e2181c09d40e1997a0a2c65b40c99a0e13bc11740858116016c03f8665010a032404c80c5079e031a064c63b0c7218f4015812f0801031e6d7828b1bd103166d1828b1bb902166cf828b1bb1006631e863b0cca00643f0407f810a1f4403f40c1996e0fa46cf4085903e021417587d1018a18f412284aa814318e44c44085810a010c42586390c7a18fc16f40858c7218fc31e8d07040a18ec090881f0cca016c1c985a109ea38a46c783a7048a006416e405f8c7618e431f805e80ff18f4255807d89b2070a039c06b005d01761f18e2880b7052c549805b025e2a2a02dc07d00e62a2c549805d00b6008c055800f049d01ce01a8a9280cf13bc683405580ce0dc2010c0730d09004e00981250642008402a8a68802701fc11680f1002612aa03fc021018e2752010c14b004208b404286788043008411680a1024a0c840608427001e1eec09b807f041607e406182be8183003c6da9009057d02863ee802181f201541168125006a0c840108a7b060e29cc05584f9060901560078084804308b402a80f90042003c07080c1024a13dc25584f901d6045c434402181f201542d7822d0cf204940508321027a1904539897708ae133c164802080ab08b402a800f00d6031c4f484d3019101561168055060e00d409240f1a02e048c3bc4055895601545708ad7202e03c43268ad8818f052c060c22d01822e4202ac4ed00a9030618480848167117c003805d0a6e145c060815302a203d425680c7160211b4059812d1792355a063c219025a031a060c37101c61aec0ad408581820214110865f00aa03f4279889281fb088418f84f310d10306042865f01f90216060808501fb015411684ed01c10216042831f01fa0152042c05502061374042410380aa13b44ef40fd89ba1412070c0bb15bd021627789d880ab01540a58ad3063e003c4ee405594e20c84092805515960214564814f11ad02165388321024a0c6c4ee80e10c520c4c091808481c3148c070408589ea2aa202aca71064204948028a710636277456a822d064204945668155040e315c4bf808515a2001c32f90111592201c0818a870b3a0152042ca71058e0c6c4ee8ad50c8e165c2ea80fd010a0d0c1a3850d046629720aaca71063627741908d0d0249053e56a864d159a03c431486230c722b44538831b13ba1e9444384ff0d5a2a6a060c4e10181040e2838ab880ab01547aa81b50205053618f891c8297134c0a2c7dd09550396072891a828704841c98d0681ff0ba407d40b786aa05b405b818b031a369c42282ee81e70634079899280132c3460a800880e701cc07f831d06421eb4006879e80e71ee407f80870fb21f3c03984ef09e213b43e487c3021a1f52039c14300e613bc3e441438f3e03fc18f87ac8283108c3b240ff81fe1f743f140ff81fe) (ReplayFast.packedGroup 6 0x112016c309007d00060218309003e011c25d84dd005e032400f801300b60dc401680010586079c4a48101124d00b6000802c808f0c24023819102a611f406e40478032088408e8066808b13ec13d4043861200f401fc3c3019100f6131836d044206cc0d58043009e14e200fc03d16ea007c6ba80b9008a08841b682630152010a00fcd75003e00f45ba884300f9007e00c803f1aea00f45ba801909de007c26e8c2e808b004c3988964807b0d7c183800d024100ee278801880030004153402f80020aaa015c0011639008e0008228802b000415140058caa00ac0028007002a01640558106802b00ac08a8005802a12ac00a803d0056001401788e112de1dbc3b386871f7e008c56d8af915ea04645764023805e00ac470839f002a00f400285c300462b7408b8418804725bc3b38fbf0ede1a1c6cb805701122bca00ac02b005e0054086802f004600ac2e1803b0a1e010e00089910cce0db406a8263093645c400c83c50a720524030403d805600bc00a84bb050e12ac01dc13f0a1d00be4028015005602040fa82030fa2030c00a802b100a02040fe802e806b00044c840318002199a017c075020d005600280d101ee034432a8679002a035c009802f134e249a017c0d10caa004c01580070156124c05d40158caa034433c802b00b6131c057801501c900ae017802b0caa0094095402f805e012c08e802f006a012c26e8b0b01621112017c02b0caa0c0c00683068057021c258802b033e006404384ed15ad00ae007806b010e2bac043873100b60ab401589590ede1a1c043873109560dc402a82c30a7211343018ae6805b0004398836d044e25548b88dc6805712ec028402980021f947e28d3b089d00962778018804313b400cc021003235f40a2802195a6008456a80250e622b44002866b159d0096009814d001e242a010c013045e003448e401f8a6e02dc290401d8002086a00cc01902962b4a00cc50f01b2007400c89dd016a0c7c086891c803b012c5654017801a005a00cc00d0026247200bc013124d005626c80b28007044c61e4001800218e431e863f019100061b8863b0cca18fc03f805b0032005c000801d004a00840018fe30d2a005466280c70ab2181c6fd809904c20a7409c4015804a000c0518025036a000c03f869504f20ec400e801700b618ec31c863d0cca10bc00a85e11b521544015801f0559005603f800301c606d434a8021003a006402d86390c7a0fac1f08e211b76367c2718149028e14e46928d4506a6029470240038042009400e8001002e18ec30e86190c721614001886f0c0e00a46648e31036a005406240298c7618e400e8003004a0ba40144021804a007400080170042006402d807f0c7618f431f88e704b6095c6648045196e0f541d3807919a2104c214834b015a329c0c98523196601040dd809302f604b46554025803a008402d863b0c720d6c437800500dd007600e801704e6337200ec02100b601fc31d86390c7e007401282e11c7600a416d8095076604a44e4402980b601fc31c863f00ca036a012c01d00b601fc31d861d0c3218e431e863f0b0a36341bd8e29003e009416d8142804b005c66e80e3004218ec31c811f05e5007e010886f05d2008c050401d802e01fc30e8619003a363466e801f06910076000801700fe0b8471d8cdd0cb606d436c80ea8003005c03f863b0c7218fc00080250262337473180e30662007400f816100ee373471d856b00d62bc2012c001002e016c31e802d10ae096c0128cdd008a00a4034402d800201fc17080010042016c31d8639005a000c09d886f15e216944e4402d8002008431d86390c7e38ec7318dcd0ad603ec09481348003005c31d861d0c3218e431f85811a5600940008cdd06b60014437820f005e32da000c0e30662007c00040258cca01fc00b863b0c7218f412d825719c2337465b8005004a02641d3802b19890096002801700fe09e4666863b0c72014c14b8cc5197a15442db8c90802f009403f8665005a0264029827900621b5c00b82db0c7a18e40884031804a01fc3328279005a0264029842f1fc6022c00b863b0c7e04e401d402d8c7618f41d3807f004a09e4031805b0c72029c01e84e30a4600b46fe804707de031c70e402d8c7a005c010863910de0ba4016802309f626c200bc02500fe187430c801701ce3f8c1708031008611b430382250b01010e012807f1fc618e413c863d00b61a54053803d09c6091c30e803105c21864112905c802f01fc01282790cca005c0428098802f010c03f802504f2018c010805b0c7618e431e83a7002e138c291804706b621bc4bd40479c92394c0388e28808701fc01282790c7618e431e8413074e010c437835b1c92394c20a8e28808718f431c863b08260e9c31f820f00ba022c039841c805b008402d807f0c7618e431e899b134a26844d180e91339009600980630042016c31d863d004a0e9c209802d0f5e10a40418d0e805b18ec31e83a70826008402d83ef07ba38c421480831a05009603180450139008602d807f0c76187430c863d0c7e0a140108139041e06d465a82571b1a01dc0234021850a01fc012805f009a00840168fe30d2a007c01d8ca7196e331402d807f0c7618e431e8cdd0aa20f9466a84e30a66175c66c82ad04b100ee03f802d1fc6007c34a80e7045a016c31c863d0076))) (q (ReplayFast.packedGroup 4 0xaa003c4ab000e0082012c4fb0065008e0128046803b004c0174005803a0014028401d8046001600a801909e200040024015802a006400e84f1009d0086000802c803f010c019400b89ba002a004c01f0036006401089df005a13c402684610011007e00c8045006e00e400f802d09de13c4023804d00ae023a01cc0390076013202bc05b022e168400f4005809a0034002402d803213cc016405380a600a2021c4f700850016009803280030014000401f800a007a029c00502650126002804880a3001430a404f800a2a8a026c005142d012e0028c04808f00145114045800a2bda021c00512bd01060028ade807f00146224037800a294a019c005129100c6002890e805f0014494402d800a224a015c00512a100a60028c40802300442554015800a11f4678801e800700141748025000500460cf806d002200a400a801302c50056008819f00520e9c007806d0216148c142817b06be00ac1ad8f2f1c5606f401886c70d8a44dc88d80151de2032c0488041006e3d0c44b8e98802b38ac32d801505423a647a180d31ed5004602d806d033e171438d80cf006600d407980970136196c00883a908da14f413784d91fc500ae01581050cb60602000c013000200b40cf802900da2002016c001061200b40588d06805b0c24000802d003a) (q (ReplayFast.packedGroup 3 0x16016807b00050006016800f000600040028009080e1012002c003023a004c002800d0f4a1e4406684b7003d0006016800f06120004202400f8006073c003c01909da0102001c00f004600b400e80110006001c00a8020800f000c00e80070be602fa001c01d000e17cc01284ab06e20db402a8539008a117c1618003068611342f68e150e4e001c30087571f7e012400c810909de00fa003c013000e005c398801c800f003c0188007002f005c255400f801e007200bc029003a005c2e18035007a00b200bc017003600040294029805213ec0254025800212aa00ec01d0612032200ec023001a0072010c013004a) (ReplayFast.packedGroup 1 0x2000c255400189a60002001c7dd0003000c0008005004e000400380030016003c0934005800a006401684ed0002003c001808d1b1d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37171 : (runProg 6 (evenMask 217) (s37171,get4 s37171 0) p37171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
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
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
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
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h3 h27 h28 h46 h64 h76 h80 h87 h91 h94 h100 h103 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s37171 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4510 u100 100) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z905,(R Z5353 u100 100),Z905,Z905⟩,⟨Z1893,Z5744,Z1893,Z1893⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6528 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4955 u27 27) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u117 117),(R (R (R Z5443 u27 27) u91 91) u100 100),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2151,(R Z5847 u117 117),Z2151,Z2151⟩,⟨Z3325,(R Z6804 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),Z5066,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5509 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,Z6072,Z2401,Z2401⟩,⟨Z3586,(R Z7073 u80 80),Z3586,Z3586⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z5215 u27 27) u91 91),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1695 65),(R Z5651 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2661 u116 116),(R Z6318 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4050,(R Z7789 u116 116),Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4620 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z943 u3 3) u27 27),Z5379,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1953,(R (R Z5767 u109 109) u127 127),Z1953,Z1953⟩,⟨(R u121 Z2953 121),Z6614,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z295,Z4976,Z295,Z295⟩,⟨Z1118,(R (R (R Z5460 u27 27) u91 91) u117 117),Z1118,Z1118⟩,⟨Z2222,(R Z5869 u117 117),Z2222,Z2222⟩,⟨Z3384,(R Z6872 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5096 u27 27) u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1412 28),(R Z5534 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6128,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3649,(R Z7375 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z720 7),Z5262,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,(R Z5673 u100 100),Z1756,Z1756⟩,⟨Z2678,Z6372,Z2678,Z2678⟩,⟨Z4150,Z7827,Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4682,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,Z5400,Z980,Z980⟩,⟨(R u7 Z1990 7),Z5786,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),Z6652,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5008 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5477 u27 27) u91 91) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2245,Z5988,Z2245,Z2245⟩,⟨Z3446,Z6895,Z3446,Z3446⟩⟩,⟨⟨(R Z545 u91 91),(R Z5135 u100 100),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1499,(R Z5576 u127 127),Z1499,Z1499⟩,⟨(R u57 Z2512 57),Z6192,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3787,(R Z7520 u116 116),Z3787,Z3787⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5288 u109 109) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1805,(R (R Z5697 u100 100) u127 127),Z1805,Z1805⟩,⟨(R u126 Z2813 126),Z6424,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R (R Z4324 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4928,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5426 u27 27) u91 91),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2070,(R Z5826 u109 109),Z2070,Z2070⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6708,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5038 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R (R (R Z5493 u27 27) u91 91) u127 127),Z1222,Z1222⟩,⟨(R u76 Z2287 76),Z6026,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3517,Z6946,Z3517,Z3517⟩⟩,⟨⟨Z618,Z5178,Z618,Z618⟩,⟨(R u28 Z1611 28),Z5610,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2612 u116 116),Z6252,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3833,(R Z7665 u116 116),Z3833,Z3833⟩⟩,⟨⟨Z873,(R (R Z5321 u27 27) u91 91),Z873,Z873⟩,⟨Z1830,Z5723,Z1830,Z1830⟩,⟨Z2840,Z6472,Z2840,Z2840⟩,(R (R Z4362 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4528,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z5357 u100 100),Z909,Z909⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),Z5754,(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨Z2920,Z6576,Z2920,Z2920⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4959 u27 27) u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R (R (R Z5447 u27 27) u91 91) u100 100),Z1079,Z1079⟩,⟨(R Z2183 u110 110),(R Z5851 u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3351,(R Z6816 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z440,Z5079,Z440,Z440⟩,⟨Z1288,Z5514,Z1288,Z1288⟩,⟨Z2413,Z6082,Z2413,Z2413⟩,⟨Z3606,Z7158,Z3606,Z3606⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5220 u27 27) u91 91),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),(R Z5657 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R Z6332 u80 80),Z2665,Z2665⟩,⟨Z4080,Z7798,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4634 u109 109) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z5383,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1963,Z5774,Z1963,Z1963⟩,⟨(R u121 Z2957 121),(R Z6622 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4987 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u94 94),(R (R (R Z5465 u27 27) u91 91) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2230,Z5956,Z2230,Z2230⟩,⟨Z3390,(R Z6881 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z485,(R (R Z5100 u27 27) u91 91),Z485,Z485⟩,⟨Z1447,Z5545,Z1447,Z1447⟩,⟨Z2459,Z6144,Z2459,Z2459⟩,⟨Z3666,(R (R Z7409 u80 80) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z742 71),(R Z5269 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u100 100),(R (R Z5679 u100 100) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2682,Z6382,Z2682,Z2682⟩,⟨(R Z4240 u117 117),Z7843,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4716 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z984 28),Z5406,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1996 7),(R Z5794 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),(R Z6666 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z335 7),Z5014,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1195,(R (R (R Z5481 u27 27) u91 91) u109 109),Z1195,Z1195⟩,⟨Z2253,Z6002,Z2253,Z2253⟩,⟨Z3472,(R Z6899 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z587 76),Z5146,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1568,(R Z5580 u127 127),Z1568,Z1568⟩,⟨(R u121 Z2542 121),Z6208,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3803,(R Z7566 u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z817 1),Z5298,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u103 103),(R (R Z5701 u100 100) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2821 u117 117),Z6436,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4331 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z4937 u27 27) u91 91),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1025,(R (R (R Z5431 u27 27) u91 91) u100 100),Z1025,Z1025⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5832 u109 109) u117 117),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3231,Z6714,Z3231,Z3231⟩⟩,⟨⟨(R Z386 u80 80),(R Z5043 u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1226,(R (R Z5497 u27 27) u91 91),Z1226,Z1226⟩,⟨(R u46 Z2304 46),Z6036,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3524,(R Z6980 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z625,Z5185,Z625,Z625⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5623,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2623,Z6272,Z2623,Z2623⟩,⟨Z3859,(R Z7683 u116 116),Z3859,Z3859⟩⟩,⟨⟨Z882,(R (R Z5325 u27 27) u91 91),Z882,Z882⟩,⟨Z1834,(R Z5729 u109 109),Z1834,Z1834⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6486 u116 116),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4564,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,(R Z5365 u109 109),Z913,Z913⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z5759,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6592,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z268,(R (R Z4963 u27 27) u91 91),Z268,Z268⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5451 u27 27) u91 91) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2189,(R Z5858 u117 117),Z2189,Z2189⟩,⟨Z3357,Z6855,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z5088 u27 27) u91 91),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1322,Z5519,Z1322,Z1322⟩,⟨Z2425,(R Z6096 u116 116),Z2425,Z2425⟩,⟨Z3613,(R Z7189 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5227 u109 109),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1724,(R Z5663 u100 100),Z1724,Z1724⟩,⟨Z2670,(R (R Z6342 u80 80) u116 116),Z2670,Z2670⟩,⟨Z4096,Z7808,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4642 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z972 28),Z5388,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1972 u110 110),(R Z5778 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2961 121),Z6634,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4995 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5469 u27 27) u91 91) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2237,Z5968,Z2237,Z2237⟩,⟨Z3422,(R Z6886 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z5107 u109 109),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5559 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2472,(R Z6162 u116 116),Z2472,Z2472⟩,⟨Z3696,(R (R Z7477 u80 80) u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z749 71),Z5275,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z5687 u100 100),Z1765,Z1765⟩,⟨Z2686,(R Z6396 u116 116),Z2686,Z2686⟩,Z4280⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4910,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z988 28),Z5415,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2041,Z5805,Z2041,Z2041⟩,⟨(R u121 Z3058 121),Z6680,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z339 7),Z5026,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1203,(R (R (R Z5485 u27 27) u91 91) u109 109),Z1203,Z1203⟩,⟨Z2269,Z6010,Z2269,Z2269⟩,⟨Z3493,Z6923,Z3493,Z3493⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z5155,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R Z1578 u27 27),(R Z5585 u127 127),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2576,(R Z6226 u116 116),Z2576,Z2576⟩,⟨Z3823,(R Z7625 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5309 u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R (R Z5707 u100 100) u127 127),Z1822,Z1822⟩,⟨Z2828,Z6446,Z2828,Z2828⟩,(R (R (R Z4340 u27 27) u91 91) u109 109)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z4943,(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨Z1038,(R (R (R Z5435 u27 27) u91 91) u109 109),Z1038,Z1038⟩,⟨(R u57 Z2099 57),(R (R Z5837 u109 109) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3317,Z6730,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),Z5048,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1231 u87 87),(R (R Z5501 u27 27) u91 91),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6044 u80 80),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3547,(R Z7014 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z646,(R Z5200 u109 109),Z646,Z646⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5631 u109 109) u127 127),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2651,(R Z6288 u116 116),Z2651,Z2651⟩,⟨Z3866,Z7771,Z3866,Z3866⟩⟩,⟨⟨Z890,Z5342,Z890,Z890⟩,⟨Z1838,(R Z5734 u117 117),Z1838,Z1838⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6504,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4595,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z938 u3 3) u27 27),Z5373,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1928,(R Z5763 u109 109),Z1928,Z1928⟩,⟨(R u121 Z2949 121),Z6604,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z288,(R Z4967 u100 100),Z288,Z288⟩,⟨Z1106,(R (R Z5455 u27 27) u91 91),Z1106,Z1106⟩,⟨Z2207,(R Z5864 u117 117),Z2207,Z2207⟩,⟨Z3375,(R Z6861 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z476,(R (R Z5092 u27 27) u91 91),Z476,Z476⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5527 u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z6112 u80 80),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3642,(R Z7298 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z713 7),(R Z5239 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,(R Z5667 u100 100),Z1743,Z1743⟩,⟨Z2674,Z6356,Z2674,Z2674⟩,⟨Z4116,(R Z7817 u116 116),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4648 u109 109) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R Z5394 u109 109),Z976,Z976⟩,⟨(R u7 Z1981 7),(R Z5782 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6644,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5000 u100 100),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2241,Z5976,Z2241,Z2241⟩,⟨Z3430,Z6890,Z3430,Z3430⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z5129 u100 100),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R Z1495 u94 94),(R Z5564 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z6176 u80 80),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3775,Z7494,Z3775,Z3775⟩⟩,⟨⟨(R Z779 u12 12),Z5279,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1788 u3 3),(R Z5691 u100 100),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6416,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4319 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4917 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,(R (R Z5420 u27 27) u91 91),Z999,Z999⟩,⟨Z2052,(R Z5820 u109 109),Z2052,Z2052⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6694 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5033 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1208,(R (R Z5489 u27 27) u91 91),Z1208,Z1208⟩,⟨(R u76 Z2275 76),Z6018,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3501,(R Z6939 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z605,(R (R Z5168 u109 109) u117 117),Z605,Z605⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5591 u100 100),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2607 u116 116),(R Z6236 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3827,(R Z7641 u116 116),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5317 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,Z5712,Z1826,Z1826⟩,⟨Z2834,Z6462,Z2834,Z2834⟩,(R (R Z4347 u27 27) u91 91)⟩⟩,⟨⟨⟨Z194,Z4949,Z194,Z194⟩,⟨Z1049,(R (R (R Z5439 u27 27) u91 91) u117 117),Z1049,Z1049⟩,⟨(R u121 Z2123 121),(R Z5843 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,(R Z6781 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),Z5054,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5505 u27 27) u91 91) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6056,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3564,(R Z7034 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5210 u27 27) u91 91) u100 100),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1672 1),Z5644,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,(R Z6304 u80 80),Z2657,Z2657⟩,⟨Z3881,Z7777,Z3881,Z3881⟩⟩,⟨⟨Z899,Z5346,Z899,Z899⟩,⟨Z1877,Z5738,Z1877,Z1877⟩,⟨Z2888,Z6518,Z2888,Z2888⟩,(R Z4487 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4516,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,(R Z5354 u100 100),Z906,Z906⟩,⟨Z1894,Z5745,Z1894,Z1894⟩,⟨(R (R Z2904 u54 54) u64 64),Z6532,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4956 u27 27) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R (R Z5444 u27 27) u91 91) u100 100),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2164,(R Z5848 u117 117),Z2164,Z2164⟩,⟨Z3326,Z6806,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),Z5071,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5510,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2402,Z6074,Z2402,Z2402⟩,⟨Z3589,(R (R Z7080 u80 80) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z657,(R (R Z5216 u27 27) u91 91),Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5653 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2662 u116 116),(R Z6320 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R (R Z4062 u27 27) u91 91),Z7791,(R (R Z4062 u27 27) u91 91),(R (R Z4062 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4624 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,Z5380,Z947,Z947⟩,⟨Z1954,(R Z5770 u117 117),Z1954,Z1954⟩,⟨(R u121 Z2954 121),Z6616,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z296,(R Z4978 u127 127),Z296,Z296⟩,⟨Z1121,(R (R Z5462 u27 27) u91 91),Z1121,Z1121⟩,⟨Z2223,(R (R Z5871 u117 117) u127 127),Z2223,Z2223⟩,⟨Z3385,Z6874,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z5097 u27 27) u91 91),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5538 u117 117),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2454,Z6136,Z2454,Z2454⟩,⟨Z3651,(R Z7390 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z722 7),(R Z5264 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z5674 u100 100),Z1757,Z1757⟩,⟨Z2679,Z6374,Z2679,Z2679⟩,⟨Z4182,(R Z7828 u116 116),Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4688,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z981 28),Z5401,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1992 7),(R Z5787 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z6656,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),Z5009,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R (R Z5478 u27 27) u91 91),Z1182,Z1182⟩,⟨Z2247,Z5996,Z2247,Z2247⟩,⟨Z3469,Z6896,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z574 76),(R Z5136 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,(R Z5577 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6200,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3789,(R Z7544 u116 116),Z3789,Z3789⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5291 u109 109) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5698 u100 100) u117 117),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u126 Z2815 126),Z6428,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4327 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,(R Z4929 u109 109),Z141,Z141⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R (R Z5427 u27 27) u91 91) u117 117),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2071,(R (R Z5828 u109 109) u117 117),Z2071,Z2071⟩,⟨(R u126 Z3197 126),(R Z6710 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),Z5039,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1223,(R (R Z5494 u27 27) u91 91),Z1223,Z1223⟩,⟨(R Z2289 u100 100),Z6028,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3519,Z6947,Z3519,Z3519⟩⟩,⟨⟨Z620,Z5180,Z620,Z620⟩,⟨(R u28 Z1612 28),(R Z5613 u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2613,Z6260,Z2613,Z2613⟩,⟨Z3835,(R Z7671 u116 116),Z3835,Z3835⟩⟩,⟨⟨Z875,(R (R Z5322 u27 27) u91 91),Z875,Z875⟩,⟨Z1831,(R Z5725 u109 109),Z1831,Z1831⟩,⟨Z2850,Z6476,Z2850,Z2850⟩,(R (R Z4363 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4546,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z910,(R (R Z5359 u100 100) u117 117),Z910,Z910⟩,⟨(R (R Z1919 u103 103) u109 109),Z5755,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6580,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z247,(R (R Z4960 u27 27) u91 91),Z247,Z247⟩,⟨Z1082,(R (R (R Z5448 u27 27) u91 91) u100 100),Z1082,Z1082⟩,⟨(R Z2185 u110 110),(R Z5852 u127 127),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3352,Z6817,Z3352,Z3352⟩⟩,⟨⟨Z459,(R Z5080 u109 109),Z459,Z459⟩,⟨(R u28 Z1290 28),Z5516,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2415,Z6084,Z2415,Z2415⟩,⟨Z3609,(R Z7165 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z5221 u27 27) u91 91) u127 127),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1706,(R Z5658 u100 100),Z1706,Z1706⟩,⟨Z2667,(R Z6334 u80 80),Z2667,Z2667⟩,⟨Z4082,Z7799,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4636 u109 109) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z5384,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1966,(R Z5775 u117 117),Z1966,Z1966⟩,⟨(R u121 Z2958 121),(R Z6624 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4991 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u94 94),(R (R Z5466 u27 27) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2232,Z5958,Z2232,Z2232⟩,⟨Z3412,(R Z6883 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z486,(R (R (R Z5101 u27 27) u91 91) u127 127),Z486,Z486⟩,⟨Z1461,Z5549,Z1461,Z1461⟩,⟨Z2461,Z6148,Z2461,Z2461⟩,⟨Z3689,(R Z7411 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z745 71),Z5270,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u100 100),(R (R (R Z5683 u100 100) u109 109) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2683,Z6384,Z2683,Z2683⟩,⟨(R (R Z4254 u27 27) u91 91),(R Z7844 u116 116),(R (R Z4254 u27 27) u91 91),(R (R Z4254 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4720 u117 117) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z985 28),(R Z5411 u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1997 7),(R (R Z5795 u109 109) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z6668 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z336 7),Z5016,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1197,(R (R (R Z5482 u27 27) u91 91) u109 109),Z1197,Z1197⟩,⟨Z2254,Z6004,Z2254,Z2254⟩,⟨Z3473,Z6900,Z3473,Z3473⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z5148,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1569,(R Z5581 u117 117),Z1569,Z1569⟩,⟨(R u121 Z2547 121),Z6212,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3805,(R Z7576 u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z823 1),Z5301,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1819,Z1819⟩,⟨Z2825,Z6440,Z2825,Z2825⟩,(R (R Z4334 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z4940 u100 100),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1027,(R (R Z5432 u27 27) u91 91),Z1027,Z1027⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z5833 u109 109) u117 117),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6715,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z387,Z5045,Z387,Z387⟩,⟨Z1227,(R (R (R Z5498 u27 27) u91 91) u127 127),Z1227,Z1227⟩,⟨Z2310,Z6038,Z2310,Z2310⟩,⟨Z3528,(R Z6990 u116 116),Z3528,Z3528⟩⟩,⟨⟨Z626,Z5190,Z626,Z626⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5625 u109 109),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2632,Z6276,Z2632,Z2632⟩,⟨Z3860,(R Z7710 u116 116),Z3860,Z3860⟩⟩,⟨⟨Z884,(R (R (R Z5326 u27 27) u91 91) u127 127),Z884,Z884⟩,⟨Z1835,(R Z5730 u109 109),Z1835,Z1835⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z6488 u116 116),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,(R Z4390 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4578,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z914,Z5366,Z914,Z914⟩,⟨Z1924,(R Z5760 u127 127),Z1924,Z1924⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6596 u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z269,(R (R Z4964 u27 27) u91 91),Z269,Z269⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5452 u27 27) u91 91) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2194,Z5860,Z2194,Z2194⟩,⟨Z3359,Z6856,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5089 u27 27) u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5520 u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2426,Z6100,Z2426,Z2426⟩,⟨Z3620,(R Z7285 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z705,(R Z5231 u117 117),Z705,Z705⟩,⟨Z1726,(R (R Z5664 u100 100) u109 109),Z1726,Z1726⟩,⟨Z2671,(R (R Z6344 u80 80) u116 116),Z2671,Z2671⟩,⟨Z4098,(R Z7810 u116 116),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4643 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,(R Z5389 u127 127),Z973,Z973⟩,⟨(R Z1974 u110 110),(R Z5779 u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2962 121),Z6636,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4996 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R Z5470 u27 27) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2238,(R Z5970 u80 80),Z2238,Z2238⟩,⟨Z3425,Z6887,Z3425,Z3425⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5108,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1484,(R Z5561 u109 109),Z1484,Z1484⟩,⟨Z2485,(R Z6164 u116 116),Z2485,Z2485⟩,⟨Z3754,(R (R Z7481 u80 80) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z751 71),(R Z5276 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R Z5688 u100 100),Z1773,Z1773⟩,⟨Z2689,Z6400,Z2689,Z2689⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4911,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R Z5417 u127 127),Z989,Z989⟩,⟨Z2042,Z5814,Z2042,Z2042⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z6682 u116 116),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z5027,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1205,(R (R (R Z5486 u27 27) u91 91) u109 109),Z1205,Z1205⟩,⟨Z2271,Z6012,Z2271,Z2271⟩,⟨Z3495,(R Z6933 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5163,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R Z1579 u27 27),(R Z5586 u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6228 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3824,(R Z7628 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5314 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z5709 u109 109),Z1823,Z1823⟩,⟨Z2829,Z6448,Z2829,Z2829⟩,(R (R Z4342 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4945,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1044,(R (R Z5436 u27 27) u91 91),Z1044,Z1044⟩,⟨(R u121 Z2112 121),Z5840,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,Z6748,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z405 1),(R Z5051 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1232 u87 87),(R (R (R Z5502 u27 27) u91 91) u127 127),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6046,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3548,Z7017,Z3548,Z3548⟩⟩,⟨⟨(R Z647 u109 109),Z5206,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1659,Z5636,Z1659,Z1659⟩,⟨Z2652,Z6292,Z2652,Z2652⟩,⟨Z3868,Z7772,Z3868,Z3868⟩⟩,⟨⟨Z892,Z5343,Z892,Z892⟩,⟨Z1871,Z5735,Z1871,Z1871⟩,⟨Z2878,Z6508,Z2878,Z2878⟩,(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4603,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u3 3),(R Z5374 u109 109),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1931,(R (R Z5764 u109 109) u117 117),Z1931,Z1931⟩,⟨(R u121 Z2950 121),Z6608,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z290,Z4968,Z290,Z290⟩,⟨Z1108,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1108,Z1108⟩,⟨Z2217,Z5866,Z2217,Z2217⟩,⟨Z3376,Z6864,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5093 u27 27) u91 91),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1405 28),(R (R Z5528 u100 100) u117 117),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2449 u103 103) u109 109),Z6116,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3644,Z7307,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z714 7),Z5258,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,(R (R Z5668 u100 100) u117 117),Z1744,Z1744⟩,⟨Z2675,Z6360,Z2675,Z2675⟩,⟨(R Z4120 u127 127),(R Z7821 u116 116),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z977,(R Z5395 u109 109),Z977,Z977⟩,⟨(R u7 Z1984 7),(R Z5783 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6646 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5004 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z5474 u27 27) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,Z5980,Z2242,Z2242⟩,⟨Z3441,Z6892,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z520 76),(R Z5131 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1496 u94 94),(R (R Z5565 u109 109) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6180,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3776,Z7496,Z3776,Z3776⟩⟩,⟨⟨(R Z780 u12 12),(R Z5281 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1789 u3 3),(R Z5693 u100 100),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6418,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4320 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4919,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,(R (R Z5421 u27 27) u91 91),Z1002,Z1002⟩,⟨Z2053,(R Z5821 u109 109),Z2053,Z2053⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6700,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5034 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1219,(R (R (R Z5490 u27 27) u91 91) u117 117),Z1219,Z1219⟩,⟨(R u76 Z2278 76),Z6020,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3503,(R Z6940 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z606,(R Z5170 u109 109),Z606,Z606⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R Z5596 u100 100),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R Z2608 u116 116),Z6240,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3828,Z7656,Z3828,Z3828⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5318 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z5713 u117 117),Z1827,Z1827⟩,⟨Z2836,Z6464,Z2836,Z2836⟩,(R (R (R Z4354 u27 27) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4952 u27 27) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u87 87),(R (R Z5440 u27 27) u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u121 Z2125 121),Z5844,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,(R Z6787 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5058 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),(R (R Z5506 u27 27) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6060,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3581,(R Z7036 u116 116),Z3581,Z3581⟩⟩,⟨⟨Z652,(R (R Z5211 u27 27) u91 91),Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5647 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z6306 u80 80),Z2658,Z2658⟩,⟨Z3882,(R Z7780 u116 116),Z3882,Z3882⟩⟩,⟨⟨Z901,Z5347,Z901,Z901⟩,⟨Z1879,Z5740,Z1879,Z1879⟩,⟨Z2897,Z6520,Z2897,Z2897⟩,(R Z4490 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4522 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,(R (R Z5355 u100 100) u109 109),Z907,Z907⟩,⟨Z1895,Z5750,Z1895,Z1895⟩,⟨Z2908,Z6570,Z2908,Z2908⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4957 u27 27) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R (R Z5445 u27 27) u91 91) u100 100),Z1076,Z1076⟩,⟨Z2171,(R (R Z5849 u117 117) u127 127),Z2171,Z2171⟩,⟨Z3328,Z6807,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5073 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z5512,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2404,Z6076,Z2404,Z2404⟩,⟨Z3591,(R Z7126 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z663,(R (R (R Z5218 u27 27) u91 91) u117 117),Z663,Z663⟩,⟨(R u65 Z1700 65),(R (R Z5655 u100 100) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u116 116),(R Z6324 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R Z4064 u27 27) u91 91),(R Z7792 u116 116),(R (R Z4064 u27 27) u91 91),(R (R Z4064 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4630 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5381 u127 127),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1957,Z5772,Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z6618,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z297,(R Z4979 u100 100),Z297,Z297⟩,⟨(R Z1123 u94 94),(R (R (R Z5463 u27 27) u91 91) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2224,(R Z5872 u127 127),Z2224,Z2224⟩,⟨Z3386,(R Z6876 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z483,(R (R (R Z5098 u27 27) u91 91) u117 117),Z483,Z483⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5543 u109 109),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u46 Z2456 46),Z6138,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3661,Z7392,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z723 7),Z5266,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,(R (R Z5676 u100 100) u117 117),Z1758,Z1758⟩,⟨Z2680,Z6376,Z2680,Z2680⟩,⟨Z4200,(R Z7832 u116 116),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4706 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R Z5402 u127 127),Z982,Z982⟩,⟨(R u7 Z1993 7),(R Z5788 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z6660,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z5010,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1187,(R (R Z5479 u27 27) u91 91),Z1187,Z1187⟩,⟨Z2248,Z5998,Z2248,Z2248⟩,⟨Z3470,Z6897,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z576 76),Z5138,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1555,Z5578,Z1555,Z1555⟩,⟨(R u121 Z2535 121),Z6202,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3795,(R Z7559 u116 116),Z3795,Z3795⟩⟩,⟨⟨Z811,(R Z5294 u117 117),Z811,Z811⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5699 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u126 Z2816 126),Z6430,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4328 u27 27) u91 91)⟩⟩,⟨⟨⟨Z157,Z4932,Z157,Z157⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z5429 u27 27) u91 91),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2072,(R Z5829 u109 109),Z2072,Z2072⟩,⟨(R u126 Z3204 126),(R Z6712 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z367 71),Z5040,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1224,Z1224⟩,⟨(R u46 Z2297 46),Z6030,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3521,(R Z6957 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z621,Z5181,Z621,Z621⟩,⟨Z1614,Z5615,Z1614,Z1614⟩,⟨Z2619,Z6264,Z2619,Z2619⟩,⟨Z3854,(R Z7680 u116 116),Z3854,Z3854⟩⟩,⟨⟨Z877,(R (R (R Z5323 u27 27) u91 91) u117 117),Z877,Z877⟩,⟨Z1832,(R Z5726 u109 109),Z1832,Z1832⟩,⟨Z2851,Z6480,Z2851,Z2851⟩,(R (R (R Z4367 u27 27) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4552 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z911,(R Z5360 u100 100),Z911,Z911⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5757 u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6584,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z259,(R (R Z4961 u27 27) u91 91),Z259,Z259⟩,⟨Z1088,(R (R (R Z5449 u27 27) u91 91) u100 100),Z1088,Z1088⟩,⟨(R Z2187 u110 110),Z5854,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3353,(R Z6827 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z461 u12 12),Z5082,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1302 28),(R Z5517 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2418,Z6092,Z2418,Z2418⟩,⟨Z3610,(R Z7172 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5222,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1712,(R Z5660 u100 100),Z1712,Z1712⟩,⟨Z2668,(R Z6336 u80 80),Z2668,Z2668⟩,⟨Z4084,(R Z7801 u116 116),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4638 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R Z5386 u117 117),Z970,Z970⟩,⟨Z1969,Z5776,Z1969,Z1969⟩,⟨(R u121 Z2959 121),Z6628,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4992 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),(R (R Z5467 u27 27) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2233,Z5960,Z2233,Z2233⟩,⟨Z3413,Z6884,Z3413,Z3413⟩⟩,⟨⟨Z491,Z5102,Z491,Z491⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5551 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,Z6152,Z2463,Z2463⟩,⟨Z3691,(R (R Z7442 u80 80) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z746 71),Z5271,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u100 100),(R (R Z5685 u100 100) u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2684,Z6392,Z2684,Z2684⟩,⟨(R (R Z4255 u27 27) u91 91),Z7847,(R (R Z4255 u27 27) u91 91),(R (R Z4255 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4906 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R Z5413 u117 117),Z986,Z986⟩,⟨Z2030,Z5800,Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6672,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5017 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1198,(R (R (R Z5483 u27 27) u91 91) u109 109),Z1198,Z1198⟩,⟨Z2256,Z6006,Z2256,Z2256⟩,⟨Z3475,(R Z6915 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5151,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1574 u27 27),(R Z5582 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2548 121),Z6216,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3806,(R Z7586 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z840 65),Z5304,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R Z5705 u100 100),Z1820,Z1820⟩,⟨Z2826,(R Z6442 u116 116),Z2826,Z2826⟩,(R (R Z4336 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4941,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1030,(R (R Z5433 u27 27) u91 91),Z1030,Z1030⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6719,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5046 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1228,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1228,Z1228⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6040,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3545,Z7005,Z3545,Z3545⟩⟩,⟨⟨Z628,(R Z5191 u127 127),Z628,Z628⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5628 u109 109) u117 117),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2634,Z6280,Z2634,Z2634⟩,⟨Z3861,(R Z7730 u116 116),Z3861,Z3861⟩⟩,⟨⟨Z887,(R Z5328 u100 100),Z887,Z887⟩,⟨Z1836,(R (R Z5731 u109 109) u127 127),Z1836,Z1836⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6492,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4582,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z915,Z5370,Z915,Z915⟩,⟨Z1925,(R Z5761 u109 109),Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z6600,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R (R (R Z4965 u27 27) u91 91) u127 127),Z270,Z270⟩,⟨Z1103,(R (R (R (R Z5453 u27 27) u91 91) u100 100) u127 127),Z1103,Z1103⟩,⟨Z2196,(R Z5862 u127 127),Z2196,Z2196⟩,⟨Z3372,Z6858,Z3372,Z3372⟩⟩,⟨⟨Z472,(R (R (R Z5090 u27 27) u91 91) u100 100),Z472,Z472⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5524 u100 100) u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2427,Z6104,Z2427,Z2427⟩,⟨Z3632,(R Z7292 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z707 7),(R Z5234 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z5665 u100 100),Z1729,Z1729⟩,⟨Z2672,(R Z6348 u80 80),Z2672,Z2672⟩,⟨(R Z4108 u117 117),Z7812,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨Z35,(R Z4644 u109 109),Z35,Z35⟩,⟨Z974,(R Z5390 u109 109),Z974,Z974⟩,⟨(R Z1975 u110 110),Z5780,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2963 121),Z6638,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4997 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z5471 u27 27) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2239,(R Z5972 u80 80),Z2239,Z2239⟩,⟨Z3427,Z6888,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u27 27),(R Z5127 u100 100),(R (R (R Z517 u3 3) u12 12) u27 27),(R (R (R Z517 u3 3) u12 12) u27 27)⟩,⟨Z1485,(R (R Z5562 u109 109) u117 117),Z1485,Z1485⟩,⟨(R (R Z2501 u110 110) u128 128),Z6168,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3756,(R (R Z7484 u80 80) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z754 u80 80),(R Z5277 u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1779,(R (R Z5689 u100 100) u117 117),Z1779,Z1779⟩,⟨Z2692,Z6404,Z2692,Z2692⟩,(R (R Z4316 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4913 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z990 28),(R (R Z5418 u27 27) u91 91),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2044,(R Z5816 u127 127),Z2044,Z2044⟩,⟨Z3071,(R Z6684 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),(R Z5031 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1206,(R (R (R (R Z5487 u27 27) u91 91) u109 109) u127 127),Z1206,Z1206⟩,⟨(R u76 Z2272 76),Z6014,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3498,(R Z6937 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z599,(R Z5165 u109 109),Z599,Z599⟩,⟨Z1582,(R Z5588 u100 100),Z1582,Z1582⟩,⟨(R (R Z2582 u54 54) u58 58),Z6232,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3825,(R Z7630 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5315 u27 27) u91 91) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z5710,Z1824,Z1824⟩,⟨Z2830,Z6452,Z2830,Z2830⟩,(R (R Z4343 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4946,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1046,(R (R Z5437 u27 27) u91 91),Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z5841,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z6749 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R Z5052 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1233 u87 87),(R (R (R Z5503 u27 27) u91 91) u117 117),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6048,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3550,(R Z7025 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5208 u27 27) u91 91),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u1 Z1663 1),Z5641,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2655,(R Z6296 u80 80),Z2655,Z2655⟩,⟨Z3875,(R Z7774 u116 116),Z3875,Z3875⟩⟩,⟨⟨Z894,(R Z5344 u109 109),Z894,Z894⟩,⟨Z1874,Z5736,Z1874,Z1874⟩,⟨Z2884,Z6512,Z2884,Z2884⟩,(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z941 u3 3) u27 27),Z5375,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z1937,(R Z5765 u109 109),Z1937,Z1937⟩,⟨(R u121 Z2951 121),Z6610,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z293,(R Z4971 u109 109),Z293,Z293⟩,⟨Z1114,(R (R Z5457 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2219,(R Z5867 u127 127),Z2219,Z2219⟩,⟨Z3378,Z6865,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5094 u27 27) u91 91) u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1407 28),(R Z5529 u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6120,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3645,Z7320,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z716 7),Z5259,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,(R Z5669 u100 100),Z1746,Z1746⟩,⟨Z2676,Z6368,Z2676,Z2676⟩,⟨(R (R Z4130 u27 27) u91 91),Z7823,(R (R Z4130 u27 27) u91 91),(R (R Z4130 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4667,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z978 28),(R (R Z5396 u109 109) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1986 7),(R Z5784 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6648 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z5006,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z5475 u27 27) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2243,Z5982,Z2243,Z2243⟩,⟨Z3443,Z6893,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z523 76),(R Z5132 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1497 u94 94),Z5569,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6184,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3778,(R Z7499 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R Z781 u12 12),Z5283,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1790 u3 3),(R Z5695 u100 100),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u126 Z2809 126),Z6420,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R (R Z4322 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1008,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1008,Z1008⟩,⟨Z2054,(R (R Z5822 u109 109) u127 127),Z2054,Z2054⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6702 u116 116),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5035 u109 109) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1220,(R (R Z5491 u27 27) u91 91),Z1220,Z1220⟩,⟨(R u76 Z2281 76),(R Z6022 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3505,(R Z6941 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z609,(R Z5174 u117 117),Z609,Z609⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R Z5600 u109 109),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R Z2610 u116 116),Z6244,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3829,(R Z7658 u116 116),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5319 u27 27) u91 91) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z5715,Z1828,Z1828⟩,⟨Z2837,Z6466,Z2837,Z2837⟩,(R (R (R Z4356 u27 27) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4953 u27 27) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5441 u27 27) u91 91),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u46 Z2147 46),Z5845,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3323,(R Z6792 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),Z5060,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5507 u27 27) u91 91) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6068,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3583,(R Z7051 u116 116),Z3583,Z3583⟩⟩,⟨⟨Z653,(R (R Z5212 u27 27) u91 91),Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z5648 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,(R Z6308 u80 80),Z2659,Z2659⟩,⟨Z3884,Z7781,Z3884,Z3884⟩⟩,⟨⟨Z903,(R Z5348 u117 117),Z903,Z903⟩,⟨Z1885,Z5741,Z1885,Z1885⟩,⟨(R (R Z2899 u54 54) u64 64),Z6524,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4502 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4524 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,(R Z5356 u100 100),Z908,Z908⟩,⟨Z1897,(R Z5753 u109 109),Z1897,Z1897⟩,⟨Z2914,Z6572,Z2914,Z2914⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4958 u27 27) u91 91) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R (R (R (R Z5446 u27 27) u91 91) u100 100) u109 109),Z1077,Z1077⟩,⟨Z2177,Z5850,Z2177,Z2177⟩,⟨Z3335,Z6812,Z3335,Z3335⟩⟩,⟨⟨Z436,(R Z5076 u100 100),Z436,Z436⟩,⟨(R Z1282 u91 91),(R Z5513 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2407,Z6080,Z2407,Z2407⟩,⟨Z3596,Z7141,Z3596,Z3596⟩⟩,⟨⟨Z683,(R (R Z5219 u27 27) u91 91),Z683,Z683⟩,⟨(R u65 Z1701 65),(R Z5656 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2664 u116 116),(R Z6328 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4074 u100 100),(R Z7796 u116 116),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4632 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u87 87),(R Z5382 u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1962,(R Z5773 u127 127),Z1962,Z1962⟩,⟨(R u121 Z2956 121),Z6620,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z298,(R Z4983 u109 109),Z298,Z298⟩,⟨(R Z1124 u94 94),(R (R Z5464 u27 27) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2226,Z5954,Z2226,Z2226⟩,⟨Z3388,(R Z6879 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z484,(R (R Z5099 u27 27) u91 91),Z484,Z484⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5544,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u46 Z2458 46),Z6140,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3663,(R Z7398 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z725 7),Z5268,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1759 u100 100),(R Z5678 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2681,Z6380,Z2681,Z2681⟩,⟨(R Z4224 u109 109),Z7834,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4707 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z983,Z5405,Z983,Z983⟩,⟨(R u7 Z1995 7),(R (R Z5792 u109 109) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z6664,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z334,(R Z5013 u109 109),Z334,Z334⟩,⟨Z1193,(R (R (R Z5480 u27 27) u91 91) u127 127),Z1193,Z1193⟩,⟨Z2250,Z6000,Z2250,Z2250⟩,⟨Z3471,Z6898,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z581 76),Z5142,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1557,Z5579,Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z6204,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3799,(R Z7562 u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u1 Z814 1),Z5295,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5700 u100 100),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u126 Z2818 126),Z6432,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4330 u27 27) u91 91)⟩⟩,⟨⟨⟨Z160,(R Z4933 u117 117),Z160,Z160⟩,⟨Z1023,(R (R (R Z5430 u27 27) u91 91) u127 127),Z1023,Z1023⟩,⟨Z2076,(R (R Z5831 u109 109) u127 127),Z2076,Z2076⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6713,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z5042,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1225,(R (R Z5496 u27 27) u91 91),Z1225,Z1225⟩,⟨(R u46 Z2299 46),Z6032,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3522,Z6959,Z3522,Z3522⟩⟩,⟨⟨Z623,Z5184,Z623,Z623⟩,⟨(R u28 Z1623 28),(R Z5617 u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2620,Z6268,Z2620,Z2620⟩,⟨Z3858,Z7682,Z3858,Z3858⟩⟩,⟨⟨Z879,(R (R Z5324 u27 27) u91 91),Z879,Z879⟩,⟨Z1833,(R (R Z5728 u109 109) u117 117),Z1833,Z1833⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6484,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R (R (R Z4368 u27 27) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4560 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z912,(R Z5361 u100 100),Z912,Z912⟩,⟨(R (R Z1922 u109 109) u117 117),Z5758,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2928 u128 128),Z6588,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z267,(R (R (R Z4962 u27 27) u91 91) u117 117),Z267,Z267⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R (R Z5450 u27 27) u91 91) u100 100) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2188 u110 110),Z5855,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3355,(R Z6837 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z467 76),Z5086,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5518,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2423,(R Z6094 u116 116),Z2423,Z2423⟩,⟨Z3611,Z7175,Z3611,Z3611⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5223 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1723,(R Z5661 u100 100),Z1723,Z1723⟩,⟨Z2669,(R Z6340 u80 80),Z2669,Z2669⟩,⟨(R Z4092 u109 109),(R Z7806 u116 116),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4640 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,Z5387,Z971,Z971⟩,⟨(R Z1971 u110 110),Z5777,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2960 121),Z6632,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4994 u100 100) u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R (R Z5468 u27 27) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2236,Z5964,Z2236,Z2236⟩,⟨Z3415,Z6885,Z3415,Z3415⟩⟩,⟨⟨Z493,Z5105,Z493,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),Z5552,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),Z6160,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3694,(R (R Z7466 u80 80) u116 116),Z3694,Z3694⟩⟩,⟨⟨(R u71 Z748 71),Z5274,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1764 u100 100),(R (R (R Z5686 u100 100) u109 109) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2685,(R Z6394 u116 116),Z2685,Z2685⟩,⟨Z4278,(R Z7849 u116 116),Z4278,Z4278⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4909 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z987 28),(R (R Z5414 u117 117) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2035,(R Z5801 u127 127),Z2035,Z2035⟩,⟨(R u121 Z3047 121),Z6676,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z338 7),Z5019,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1200,(R (R (R (R Z5484 u27 27) u91 91) u109 109) u117 117),Z1200,Z1200⟩,⟨Z2259,Z6008,Z2259,Z2259⟩,⟨Z3489,Z6919,Z3489,Z3489⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5153 u117 117),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1577,(R (R Z5583 u117 117) u127 127),Z1577,Z1577⟩,⟨Z2560,Z6224,Z2560,Z2560⟩,⟨Z3818,(R Z7621 u116 116),Z3818,Z3818⟩⟩,⟨⟨(R u65 Z843 65),(R Z5307 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R (R Z5706 u100 100) u127 127),Z1821,Z1821⟩,⟨Z2827,(R Z6444 u116 116),Z2827,Z2827⟩,(R (R (R Z4339 u27 27) u91 91) u109 109)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),Z4942,(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1032,(R (R Z5434 u27 27) u91 91),Z1032,Z1032⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z5836 u109 109) u127 127),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6725,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5047 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u87 87),(R (R Z5500 u27 27) u91 91),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6042 u80 80),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3546,Z7011,Z3546,Z3546⟩⟩,⟨⟨Z637,Z5198,Z637,Z637⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5629 u109 109),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2635,Z6284,Z2635,Z2635⟩,⟨Z3862,Z7769,Z3862,Z3862⟩⟩,⟨⟨Z888,(R Z5340 u100 100),Z888,Z888⟩,⟨Z1837,Z5732,Z1837,Z1837⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6500,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4584,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z916,Z5371,Z916,Z916⟩,⟨(R u46 Z1926 46),(R Z5762 u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6602,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z287,Z4966,Z287,Z287⟩,⟨Z1105,(R (R Z5454 u27 27) u91 91),Z1105,Z1105⟩,⟨Z2198,(R Z5863 u117 117),Z2198,Z2198⟩,⟨Z3373,Z6859,Z3373,Z3373⟩⟩,⟨⟨Z473,(R (R Z5091 u27 27) u91 91),Z473,Z473⟩,⟨(R Z1339 u94 94),(R Z5526 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2434,Z6108,Z2434,Z2434⟩,⟨Z3633,(R Z7294 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z710 7),(R Z5235 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,(R Z5666 u100 100),Z1734,Z1734⟩,⟨Z2673,Z6352,Z2673,Z2673⟩,⟨Z4114,(R Z7813 u116 116),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4646 u109 109) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z975 28),(R (R Z5393 u109 109) u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1976 u110 110),Z5781,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2964 121),Z6640,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4999 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5472 u27 27) u91 91) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2240,Z5974,Z2240,Z2240⟩,⟨Z3428,Z6889,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u27 27),(R Z5128 u100 100),(R (R (R Z518 u3 3) u12 12) u27 27),(R (R (R Z518 u3 3) u12 12) u27 27)⟩,⟨Z1487,(R Z5563 u109 109),Z1487,Z1487⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6172,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3757,(R (R Z7488 u80 80) u116 116),Z3757,Z3757⟩⟩,⟨⟨Z774,Z5278,Z774,Z774⟩,⟨(R Z1787 u3 3),(R Z5690 u100 100),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2735,Z6408,Z2735,Z2735⟩,(R (R Z4318 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4914,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,(R (R (R Z5419 u27 27) u91 91) u100 100),Z997,Z997⟩,⟨Z2047,(R (R Z5819 u109 109) u117 117),Z2047,Z2047⟩,⟨(R u28 Z3091 28),Z6688,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5032 u109 109) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1207,(R (R Z5488 u27 27) u91 91),Z1207,Z1207⟩,⟨Z2274,Z6016,Z2274,Z2274⟩,⟨Z3500,(R Z6938 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z603,(R Z5166 u109 109),Z603,Z603⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R Z5590 u100 100) u109 109),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6234 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3826,(R Z7632 u116 116),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5316 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z5711,Z1825,Z1825⟩,⟨Z2833,Z6460,Z2833,Z2833⟩,(R (R Z4344 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4947,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1047,(R (R Z5438 u27 27) u91 91),Z1047,Z1047⟩,⟨(R u121 Z2119 121),(R Z5842 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,(R Z6764 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5053 u117 117) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R (R Z5504 u27 27) u91 91) u117 117),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6052,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3551,(R Z7029 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5209 u27 27) u91 91),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1666 1),(R Z5643 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,(R Z6300 u80 80),Z2656,Z2656⟩,⟨Z3880,Z7775,Z3880,Z3880⟩⟩,⟨⟨Z897,Z5345,Z897,Z897⟩,⟨Z1876,(R Z5737 u127 127),Z1876,Z1876⟩,⟨Z2885,Z6516,Z2885,Z2885⟩,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z942 u3 3) u27 27),(R Z5378 u117 117),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨Z1951,(R Z5766 u109 109),Z1951,Z1951⟩,⟨(R u121 Z2952 121),Z6612,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z294,(R Z4975 u117 117),Z294,Z294⟩,⟨Z1115,(R (R Z5459 u27 27) u91 91),Z1115,Z1115⟩,⟨Z2220,(R Z5868 u127 127),Z2220,Z2220⟩,⟨Z3382,(R Z6867 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5095 u27 27) u91 91),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1409 28),(R (R Z5531 u100 100) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6124,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3647,Z7366,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z719 7),(R Z5260 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,(R Z5670 u100 100),Z1755,Z1755⟩,⟨Z2677,Z6370,Z2677,Z2677⟩,⟨(R (R Z4131 u27 27) u91 91),(R Z7825 u116 116),(R (R Z4131 u27 27) u91 91),(R (R Z4131 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4668,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z979 28),(R Z5399 u117 117),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1987 7),(R (R Z5785 u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6650,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z5007,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z5476 u27 27) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2244,Z5984,Z2244,Z2244⟩,⟨Z3445,Z6894,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z526 76),(R Z5133 u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1498 u94 94),(R Z5571 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2509 57),Z6188,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3784,(R Z7510 u116 116),Z3784,Z3784⟩⟩,⟨⟨Z782,(R Z5285 u109 109),Z782,Z782⟩,⟨(R Z1791 u3 3),(R Z5696 u100 100),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u126 Z2812 126),Z6422,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R (R Z4323 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4925 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5425 u27 27) u91 91),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2055,(R (R Z5824 u109 109) u117 117),Z2055,Z2055⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),(R Z6704 u116 116),(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z5036,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1221,(R (R Z5492 u27 27) u91 91),Z1221,Z1221⟩,⟨(R u76 Z2284 76),(R Z6024 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3506,(R (R Z6944 u80 80) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z615,Z5176,Z615,Z615⟩,⟨Z1606,Z5608,Z1606,Z1606⟩,⟨Z2611,Z6248,Z2611,Z2611⟩,⟨Z3830,Z7659,Z3830,Z3830⟩⟩,⟨⟨Z864,(R (R Z5320 u27 27) u91 91),Z864,Z864⟩,⟨Z1829,(R Z5717 u109 109),Z1829,Z1829⟩,⟨Z2839,Z6468,Z2839,Z2839⟩,(R (R Z4360 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4954 u27 27) u91 91) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R (R Z5442 u27 27) u91 91) u127 127),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u46 Z2149 46),(R Z5846 u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3324,Z6793,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z427 65),Z5063,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5508 u27 27) u91 91) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6070,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3585,Z7059,Z3585,Z3585⟩⟩,⟨⟨Z654,(R (R (R Z5214 u27 27) u91 91) u109 109),Z654,Z654⟩,⟨(R u65 Z1694 65),(R (R Z5649 u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u116 116),(R Z6316 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3886,(R Z7785 u116 116),Z3886,Z3886⟩⟩,⟨⟨Z904,Z5349,Z904,Z904⟩,⟨Z1888,(R Z5742 u127 127),Z1888,Z1888⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6526 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4508 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37171 ok37171)
