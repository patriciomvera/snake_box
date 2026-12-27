import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s38819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506533) (lf 1071944679627227168) (lf 57349)) (node (lf 125355869642914) (lf 954862082686615592) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964745) (lf 117661971955796) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751488355205487591464) (lf 909804095509413900) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112161729937549) (lf 12080701492) (lf 7453340380972290916390) (lf 112161729937549)) (node (lf 130304007577771) (lf 11543248940) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 6124949611188743929864) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 765693307493105684) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954862087519248530) (lf 128649974317080) (lf 1071957873766481976) (lf 954862087519248530)) (node (lf 1387139475112755220) (lf 139650057355316) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526426882133) (lf 7969741112153366380552) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 8191147084731138834454) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 10469310492) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 1080981565829988416) (lf 12685058205) (lf 12685058205)) (node (lf 1859683) (lf 7969669056758351577100) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 7969786158045244817434) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597587) (lf 3309935) (lf 6789194542823244169252) (lf 1597587)) (node (lf 31339370061863) (lf 524328) (lf 31339370061863) (lf 31339370061863)) (node (lf 118760746287240) (lf 126458199326806) (lf 118760746287240) (lf 118760746287240)) (node (lf 1071986469458493610) (lf 5682272796012252938260) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187857) (lf 13422362635) (lf 792726999885283370) (lf 1187857)) (node (lf 8707709974640019669132) (lf 8855401020266358947884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 666607517010395144) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 8191237155624174780436) (lf 1859763) (lf 1859763))) (node (node (lf 31338296188951) (lf 1080962874132037656) (lf 104460584615998) (lf 31338296188951)) (node (lf 12819308695) (lf 7822338323837052616762) (lf 12819308695) (lf 12819308695)) (node (lf 136354006221012) (lf 828737105206640648) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227927) (lf 882787997316579350) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 9371756723147742019612) (lf 2214846487) (lf 2214846487)) (node (lf 4362477601) (lf 1053968763756265536) (lf 4362477601) (lf 4362477601)) (node (lf 57731139018789) (lf 6125039685380314759180) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227973) (lf 6789140497428692369440) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122439) (lf 9060024344) (lf 882795692287361060) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 1035944469373550632) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1053955576194228418) (lf 9150639022727563657306) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 69826572574827) (lf 693635711844433940) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879587985) (lf 15436144742) (lf 855780690921766960) (lf 11879587985)) (node (lf 62126769446959) (lf 102266661453876) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510599237843) (lf 693629114103578632) (lf 121510599237843) (lf 121510599237843)) (node (lf 15839494332) (lf 6272586621870053474326) (lf 15839494332) (lf 15839494332))) (node (node (lf 84628054252200188107194376) (lf 981894675969933336) (lf 118753162035270) (lf 84628054252200188107194376)) (node (lf 66524279119913) (lf 126456320278586) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245066907) (lf 909801898499457032) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 6272613645666841002010) (lf 3522845) (lf 3522845))) (node (node (lf 10805805200) (lf 109961632350236) (lf 10805805200) (lf 10805805200)) (node (lf 97926090784102505085681668) (lf 119860189937736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 8781388846397831544844) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 792721502327144480) (lf 3490125) (lf 3490125)))) (node (node (node (lf 352267) (lf 117653515862027) (lf 6789194543922755797030) (lf 352267)) (node (lf 1053944578930204834) (lf 1035953265466703912) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 990904631520952460) (lf 8855473108646722584676) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203773485287) (lf 6125057704176870785044) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161240211) (lf 900805692213133336) (lf 999895880608383024) (lf 14161240211)) (node (lf 3959857203) (lf 8412670159695316156468) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 6493992579054663139336) (lf 52232775720983) (lf 52232775720983)) (node (lf 925761) (lf 720658410730946582) (lf 925761) (lf 925761))) (node (node (lf 119859250946194) (lf 1117012562409111576) (lf 1071975465952804952) (lf 119859250946194)) (node (lf 105016045559963) (lf 1053952271081603136) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 7231790286609372577804) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522857) (lf 738675006653104154) (lf 3522857) (lf 3522857))) (node (node (lf 12013887651) (lf 128653330300956) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 8855491107652069310536) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 7010555458514021908492) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359067) (lf 999887084515278880) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548869) (lf 3178857) (lf 747687702794911780) (lf 548869)) (node (lf 1368103) (lf 1080962874132037672) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 128657088397396) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098538) (lf 7969903243938975268876) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385041) (lf 1080962874132037643) (lf 91264834388006) (lf 385041)) (node (lf 103915460059277) (lf 1080958476085624876) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396576851988690042896) (lf 630578719320277000) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507124990128) (lf 7969786154746709934100) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10256524826167014998022) (lf 954857684640038936) (lf 999900278654894136) (lf 10256524826167014998022)) (node (lf 103916265447589) (lf 918836583665762362) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882073) (lf 7453250292487068925960) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293453) (lf 7969822184643240591382) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682645) (lf 7822194192156302082076) (lf 121506840682645) (lf 121506840682645)) (node (lf 69823350956091) (lf 1026940568519524416) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024035) (lf 6272586616372495335436) (lf 6913024035) (lf 6913024035)) (node (lf 3391803) (lf 828747000811290650) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3424627) (lf 792723699739787300) (lf 1409359877)) (node (lf 57728185999399) (lf 131948912050216) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829979623499) (lf 139652339056726) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 6789077440436839301140) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957261) (lf 1080976068271767563) (lf 828755796904312874) (lf 5435957261)) (node (lf 4228259887) (lf 9150566939844758159404) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 5903633718300100444168) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 81370840350740) (lf 8121147479) (lf 8121147479))) (node (node (lf 48932092846103) (lf 1116994970222805016) (lf 107759119417412) (lf 48932092846103)) (node (lf 12013854871) (lf 9150503897146556252218) (lf 12013854871) (lf 12013854871)) (node (lf 1794139) (lf 882780298453483528) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 909809593470238742) (lf 3408153) (lf 3408153))) (node (node (lf 4228112411) (lf 102265050841116) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1117021358502264896) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 720652910891106316) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 6494001599448057430048) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926082057) (lf 196615) (lf 90166933372964) (lf 40134926082057)) (node (lf 58827831894059) (lf 14362001448) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 136354743648356) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 6125039689778361270292) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812111379) (lf 16644104312) (lf 882802288686039088) (lf 1812111379)) (node (lf 62126769446953) (lf 900818886352961588) (lf 62126769446953) (lf 62126769446953)) (node (lf 117112149942421) (lf 6051252706886319079432) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523604031) (lf 693636811356061718) (lf 8523604031) (lf 8523604031))) (node (node (lf 85231410240267290920763402) (lf 1117004865827602456) (lf 118754235842630) (lf 85231410240267290920763402)) (node (lf 66524816023577) (lf 139650460008506) (lf 66524816023577) (lf 66524816023577)) (node (lf 999920078253867162) (lf 972852293282758664) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277089) (lf 7231844337501482516506) (lf 3277089) (lf 3277089))) (node (node (lf 1319056) (lf 116558702215196) (lf 1319056) (lf 1319056)) (node (lf 117111747289283) (lf 126457259802696) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 7453232280287582666764) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244369) (lf 7969822190140798730272) (lf 3244369) (lf 3244369)))) (node (node (node (lf 42333143932933) (lf 126452897726504) (lf 792724799251415078) (lf 42333143932933)) (node (lf 26941055131661) (lf 1117019159478976552) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097415308) (lf 9372026978707803340900) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080995317913796814) (lf 7010501419716539875348) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46731190542357) (lf 1035913683047514136) (lf 972874283515314224) (lf 46731190542357)) (node (lf 12148170915) (lf 9150539922645040398388) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 7453223270889304653832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 6493992586751244533782) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 16107044888) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 13690830912) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913148743045081579550) (lf 7969660049559096819724) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375405) (lf 747682207518474266) (lf 3375405) (lf 3375405))) (node (node (lf 55528894275619) (lf 9150611967044938924060) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821732469624815622) (lf 116561923440716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273269289) (lf 7969786150348663422988) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539291) (lf 7969903254934091546656) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 747687705076613156) (lf 286739)) (node (lf 10847144907794660253702) (lf 12482723880) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 57730333810761) (lf 9150611997831264501844) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407546245291) (lf 972854491232206860) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 385055) (lf 112155286831115) (lf 1071947978161913894) (lf 385055)) (node (lf 130304007577765) (lf 112161729380396) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 5534689829625983565832) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 7969822183543728963604) (lf 974947) (lf 974947))) (node (node (lf 10256777031044682629126) (lf 1035922479140667416) (lf 8781623057767711047736) (lf 10256777031044682629126)) (node (lf 846777897163571364) (lf 1026922976333267002) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 66526426767385) (lf 792708305905909768) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 855766397941694486) (lf 3244303) (lf 3244303))) (node (node (lf 121506572181645) (lf 7379508363183486566428) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325179) (lf 15435874368) (lf 17114325179) (lf 17114325179)) (node (lf 15369789603) (lf 693631313126834188) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 84669375234074) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 8781442902787499622436) (lf 2483134469)) (node (lf 57727649128485) (lf 13422362664) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416455883) (lf 125358956118106) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177933) (lf 8191029990041315360788) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288604689) (lf 1053958868151468043) (lf 93465468256298) (lf 3288604689)) (node (lf 7449468971) (lf 136350985551916) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 6789077433839769534472) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66527500640313) (lf 972858889278717972) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 31337759285257) (lf 119852807749656) (lf 107759119499332) (lf 31337759285257)) (node (lf 101167016493206) (lf 8855392020763685584954) (lf 101167016493206) (lf 101167016493206)) (node (lf 1558297154224209946) (lf 882780300735184904) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 82470352060438) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 900805692213428252) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1144050653250650176) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 720652913172807692) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162443) (lf 7969741125347505913888) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79791760605869320014209030) (lf 810733703893778460) (lf 90166933454884) (lf 79791760605869320014209030)) (node (lf 90068884532267569981440010) (lf 1035947767908483112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 136354877866086) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 7010483405318030360596) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 1080989262411497483) (lf 96762392526896) (lf 10134659219)) (node (lf 91882494649641645491159056) (lf 1080962874132135988) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510330671253) (lf 7231844327605877866504) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114710206) (lf 6493974572352735019030) (lf 17114710206) (lf 17114710206))) (node (node (lf 102814874558611) (lf 1035944469373550616) (lf 111057654382666) (lf 102814874558611)) (node (lf 1531963) (lf 9150639005135377612858) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 5682263784414951669772) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 7969714100451206758426) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 8855392004271011168284) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 139651399532616) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503999142) (lf 7010528436916257636364) (lf 15503999142) (lf 15503999142)) (node (lf 3375445) (lf 7969849211738563002400) (lf 3375445) (lf 3375445)))) (node (node (node (lf 81000834017446539126980612) (lf 900814492534374444) (lf 7231952430489609371686) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 8043591158634331406380) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 9372063008604333998182) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 6494001592850987663380) (lf 1974385) (lf 1974385))) (node (node (lf 83418980732527781374738436) (lf 1144000075715018776) (lf 1071953475720249392) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 119858847760436) (lf 1466515) (lf 1466515)) (node (lf 122609976631447) (lf 8781388844198808289288) (lf 122609976631447) (lf 122609976631447)) (node (lf 3514795) (lf 747680006884605974) (lf 3514795) (lf 3514795))) (node (node (lf 1279038238836817932) (lf 1117018059967332376) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855787295844221082) (lf 1144026463994478656) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699612375) (lf 5903633720499123699724) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522861) (lf 7231889373497756303386) (lf 3522861) (lf 3522861))) (node (node (lf 55528894341157) (lf 954857684640038952) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 8486484170782192386124) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 828739302619283468) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 999887084515360800) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204359) (lf 3539307) (lf 7453250307880231714852) (lf 1204359)) (node (lf 26940786663461) (lf 109955995140136) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502109321) (lf 9150666041026793046100) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407411765419) (lf 972854492306014220) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187975) (lf 524299) (lf 792726997603581994) (lf 1187975)) (node (lf 6936768500368374268044) (lf 8855392013067104190508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 6124985639985762959368) (lf 5839151123) (lf 5839151123)) (node (lf 811059) (lf 7969849205141493235732) (lf 811059) (lf 811059))) (node (node (lf 13745439023113) (lf 12080021528) (lf 882809987549134910) (lf 13745439023113)) (node (lf 12819308723) (lf 1144016568389730362) (lf 12819308723) (lf 12819308723)) (node (lf 136903762043081) (lf 792708308187611144) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195157) (lf 8781505945485701529622) (lf 3195157) (lf 3195157))) (node (node (lf 8117414157133615939724) (lf 8486313007608072929308) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356162593) (lf 17046683712) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442819) (lf 8191048000041778364428) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 84669375315994) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3187075) (lf 8781478931584518651940) (lf 73735)) (node (lf 31339370061833) (lf 1117002666804314152) (lf 31339370061833) (lf 31339370061833)) (node (lf 129206509461699) (lf 136354072559706) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906480301) (lf 7010456383720266088468) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 14630469643) (lf 972870984980430890) (lf 10805715085)) (node (lf 1450033) (lf 9150638997438796218412) (lf 1450033) (lf 1450033)) (node (lf 1531272257522516036) (lf 8191029983444245594120) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16711876792) (lf 972858890352525332) (lf 16711876792) (lf 16711876792))) (node (node (lf 48930482233353) (lf 131948912050200) (lf 111056043720774) (lf 48930482233353)) (node (lf 35737953542185) (lf 8855401027962940342330) (lf 35737953542185) (lf 35737953542185)) (node (lf 122610379350171) (lf 999873890375745544) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326235) (lf 999881587628425238) (lf 3326235) (lf 3326235))) (node (node (lf 87045020344130017658339344) (lf 1026906483658850332) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 116561655005256) (lf 46734412161093) (lf 46734412161093)) (node (lf 1062975421309026468) (lf 738667309400621068) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342667) (lf 7969759139746015428640) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13422895238) (lf 94560953106443) (lf 1071946878650482724) (lf 13422895238)) (node (lf 129205167022243) (lf 15704342568) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886871749) (lf 139653681234026) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090831) (lf 720657309608706068) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403111059) (lf 85764591550488) (lf 1071953475719970864) (lf 10403111059)) (node (lf 131953275011216) (lf 112162266251316) (lf 131953275011216) (lf 131953275011216)) (node (lf 990909030104334484) (lf 8191075019440519381000) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1040497) (lf 7453205264187376533526) (lf 1040497) (lf 1040497))) (node (node (lf 102265051635858) (lf 1144030862041055256) (lf 1071975465952673872) (lf 102265051635858)) (node (lf 1414164371814629402) (lf 981894675969933376) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832803997) (lf 6272559594774731063308) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 6125057707475405668378) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 8855401011470265925660) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878649893058) (lf 8634112164368642523208) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66527500755045) (lf 8191120057635816423436) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490133) (lf 8191237162221244547104) (lf 3490133) (lf 3490133)))) (node (node (node (lf 112711552868493) (lf 1053936877918584843) (lf 7969822193439333613606) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 837764092986343468) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 5460866824533992112136) (lf 7449731147) (lf 7449731147)) (node (lf 7584210993) (lf 747678908983590932) (lf 7584210993) (lf 7584210993))) (node (node (lf 117110136348821) (lf 119852807553048) (lf 101160439038008) (lf 117110136348821)) (node (lf 1387139475112869924) (lf 126455917625396) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122060287959190) (lf 7010510420318724866056) (lf 122060287959190) (lf 122060287959190)) (node (lf 3227913) (lf 7010555464011580047382) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682651) (lf 1117024657037197336) (lf 121506840682651) (lf 121506840682651)) (node (lf 12685107381) (lf 1080980466318344256) (lf 12685107381) (lf 12685107381)) (node (lf 139652943790294) (lf 7010438364923710062604) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326257) (lf 765696606027989018) (lf 3326257) (lf 3326257))) (node (node (lf 125905692565667) (lf 1035922479140667432) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 9150611993433217990732) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642281) (lf 7453340366678639755276) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375461) (lf 972865487422292000) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 90117) (lf 3539301) (lf 6494001601647080685604) (lf 90117)) (node (lf 125356406513826) (lf 981883680853491752) (lf 125356406513826) (lf 125356406513826)) (node (lf 57729259986953) (lf 119860995244116) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 76971183226892) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453732493) (lf 12080021515) (lf 855775195645329446) (lf 918828892453732493)) (node (lf 103915460059301) (lf 1026915279751872556) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714443) (lf 6272523563778688778248) (lf 16040714443) (lf 16040714443)) (node (lf 7583965233) (lf 7010555462912068419604) (lf 7583965233) (lf 7583965233))) (node (node (lf 116560313417877) (lf 136347495235608) (lf 909828286778523704) (lf 116560313417877)) (node (lf 101716973740197) (lf 9150611980239078457396) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603545) (lf 747672311913824264) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 792716004769005590) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230797) (lf 1035913683047612444) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 1117010363385823296) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 675616916899020812) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 792718203792261146) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597603) (lf 3342703) (lf 7231916400593078714404) (lf 1597603)) (node (lf 26940786663433) (lf 125351036977192) (lf 26940786663433) (lf 26940786663433)) (node (lf 14497161352) (lf 128657222615126) (lf 14497161352) (lf 14497161352)) (node (lf 1062978719843958954) (lf 5903633724897170210836) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1140957193) (lf 1035937874518523976) (lf 7453313361573549899818) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 9150548925446248644652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 7969660047360073564168) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 909808493555925012) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233367) (lf 1116991671687872536) (lf 107757508804676) (lf 48930482233367)) (node (lf 12416508055) (lf 7896125300132025040954) (lf 12416508055) (lf 12416508055)) (node (lf 1117012018962530504) (lf 7231979435594699227144) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277079) (lf 82468741365782) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 837755296893321244) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1080990361923141696) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339076) (lf 6272613637970259607564) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342661) (lf 738678305187987488) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 94560952975371) (lf 882795693897973796) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 1053958868151468072) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1053962173398221003) (lf 126459138850916) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 69826572574823) (lf 7969687075554907602964) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 792721505079361672) (lf 15435874315) (lf 855780691592855600) (lf 792721505079361672)) (node (lf 35737416605737) (lf 8855274923874838855732) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530437) (lf 7453178234893030866952) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 6493947550754970746902) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 13422362648) (lf 122052099571782) (lf 1269787)) (node (lf 66524279119897) (lf 128655343566906) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610245001371) (lf 972852292208951304) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 6493974574551758274586) (lf 3178785) (lf 3178785))) (node (node (lf 10805805200) (lf 112160655638556) (lf 10805805200) (lf 10805805200)) (node (lf 97926681079912863791333380) (lf 8486484168583169130568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 6272640659568023879692) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539277) (lf 8781442900588476366880) (lf 3539277) (lf 3539277)))) (node (node (node (lf 614411) (lf 1105960) (lf 7010555472807673069606) (lf 614411)) (node (lf 128655344099490) (lf 1080989262411497512) (lf 128655344099490) (lf 128655344099490)) (node (lf 1062962225558880396) (lf 9150621013826612281444) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407411994831) (lf 6272631656766815633428) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7748434236364146507923) (lf 963856087935844376) (lf 96764003221552) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 8486457135990288580660) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 6789140484234552836104) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 8781370837496880168982) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 15301640216) (lf 1071978764487688286) (lf 1286173)) (node (lf 103916399648939) (lf 1080973869248479296) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825364451415) (lf 666609715362562060) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 6272640667264605274138) (lf 3162411) (lf 3162411))) (node (node (lf 15235113123) (lf 131951865233436) (lf 15235113123) (lf 15235113123)) (node (lf 56630687883331) (lf 9371999941716876279880) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243881) (lf 792710504929165324) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440987) (lf 87967910117408) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155659) (lf 3228009) (lf 7453232293481722200100) (lf 155659)) (node (lf 10846892702916925472774) (lf 1116991671687872552) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 57730333745221) (lf 131955623329876) (lf 57730333745221) (lf 57730333745221)) (node (lf 1630363545428901930) (lf 8191264172823892541452) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 253963) (lf 963872580610506763) (lf 91266445000742) (lf 253963)) (node (lf 130303739125901) (lf 1116987273641459756) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901283135817486237712) (lf 7453115184498247565320) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507124990128) (lf 792714905257377812) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 84023517438318590189256710) (lf 963864884028997656) (lf 101162049732664) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 954865381221597242) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865737) (lf 765686710423339016) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 828744801788035094) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 94568469331996) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732417495893935505438) (lf 1035947767908483136) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504023779) (lf 6789095450437302304780) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 7969849208440028119066) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3473779) (lf 7969786163542802956324) (lf 2483101701)) (node (lf 57727112241161) (lf 136347495432232) (lf 57727112241161) (lf 57727112241161)) (node (lf 99739700883462732043010058) (lf 9150611998930776129622) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726093) (lf 7010438369321756573716) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731785) (lf 14228185172) (lf 855777392386883626) (lf 2214731785)) (node (lf 7449485359) (lf 125355869110316) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 6051207670890045292552) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 1071938082557181972) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619751945) (lf 109955995140120) (lf 8781560013969997512772) (lf 18143619751945)) (node (lf 12819161239) (lf 7896161328929044070458) (lf 12819161239) (lf 12819161239)) (node (lf 52232909840411) (lf 7453367386077380771848) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 7969903249436533407766) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 8855274910680699322396) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1144042956669141056) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727093284) (lf 7453205258689818394636) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3260743) (lf 6789149504627947126816) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79790579942186610048679940) (lf 1105944) (lf 909817290051633188) (lf 79790579942186610048679940)) (node (lf 58827831861283) (lf 1053959967663112232) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921925) (lf 139653278580836) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833839) (lf 6272613642368306118676) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3422724115) (lf 16643981323) (lf 7969876242132420296752) (lf 3422724115)) (node (lf 91880723694654925561987088) (lf 918833285130879028) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237829) (lf 6125039683181291503624) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826438225983) (lf 7969687076654419230742) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590831888008332066826) (lf 981901273039798296) (lf 122052770775110) (lf 85232590831888008332066826)) (node (lf 66524279021593) (lf 9150611983537613340730) (lf 66524279021593) (lf 66524279021593)) (node (lf 999920078253801626) (lf 999873891047030792) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326241) (lf 720660607472500762) (lf 3326241) (lf 3326241))) (node (node (lf 1335331) (lf 8412670146501176623132) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 128656283091016) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 747674509326467084) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260753) (lf 8191183119025716002848) (lf 3260753) (lf 3260753)))) (node (node (node (lf 42334217805837) (lf 131948911853579) (lf 7969786164642314584102) (lf 42334217805837)) (node (lf 24741897609229) (lf 1117021358502264872) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 9150639029324633423974) (lf 1695823) (lf 1695823)) (node (lf 1144046262788374734) (lf 738671708118220820) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46732801155093) (lf 1053928081825431576) (lf 8781623053369664536624) (lf 46732801155093)) (node (lf 12148170899) (lf 9371900851529957670964) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 738665111048454152) (lf 122610110882003) (lf 122610110882003)) (node (lf 3252619) (lf 738672807629848598) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 16643981336) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 1026932871938015296) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357382577569822) (lf 8191020978444014092300) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440941) (lf 6494019610548032061466) (lf 3440941) (lf 3440941))) (node (node (lf 29140078370853) (lf 9150638988642703196188) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768226848774) (lf 9150539935839179931724) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642341) (lf 792710507210866700) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162463) (lf 909815092638990368) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 8781397866791225835556) (lf 548883)) (node (lf 10847144907794593103878) (lf 1026922976333217832) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 8855473099850629562452) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307900137643) (lf 76972793921548) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 647199) (lf 117653516058635) (lf 972868785957175334) (lf 647199)) (node (lf 130304007577741) (lf 9150503889449974857772) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 5682263782215928414216) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 828743702276407316) (lf 974931) (lf 974931))) (node (node (lf 14429642899) (lf 1116987273641295896) (lf 8781650079365475319864) (lf 14429642899)) (node (lf 846777897163571348) (lf 1035930175722225722) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12691900403601495359512) (lf 7453277314084833198088) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3260687) (lf 7969849206241004863510) (lf 3260687) (lf 3260687))) (node (node (lf 6936696433977169445004) (lf 8043591149838238384156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17047216314) (lf 15704342592) (lf 17047216314) (lf 17047216314)) (node (lf 15772475619) (lf 7453178237092054122508) (lf 15772475619) (lf 15772475619)) (node (lf 3211583) (lf 8191264180520473935898) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 7453313358275015016484) (lf 4630618117)) (node (lf 31338833158153) (lf 1026930672914726952) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410282221763) (lf 126458467762266) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177901) (lf 675621314945531924) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436088337) (lf 14362402902) (lf 1071950177185087530) (lf 5436088337)) (node (lf 4228243495) (lf 139649520484396) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 675614715594063880) (lf 1744981) (lf 1744981)) (node (lf 13872496543862660726840) (lf 999880487445594132) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 48929945329673) (lf 524312) (lf 1071964470836330564) (lf 48929945329673)) (node (lf 104465954029718) (lf 9150539925943575281722) (lf 104465954029718) (lf 104465954029718)) (node (lf 1558295504352788506) (lf 909801896486158344) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 1071939182068891670) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 954848888547180572) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 112163608428616) (lf 15235375299) (lf 15235375299)) (node (lf 129757741859012) (lf 6125057699778824273932) (lf 129757741859012) (lf 129757741859012)) (node (lf 3195211) (lf 8191102054232423186464) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9664798854) (lf 954848891969896476) (lf 1071946878650286116) (lf 9664798854)) (node (lf 102815948431523) (lf 1053962166686400552) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104460) (lf 139653412798566) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110621361578709332299202606) (lf 7231844334202947633172) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403094675) (lf 1080992560946429963) (lf 972874282441424944) (lf 10403094675)) (node (lf 132503030833297) (lf 7822320306140008218676) (lf 132503030833297) (lf 132503030833297)) (node (lf 990910679573217476) (lf 720650711867850760) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 17114579134) (lf 6789122477532624715798) (lf 17114579134) (lf 17114579134))) (node (node (lf 120407060603027) (lf 1053958868151468056) (lf 972888577166475338) (lf 120407060603027)) (node (lf 34638576115739) (lf 9372026955618059157562) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853197) (lf 5903624713299868942348) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 8191075029336124031002) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 9150539909450900865052) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 8486529204579442917448) (lf 125908377215173) (lf 125908377215173)) (node (lf 15973802150) (lf 765688907164893196) (lf 15973802150) (lf 15973802150)) (node (lf 3391829) (lf 855771897110446112) (lf 3391829) (lf 3391829)))) (node (node (node (lf 81000834017453136398098442) (lf 918828887084204043) (lf 828753595599355942) (lf 81000834017453136398098442)) (node (lf 11068262641749675245580) (lf 98967589650476) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 9150666053121420951658) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 6789149498030877360148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626131) (lf 94560953106456) (lf 882806686732550200) (lf 99516339626131)) (node (lf 12550824099) (lf 8486484157588052852788) (lf 12550824099) (lf 12550824099)) (node (lf 122060287959250) (lf 6272640657369000624136) (lf 122060287959250) (lf 122060287959250)) (node (lf 3383707) (lf 7969741119849947774998) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397525) (lf 1080990361923141656) (lf 88521223397525) (lf 88521223397525)) (node (lf 855787295844155546) (lf 963886874261880896) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140202699612367) (lf 6051207673089068548108) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178801) (lf 765696603746287642) (lf 3178801) (lf 3178801))) (node (node (lf 88255274378863047984037892) (lf 963864884028997672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964805) (lf 128656551526476) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738601) (lf 7969822179145682452492) (lf 66527500738601) (lf 66527500738601)) (node (lf 3318163) (lf 87967910199328) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 765702101975515172) (lf 1335431)) (node (lf 31338833174565) (lf 112155286831144) (lf 31338833174565) (lf 31338833174565)) (node (lf 14497161412) (lf 119861129461846) (lf 14497161412) (lf 14497161412)) (node (lf 129207851638955) (lf 8781623033578455236620) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695889) (lf 128649974513675) (lf 7453277332776530870314) (lf 1695889)) (node (lf 8707709976289488486564) (lf 9150539918246993887276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586627) (lf 6493920521460625080328) (lf 6107586627) (lf 6107586627)) (node (lf 679987) (lf 855765300040679444) (lf 679987) (lf 679987))) (node (node (lf 31337759301653) (lf 1026919677798285336) (lf 104458973921342) (lf 31337759301653)) (node (lf 12416606375) (lf 7822320309438543102010) (lf 12416606375) (lf 12416606375)) (node (lf 136903762026697) (lf 828737102924939272) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227925) (lf 882787995034877974) (lf 3227925) (lf 3227925))) (node (node (lf 8117414155484147122316) (lf 8633886960198017777692) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592289) (lf 1080989262411497536) (lf 4362592289) (lf 4362592289)) (node (lf 15772442787) (lf 693631315408535564) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 972862188887408666) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3219847) (lf 855774094523088932) (lf 188423)) (node (lf 57728186064937) (lf 13690830888) (lf 57728186064937) (lf 57728186064937)) (node (lf 129207314800843) (lf 139652607492186) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855504637150434525356) (lf 7231817312605183361044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11879456909) (lf 1053962166686400523) (lf 828759093157494832) (lf 11879456909)) (node (lf 26941189365801) (lf 9371999926323713490988) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531272257522515988) (lf 675614717875765256) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1941725) (lf 999880488116797460) (lf 1941725) (lf 1941725))) (node (node (lf 48932092911641) (lf 136347495432216) (lf 972888576092618822) (lf 48932092911641)) (node (lf 35737953542169) (lf 119859250413626) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733439179) (lf 74773770584072) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375389) (lf 1071939182069088278) (lf 3375389) (lf 3375389))) (node (node (lf 10625473221738958618640) (lf 1080949679992602652) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55530505183301) (lf 8855392028460266979400) (lf 55530505183301) (lf 55530505183301)) (node (lf 129757741613220) (lf 7453223273088327909388) (lf 129757741613220) (lf 129757741613220)) (node (lf 3375437) (lf 792721500045443104) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13422952585) (lf 98959536488459) (lf 6789167522324991524902) (lf 13422952585)) (node (lf 102266125508770) (lf 16107044904) (lf 102266125508770) (lf 102266125508770)) (node (lf 112713566560397) (lf 136355548954736) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 7969714097152671875092) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 774704900767711256) (lf 7969903263730184568880) (lf 12013723795)) (node (lf 131953275011216) (lf 9150503893848021368884) (lf 131953275011216) (lf 131953275011216)) (node (lf 990910679573102740) (lf 720650714149552136) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1040449) (lf 720658409120333846) (lf 1040449) (lf 1040449))) (node (node (lf 119857237680274) (lf 14362001432) (lf 122052770775120) (lf 119857237680274)) (node (lf 1414164371814563866) (lf 13422362688) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832738461) (lf 6493920523659648335884) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 6272631660065350516762) (lf 3326247) (lf 3326247))) (node (node (lf 11476983971) (lf 119857237147676) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276696404162) (lf 8855473093253559795784) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 57731273498697) (lf 765688909446594572) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539285) (lf 909815090625691680) (lf 3539285) (lf 3539285)))) (node (node (node (lf 112711552966797) (lf 1080958476085461003) (lf 8191183122324250886182) (lf 112711552966797)) (node (lf 97318390292645) (lf 102266124582956) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 5682227753418909384712) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 6494019607249497178132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 98966516703378) (lf 327704) (lf 972878680487936056) (lf 98966516703378)) (node (lf 1387139475112869908) (lf 128654940913716) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122060220809366) (lf 747672309632122888) (lf 122060220809366) (lf 122060220809366)) (node (lf 3260681) (lf 7453277321781414592534) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 810733698323644444) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 1117009263874179136) (lf 12685107373) (lf 12685107373)) (node (lf 139652943790286) (lf 7231799293808627335180) (lf 139652943790286) (lf 139652943790286)) (node (lf 3375413) (lf 8781415875692177211418) (lf 3375413) (lf 3375413))) (node (node (lf 125906229436579) (lf 1080958476085461032) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874311) (lf 9150621000632472748108) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 855760900383555596) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391845) (lf 8781623044573571514400) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 6789149506826970382372) (lf 155653)) (node (lf 1026919682631049378) (lf 12080021544) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852101) (lf 125358553464916) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 76972793839628) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112161730035853) (lf 1026919677798285323) (lf 882796791127900198) (lf 112161730035853)) (node (lf 95119232770189) (lf 1035922479140831276) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 6493884492663606050824) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107185) (lf 792714902975676436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 139646432772120) (lf 8781560007372927746104) (lf 1237015)) (node (lf 101716973740181) (lf 8855473082258443518004) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882121) (lf 8781397851398063046664) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 8781442895090918227990) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 1080949679992406044) (lf 88521223348365) (lf 88521223348365)) (node (lf 851282596235411612) (lf 1144031961552699456) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 7181475939) (lf 6051225687487578062860) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 828746998529589274) (lf 3522869) (lf 3522869)))) (node (node (node (lf 106663500726406) (lf 3482023) (lf 792723699068698660) (lf 106663500726406)) (node (lf 57727649128487) (lf 126450682822696) (lf 57727649128487) (lf 57727649128487)) (node (lf 118760746287240) (lf 131955757547606) (lf 118760746287240) (lf 118760746287240)) (node (lf 1071985919098699946) (lf 6124994653782087483412) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731789) (lf 1053952271081603083) (lf 7969822195638356869162) (lf 2214731789)) (node (lf 3288719403) (lf 8486484153190006341676) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 8191020976244990836744) (lf 14295916691) (lf 14295916691)) (node (lf 15168323762) (lf 81369229738004) (lf 15168323762) (lf 15168323762))) (node (node (lf 31337759301641) (lf 1144013269854748696) (lf 972885277557702724) (lf 31337759301641)) (node (lf 12819259559) (lf 112162668904506) (lf 12819259559) (lf 12819259559)) (node (lf 136354006221000) (lf 855758700689211400) (lf 136354006221000) (lf 136354006221000)) (node (lf 3293463) (lf 999881586957139990) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 7379535384781250838556) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1144040757645852736) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339044) (lf 7010483400919983849484) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162439) (lf 7969732118148251156512) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 112155286503435) (lf 8781532974780047196196) (lf 1368199)) (node (lf 1400875) (lf 1117009263874179112) (lf 1400875) (lf 1400875)) (node (lf 1053962173263995074) (lf 128658162139236) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 62129856897071) (lf 693635713455046676) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 15704342539) (lf 7969849220534656024624) (lf 1204243)) (node (lf 62125695672361) (lf 9150422829054728552500) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530389) (lf 693629114774667272) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523735135) (lf 7010456384819777716246) (lf 8523735135) (lf 8523735135))) (node (node (lf 50031738724379) (lf 13690830872) (lf 6979977286) (lf 50031738724379)) (node (lf 35737953443865) (lf 131953878499386) (lf 35737953443865) (lf 35737953443865)) (node (lf 120410684874907) (lf 999873890375827464) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211553) (lf 6789122479731647971354) (lf 3211553) (lf 3211553))) (node (node (lf 1319068) (lf 8412634117704157593628) (lf 1319068) (lf 1319068)) (node (lf 117111478853827) (lf 8855419050058031251528) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808365639) (lf 6494001588452941152268) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178833) (lf 7231952427191074488352) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1155085) (lf 327691) (lf 792724798580326438) (lf 1155085)) (node (lf 1417261) (lf 1117018059967332392) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 9150639028225121796196) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773485263) (lf 6493992585651732906004) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 10469212184) (lf 1071953475720052784) (lf 1220629)) (node (lf 1482931) (lf 8634031088580233429044) (lf 1482931) (lf 1482931)) (node (lf 52232641372183) (lf 7231862342004387381256) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 6125057705276382412822) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 15435874328) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399648923) (lf 1117002666804314176) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364418639) (lf 7453151215494289850380) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195179) (lf 6789149501329412243482) (lf 3195179) (lf 3195179))) (node (node (lf 8338730055520019054755) (lf 136349911810076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 9150666034429723279432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 7453277316283856453644) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473755) (lf 1071944679626948640) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286731) (lf 3342697) (lf 747687703466000420) (lf 286731)) (node (lf 88859811084653856798556166) (lf 102258876825640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 136353669906516) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630361895557480490) (lf 909804097522712588) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385035) (lf 1026922976333217803) (lf 999890383050244134) (lf 385035)) (node (lf 103915728511141) (lf 1144008871808335916) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716465226540220432) (lf 630578719991365640) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175186096) (lf 8781442893991406600212) (lf 16175186096) (lf 16175186096))) (node (node (lf 10256777027746147745798) (lf 11543085080) (lf 1071957873766563896) (lf 10256777027746147745798)) (node (lf 101716973625493) (lf 981886979388473402) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972287513) (lf 6789194527430081380360) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 855766397270605846) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682637) (lf 9150359765465805717532) (lf 121506840682637) (lf 121506840682637)) (node (lf 11732696719620923834398) (lf 1080983764853276736) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15772459235) (lf 7010456379322219577356) (lf 15772459235) (lf 15772459235)) (node (lf 3473723) (lf 909811792090808346) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3506547) (lf 8191147092427720228900) (lf 4630585349)) (node (lf 31339370061861) (lf 139646432968744) (lf 31339370061861) (lf 31339370061861)) (node (lf 99740291179273090748661770) (lf 9150666042126304673878) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 675621313334919188) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 14227767307) (lf 7969849217236121141290) (lf 3288473609)) (node (lf 3154468903) (lf 128654404042796) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 6124994647185017716744) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 909808493958610964) (lf 7986798679) (lf 7986798679))) (node (node (lf 31338296188949) (lf 116553870213144) (lf 972885277557784644) (lf 31338296188949)) (node (lf 104465954128038) (lf 8043735281518988918842) (lf 104465954128038) (lf 104465954128038)) (node (lf 1558297154224275530) (lf 882780299124572168) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522841) (lf 909809595080851478) (lf 3522841) (lf 3522841))) (node (node (lf 4228112407) (lf 9150422815860589019164) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1117024657037197376) (lf 14161584323) (lf 14161584323)) (node (lf 130307497681061) (lf 720652911562194956) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293511) (lf 7453232291282698944544) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760533807327459983364) (lf 196619) (lf 8191264186018032074788) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 1080981565829988392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 128658296356966) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 6493974571253223391252) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5570207763) (lf 17046683659) (lf 8191237171017337569328) (lf 5570207763)) (node (lf 91882494582086001678942224) (lf 981883680853590068) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510599237781) (lf 6493974564656153624584) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773386943) (lf 693636812966674454) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590957989897477251082) (lf 14227767320) (lf 130849266532422) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 8855473085556978401338) (lf 16711622837) (lf 16711622837)) (node (lf 990912328639266970) (lf 1071931485487693832) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195173) (lf 7453205266386399789082) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 8486457122796149047324) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 131954818023496) (lf 125908377182403) (lf 125908377182403)) (node (lf 15973802210) (lf 747674510937079820) (lf 15973802210) (lf 15973802210)) (node (lf 3293521) (lf 828750299346173984) (lf 3293521) (lf 3293521)))) (node (node (node (lf 80999653353768227677749252) (lf 837764092583575563) (lf 792724800862027814) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1117024657037197352) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 9150666050922397696102) (lf 5436465227) (lf 5436465227)) (node (lf 1144046262788341966) (lf 8191093040436098662420) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 46732801187861) (lf 1080949679992307736) (lf 999895881279586352) (lf 46732801187861)) (node (lf 1532083) (lf 117659824472116) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 7969732104954111623176) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 738672809240461334) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305635348) (lf 17046683672) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 102816351084699) (lf 1080976068271767616) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913288357382309134366) (lf 666609717644263436) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3457325) (lf 6789167515727921758234) (lf 3457325) (lf 3457325))) (node (node (lf 55528357437477) (lf 837764092583575592) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 8043744298613848326220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227529) (lf 8781442889593360089100) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211615) (lf 8781559994178788212768) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 6789167521225479897124) (lf 548899)) (node (lf 15503515811) (lf 1035930175722176552) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874249) (lf 9150621005030519259220) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411962059) (lf 1071933684510752780) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647215) (lf 524295) (lf 1071947978162110502) (lf 647215)) (node (lf 103915460010125) (lf 7896161321232462676012) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 5903624711100845686792) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 7231979442191768993812) (lf 974899) (lf 974899))) (node (node (lf 117657878806662) (lf 900818886352863256) (lf 1071957873766760504) (lf 117657878806662)) (node (lf 828761849185206420) (lf 1080966172667019322) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441764553) (lf 792708306576998408) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293455) (lf 8191210135125922136086) (lf 3293455) (lf 3293455))) (node (node (lf 8117288054694580748428) (lf 98966515908636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356228145) (lf 16107044928) (lf 35738356228145) (lf 35738356228145)) (node (lf 15504007363) (lf 693631313797922828) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 909811794104107034) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 7969822192339821985828) (lf 2483200005)) (node (lf 57728185999397) (lf 1035937872303685672) (lf 57728185999397) (lf 57728185999397)) (node (lf 129207314784459) (lf 128657491050586) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 6051225691885624573972) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 14362001419) (lf 909820590197129258) (lf 5436219409)) (node (lf 7449468967) (lf 9150611975841031946284) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 675614716265152520) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040024) (lf 81370840432660) (lf 2040024) (lf 2040024))) (node (node (lf 48932092846101) (lf 125351036977176) (lf 972885278631592004) (lf 48932092846101)) (node (lf 104465551376534) (lf 9371900854828492554298) (lf 104465551376534) (lf 104465551376534)) (node (lf 122610379350227) (lf 74772159971336) (lf 122610379350227) (lf 122610379350227)) (node (lf 3277083) (lf 8191327228716233981974) (lf 3277083) (lf 3277083))) (node (node (lf 35736342749213) (lf 981870486714056732) (lf 35736342749213) (lf 35736342749213)) (node (lf 1017928978064244931) (lf 8855355999663247949896) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 129757741858980) (lf 6272631652368769122316) (lf 129757741858980) (lf 129757741858980)) (node (lf 3244363) (lf 747685506053357600) (lf 3244363) (lf 3244363)))) (node (node (node (lf 109960827576454) (lf 10470088732) (lf 972867686445547556) (lf 109960827576454)) (node (lf 129204227498147) (lf 1117012562409111592) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495237412451287052) (lf 131957099724906) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090855) (lf 720657308937617428) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013707411) (lf 1117021358502264843) (lf 999895880608301104) (lf 12013707411)) (node (lf 11879678096) (lf 8043681235024925491252) (lf 11879678096) (lf 11879678096)) (node (lf 990910679573217428) (lf 720650712538939400) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140203706269886) (lf 7010483406417541988374) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120409073885339) (lf 1080980466318344216) (lf 999917870841004112) (lf 120409073885339)) (node (lf 34638576050203) (lf 918844280247222336) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853149) (lf 6051198665889813790732) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 720660609754202138) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 9371900838335818137628) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 8855464086054305038408) (lf 125908377247941) (lf 125908377247941)) (node (lf 130857387704486) (lf 7453250294686092181516) (lf 130857387704486) (lf 130857387704486)) (node (lf 3424597) (lf 882793492593016864) (lf 3424597) (lf 3424597)))) (node (node (node (lf 95118293082253) (lf 11543085067) (lf 7453313359374526644262) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 8855247897879028072492) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 9372063010803357253738) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913457) (lf 7453232284685629177876) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670547) (lf 98959536488472) (lf 8191237175415384080440) (lf 117108525670547)) (node (lf 12550824083) (lf 9150566944242804670516) (lf 12550824083) (lf 12550824083)) (node (lf 999917878962176150) (lf 6494001586253917896712) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3178761) (lf 6494019608349008805910) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 1117019159478976536) (lf 88521223397517) (lf 88521223397517)) (node (lf 846779546229620890) (lf 14227767360) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140202699579599) (lf 6272568601973985820684) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260721) (lf 7453250302382673575962) (lf 3260721) (lf 3260721))) (node (node (lf 88255274414891845003001860) (lf 981879282806915112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259987013) (lf 136353133035596) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 828739304229896204) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342687) (lf 1071944679627030560) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1597575) (lf 3244399) (lf 7969759141945038684196) (lf 1597575)) (node (lf 22542605918217) (lf 117653516058664) (lf 22542605918217) (lf 22542605918217)) (node (lf 118760746287240) (lf 8634058128869695373398) (lf 118760746287240) (lf 118760746287240)) (node (lf 1071986469458690250) (lf 999876090070286348) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695879) (lf 131948912050187) (lf 792726998274670634) (lf 1695879)) (node (lf 8707655931444491223180) (lf 8043744281021662281772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 6789068426640514777096) (lf 6107586579) (lf 6107586579)) (node (lf 1666396739890462770) (lf 7453367392674450538516) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48929945346069) (lf 1035926877187244056) (lf 104460584534078) (lf 48929945346069)) (node (lf 12416606359) (lf 7896107285733515526202) (lf 12416606359) (lf 12416606359)) (node (lf 1117012018962530504) (lf 828737103596027912) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162391) (lf 7453367393773962166294) (lf 3162391) (lf 3162391))) (node (node (lf 8117414157133615890572) (lf 8855247889082935050268) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35737953509409) (lf 1117018059967332416) (lf 35737953509409) (lf 35737953509409)) (node (lf 8634112179769926238370) (lf 8781343810401557757964) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178821) (lf 6125057710773940551712) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 3416479) (lf 882795691616272420) (lf 319495)) (node (lf 57727649128457) (lf 1117004865827602472) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314768067) (lf 9150612001129799385178) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 693635711173345300) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 15301927012) (lf 7969822198936891752496) (lf 10805715081)) (node (lf 35737416622125) (lf 9150666019036560490540) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531270608053633044) (lf 5903651732698609958920) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941693) (lf 1071938082557460500) (lf 1941693) (lf 1941693))) (node (node (lf 48932092846089) (lf 139646432968728) (lf 111057654333510) (lf 48932092846089)) (node (lf 66524816023605) (lf 9150566947541339553850) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 1071931485487415304) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440925) (lf 6051252716781923729434) (lf 3440925) (lf 3440925))) (node (node (lf 10625612834976808796176) (lf 1116978477548437532) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042054213) (lf 9150539933640156676168) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 7969732107153134878732) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 792721500716531744) (lf 3440973) (lf 3440973)))) (node (node (node (lf 106507) (lf 4295294987) (lf 7969759143044550311974) (lf 106507)) (node (lf 128654404575394) (lf 16643981352) (lf 128654404575394) (lf 128654404575394)) (node (lf 121509793800333) (lf 139654083887216) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058063) (lf 8191075026037589147668) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161207443) (lf 837755296490422296) (lf 8781560002974881234992) (lf 14161207443)) (node (lf 16107577488) (lf 8043735278220454035508) (lf 16107577488) (lf 16107577488)) (node (lf 1761367) (lf 6125057697579801018376) (lf 1761367) (lf 1761367)) (node (lf 991345) (lf 7969714098252183502870) (lf 991345) (lf 991345))) (node (node (lf 119859250954395) (lf 1035945568885194776) (lf 130849266532432) (lf 119859250954395)) (node (lf 1414162721943142426) (lf 1026930672914726976) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 995415378645057692) (lf 6789068428839538032652) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3408169) (lf 6493992588950267789338) (lf 3408169) (lf 3408169))) (node (node (lf 12013854883) (lf 125354795368476) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839618) (lf 9150620998433449492552) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273498665) (lf 8781415867995595816972) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490135) (lf 87966299504672) (lf 3490135) (lf 3490135)))) (node (node (node (lf 94568470151309) (lf 1116987273641295879) (lf 828753597881057318) (lf 94568470151309)) (node (lf 103915728511147) (lf 9150422824656682041388) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 5903588682303826657288) (lf 7449731143) (lf 7449731143)) (node (lf 7584161873) (lf 6789167512429386874900) (lf 7584161873) (lf 7584161873))) (node (node (lf 116558702747794) (lf 125351036780568) (lf 999900278654812216) (lf 116558702747794)) (node (lf 11363446580124630417428) (lf 131953475846196) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1777753) (lf 7453232278088559411208) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 792716003158392854) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186389) (lf 85766202261532) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 14362001472) (lf 12685107357) (lf 12685107357)) (node (lf 139652943757518) (lf 7453160222693544607756) (lf 139652943757518) (lf 139652943757518)) (node (lf 3391797) (lf 7453277323980437848090) (lf 3391797) (lf 3391797))) (node (node (lf 125906229502117) (lf 1116987273641295912) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 9150639015030982262860) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 7969849200743446724620) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424613) (lf 999887085186564128) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 7231871364596804927524) (lf 286725)) (node (lf 125356406571173) (lf 1035926877187244072) (lf 125356406571173) (lf 125356406571173)) (node (lf 57729796874309) (lf 126458065109076) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630363545429098570) (lf 1071933684510670860) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 139275) (lf 1035926879402246196) (lf 7453367402570055188518) (lf 139275)) (node (lf 130303739125925) (lf 1053936877918748716) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418185) (lf 7231754255613330292744) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175186156) (lf 792714903646765076) (lf 16175186156) (lf 16175186156))) (node (node (lf 47830836387863) (lf 810742494416699416) (lf 972878680488017976) (lf 47830836387863)) (node (lf 99517816152213) (lf 900822184887844922) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106505241) (lf 6494019600652427411464) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260685) (lf 828744800177422358) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638229) (lf 6641602571436743295004) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564735) (lf 14630469696) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 6125012663782550487052) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 7453313352777456877594) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3359091) (lf 7453277329477995986980) (lf 872488965)) (node (lf 31338833174537) (lf 128649974513704) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 136353804124246) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 6493929535256949604372) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473613) (lf 1053954470104891403) (lf 8191183124523274141738) (lf 3288473613)) (node (lf 3288719399) (lf 8634058105779951190060) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 666607518621007880) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 999880487445512212) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346057) (lf 12482723864) (lf 999906875724578884) (lf 48929945346057)) (node (lf 12819259543) (lf 8855355991966666555450) (lf 12819259543) (lf 12819259543)) (node (lf 136354006204616) (lf 855758702970912776) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326231) (lf 82470351978518) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 7527109337371195686940) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1080992560946430016) (lf 5033730115) (lf 5033730115)) (node (lf 13134550210374361710628) (lf 7231844329804901122060) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211591) (lf 738678306798600224) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 119852807421963) (lf 90165322760228) (lf 1122313)) (node (lf 58827831877675) (lf 981902372551442472) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173398212802) (lf 131956697071716) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 69826572574767) (lf 6051252713483388846100) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 16107044875) (lf 855780693203468336) (lf 1543675923)) (node (lf 62126769446957) (lf 9371783757939645825076) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330785941) (lf 693629116385280008) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523735103) (lf 7453178242589612261398) (lf 8523735103) (lf 8523735103))) (node (node (lf 50031738740763) (lf 1026932871938015256) (lf 130849266335814) (lf 50031738740763)) (node (lf 66524816023593) (lf 136351925076026) (lf 66524816023593) (lf 66524816023593)) (node (lf 999920078253867210) (lf 74773770665992) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244321) (lf 7010483408616565243930) (lf 3244321) (lf 3244321))) (node (node (lf 10805805200) (lf 8043735265026314502172) (lf 10805805200) (lf 10805805200)) (node (lf 125907571876035) (lf 125357748158536) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 6789149493632830849036) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 828750297064472608) (lf 3211601) (lf 3211601)))) (node (node (node (lf 42333143965709) (lf 125351036780555) (lf 7453277330577507614758) (lf 42333143965709)) (node (lf 26941055131685) (lf 1080990361923141672) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 9150666049822886068324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144046262788374758) (lf 6789140490831622602772) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 29139004497941) (lf 1026906483658555416) (lf 8191327243009885143088) (lf 29139004497941)) (node (lf 12550840499) (lf 8855392017465150701620) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 738665110377365512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 6272631657866327261206) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 15704342552) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 1144024264971190336) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288357382577635406) (lf 666609716033650700) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3309867) (lf 7453232287984164061210) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 139648446742556) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 9372026963314640552008) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 792710505600253964) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490139) (lf 909815091028377632) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 7969741127546529169444) (lf 548875)) (node (lf 10847144904496058220550) (lf 981886979388424232) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 139652204838996) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407546245323) (lf 8781559983183671934988) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 385031) (lf 1080966172666970123) (lf 91266445082662) (lf 385031)) (node (lf 97318390243469) (lf 109962706092076) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540187664) (lf 630578721601978376) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175169712) (lf 828743700665794580) (lf 16175169712) (lf 16175169712))) (node (node (lf 10256777031044749778950) (lf 1026915279751708696) (lf 972878681561825336) (lf 10256777031044749778950)) (node (lf 103915996881045) (lf 12482773050) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865689) (lf 7010555456314998652936) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 7453340372176197894166) (lf 3211535) (lf 3211535))) (node (node (lf 103914386137229) (lf 810733699129049116) (lf 103914386137229) (lf 103914386137229)) (node (lf 11732696719070832476190) (lf 15301640256) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15369789635) (lf 7231817308207136849932) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 84667764621338) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3539315) (lf 792723701350400036) (lf 1409392645)) (node (lf 26940786647049) (lf 981894675969933352) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 9372026971011221946454) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 7969669061156398088212) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957257) (lf 1035944471588290644) (lf 8781532978078582079530) (lf 5435957257)) (node (lf 4228243499) (lf 131952938975276) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 6493929528659879837704) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 909808495569223700) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233365) (lf 117653516058648) (lf 999906875724660804) (lf 48930482233365)) (node (lf 104465954128022) (lf 116560715481146) (lf 104465954128022) (lf 104465954128022)) (node (lf 1558297154224275482) (lf 7969876220142187741192) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 972859988790345750) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 9371783744745506291740) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1144046255204073536) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 7969714092754625363980) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342663) (lf 747685504442744864) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605864921497911300) (lf 128649974185995) (lf 909817291662245924) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 14630469672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 131956831289446) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332567834702) (lf 6789122476433113088020) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1812127763) (lf 1053967664244621323) (lf 909823886718713904) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 12080119860) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307415701) (lf 6789122469836043321352) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114710238) (lf 6125039690877872898070) (lf 17114710238) (lf 17114710238))) (node (node (lf 85232590957989897410068490) (lf 1026937269984591896) (lf 972888576092667978) (lf 85232590957989897410068490)) (node (lf 16644513972) (lf 9150620990736868098106) (lf 16644513972) (lf 16644513972)) (node (lf 999919527894007962) (lf 5534689831825006821388) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309861) (lf 720660608143589402) (lf 3309861) (lf 3309861))) (node (node (lf 2885984291) (lf 8634031075386093895708) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 136352864600136) (lf 117111747322053) (lf 117111747322053)) (node (lf 130857387704486) (lf 6789167508031340363788) (lf 130857387704486) (lf 130857387704486)) (node (lf 3342673) (lf 855771895499833376) (lf 3342673) (lf 3342673)))) (node (node (node (lf 81000833945388945089052676) (lf 94562295316491) (lf 7010591501604692099110) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 7822230229749414133804) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 9372026979807314968678) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696983758) (lf 738671709728833556) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83417800140907063963435012) (lf 1116978477548142616) (lf 8781650074967428808752) (lf 83417800140907063963435012)) (node (lf 1466531) (lf 8486466143189543338036) (lf 1466531) (lf 1466531)) (node (lf 122610110881943) (lf 738665112659066888) (lf 122610110881943) (lf 122610110881943)) (node (lf 3350935) (lf 6789149499130388987926) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635340) (lf 1035953265466703896) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855787295844221098) (lf 1117004865827602496) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245099727) (lf 8781316788803793485836) (lf 122610245099727) (lf 122610245099727)) (node (lf 3506477) (lf 7010528444612839030810) (lf 3506477) (lf 3506477))) (node (node (lf 55528894308389) (lf 94562295316520) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 117661435084876) (lf 1646665) (lf 1646665)) (node (lf 62129454227497) (lf 7453313345080875483148) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244383) (lf 972865486348484640) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 765702101304426532) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 1116994970222805032) (lf 126455045701766) (lf 126455045701766)) (node (lf 57730333745161) (lf 9150639019429028773972) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411962027) (lf 8191327223218675843084) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81605370723245044590002182) (lf 1105984) (lf 6789194546121779052586) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 116559775957036) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 6051198663690790535176) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 855765298430066708) (lf 811091) (lf 811091))) (node (node (lf 18143619768341) (lf 981883680853491736) (lf 882809985267433534) (lf 18143619768341)) (node (lf 846776247694688404) (lf 1116994970222854202) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 136903762043093) (lf 7969786148149640167432) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326223) (lf 855766399552307222) (lf 3326223) (lf 3326223))) (node (node (lf 8117414157133615939732) (lf 8412526031313100505116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356228129) (lf 16643981376) (lf 35738356228129) (lf 35738356228129)) (node (lf 15504007331) (lf 7969687071156861091852) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 972862187813601306) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 828752498369429540) (lf 4630683653)) (node (lf 57727112224777) (lf 1080973869248479272) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416439491) (lf 131956025983066) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676909) (lf 6125012668180596998164) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940489) (lf 1144031961552699403) (lf 93465468338218) (lf 9731940489)) (node (lf 7449600047) (lf 8855473077860397006892) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 7969669054559328321544) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039992) (lf 1071938082557263892) (lf 2039992) (lf 2039992))) (node (node (lf 31338296188937) (lf 128649974513688) (lf 999906876395864132) (lf 31338296188937)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (node (lf 122610379350219) (lf 972852292208869384) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293467) (lf 972859989864153110) (lf 3293467) (lf 3293467))) (node (node (lf 35736342732825) (lf 10469507100) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 9150503904843137646664) (lf 1613893) (lf 1613893)) (node (lf 125909249589412) (lf 6493992581253686394892) (lf 125909249589412) (lf 125909249589412)) (node (lf 3260747) (lf 765699902952259616) (lf 3260747) (lf 3260747)))) (node (node (node (lf 109960827576454) (lf 10469212171) (lf 999889284209819684) (lf 109960827576454)) (node (lf 129205167038635) (lf 15301640232) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793849541) (lf 136355146301546) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735787) (lf 7453205263087864905748) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161191059) (lf 1144046255204073483) (lf 96764003139632) (lf 14161191059)) (node (lf 16107577516) (lf 109963242962996) (lf 16107577516) (lf 16107577516)) (node (lf 972894631594852500) (lf 7969714090555602108424) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1040505) (lf 720658408449245206) (lf 1040505) (lf 1040505))) (node (node (lf 120409073868947) (lf 1117009263874179096) (lf 118754235842640) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 954873077803057216) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832804045) (lf 6124985642184786214924) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 8781370839695903424538) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 117658213859356) (lf 12013838499) (lf 12013838499)) (node (lf 954875284611965122) (lf 9150611991234194735176) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 62129454243941) (lf 7969759128750899150860) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473749) (lf 882793493264105504) (lf 3473749) (lf 3473749)))) (node (node (node (lf 112710479126669) (lf 1026915279751708683) (lf 828753596270444582) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 9150395803058917769260) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 9372063014101892137072) (lf 6375989323) (lf 6375989323)) (node (lf 7584211025) (lf 747678907372978196) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136283283) (lf 116553870016536) (lf 882806689014251576) (lf 117110136283283)) (node (lf 1482805) (lf 125356405981236) (lf 1482805) (lf 1482805)) (node (lf 118761685926038) (lf 6789149491433807593480) (lf 118761685926038) (lf 118761685926038)) (node (lf 3211529) (lf 765694407004733462) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638235) (lf 1117021358502264856) (lf 103914654638235) (lf 103914654638235)) (node (lf 855786745484361882) (lf 1026937269984591936) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610177982670) (lf 6493929530858903093260) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309873) (lf 765696604417376282) (lf 3309873) (lf 3309873))) (node (node (lf 99517413499043) (lf 11543085096) (lf 99517413499043) (lf 99517413499043)) (node (lf 40136939708425) (lf 139651667968076) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 855760899712466956) (lf 66528037642313) (lf 66528037642313)) (node (lf 3514795) (lf 8191327234213792120864) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 765702103586127908) (lf 1335443)) (node (lf 57727112241189) (lf 119852807749672) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490487432) (lf 125358687682646) (lf 13490487432) (lf 13490487432)) (node (lf 1071986469458690218) (lf 1071933684510949388) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 13825605766) (lf 13422878792) (lf 7969786166841337839658) (lf 13825605766)) (node (lf 8707709976289488486540) (lf 117659287601196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430150867) (lf 666607516339306504) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 882786896194338836) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768329) (lf 1053941275965161496) (lf 972881979022901310) (lf 18143619768329)) (node (lf 12819308711) (lf 109963645616186) (lf 12819308711) (lf 12819308711)) (node (lf 119311374647496) (lf 7969822176946659196936) (lf 119311374647496) (lf 119311374647496)) (node (lf 3211543) (lf 882787995705966614) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 9150395794262824747036) (lf 2214846491) (lf 2214846491)) (node (lf 4362543153) (lf 1144039658134208576) (lf 4362543153) (lf 4362543153)) (node (lf 1876069) (lf 6051252709085342334988) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 6493992592248802672672) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3383707) (lf 7453367401470543560740) (lf 581639)) (node (lf 57728185999369) (lf 14227767336) (lf 57728185999369) (lf 57728185999369)) (node (lf 981897982156300482) (lf 8634112174264247173210) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856929895) (lf 7453178241490100633620) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456905) (lf 15301640203) (lf 828759095439196208) (lf 11879456905)) (node (lf 35737416622121) (lf 837768491032854580) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531272257522401300) (lf 6272586614173472079880) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1810621) (lf 5903651740395191353366) (lf 1810621) (lf 1810621))) (node (node (lf 84626873552489231146975240) (lf 954873077803057176) (lf 1071967769371164742) (lf 84626873552489231146975240)) (node (lf 31339638497305) (lf 125356808634426) (lf 31339638497305) (lf 31339638497305)) (node (lf 122610245066955) (lf 909801896888844296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 6125039693076896153626) (lf 3490077) (lf 3490077))) (node (node (lf 10625612834976808763408) (lf 7822320292945868685340) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55531042086981) (lf 117661166649416) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 738667311682322444) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 7969786161343779700768) (lf 3457357) (lf 3457357)))) (node (node (node (lf 221195) (lf 112155286634507) (lf 765703203097755686) (lf 221195)) (node (lf 128655344107691) (lf 17046683688) (lf 128655344107691) (lf 128655344107691)) (node (lf 1062970472097464516) (lf 139654620758136) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735759) (lf 720657311219318804) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013756563) (lf 85766202163224) (lf 972874282441506864) (lf 12013756563)) (node (lf 1466419) (lf 116560312827956) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 6272631650169745866760) (lf 52232775721031) (lf 52232775721031)) (node (lf 991297) (lf 8191075027137100775446) (lf 991297) (lf 991297))) (node (node (lf 981886983818403986) (lf 14630469656) (lf 999917871512141912) (lf 981886983818403986)) (node (lf 105016045559979) (lf 1035937872303685696) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 7010429357724455305228) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 7453223280784909303834) (lf 3457321) (lf 3457321))) (node (node (lf 15235080355) (lf 126454307012636) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964864197) (lf 9371981927318366765128) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 66528037642343) (lf 6789194529629104635916) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227993) (lf 972865486348402720) (lf 3227993) (lf 3227993)))) (node (node (node (lf 112160656195725) (lf 954862086109429812) (lf 8781478932684030279718) (lf 112160656195725)) (node (lf 97318390292621) (lf 963864884029161516) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 6051162634893771505672) (lf 7449862223) (lf 7449862223)) (node (lf 7584161841) (lf 765693305882492948) (lf 7584161841) (lf 7584161841))) (node (node (lf 116560313360530) (lf 126450682626072) (lf 101162049650744) (lf 116560313360530)) (node (lf 1387137825643986964) (lf 136351522422836) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106603593) (lf 747672310303211528) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 7969786155846221561878) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 954848888546983964) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685058221) (lf 1035945568885194816) (lf 12685058221) (lf 12685058221)) (node (lf 1144036915530088654) (lf 675616915288408076) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3424565) (lf 792718202181648410) (lf 3424565) (lf 3424565))) (node (node (lf 98967590576290) (lf 98960341893160) (lf 98967590576290) (lf 98967590576290)) (node (lf 57730333745223) (lf 9150666036628746534988) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751456828358694338600) (lf 8781532961585907662860) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457381) (lf 8781650066171335786528) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p38819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e52966c05f019205940a4529788264a5a965c59900494b2631586c0a58f1e043b6c8250ed94b16313868ea58718d436041958172070a0c9c1950d7e064a960c5190d691e5617b81fe8ac3158c2b087948f2f1fcc3cb47b98f321ee2397c8390e5d4afe02e80a704da00c403652bd818e045c08452bb80420f7295cc6e1037d4ade61d86db170d4ad60e98200a567026c2bd523787f648da3b2c76504a1015e02080568e2702e40e440978e26025a3abc0410ead014e05f805297db13945f640538036014a958c75100e14abe021805280b70fbc02d52258072025c01c9224a55b19ec24552ab8f4a1bd2918d23102c14aa601c80630dde4a22953c7310f4d4a9633d848ea54749640df5227a44e025a8fec2ad23f91ece41d87b2a543030404f529f85a6027a94ec09b039148a604b922902154a6e022809ea5331024244529780a24a5692081bea52306a402f9290a527026c16a5291819e48fa947c09b05b91e5604b8713103e1e541c7528d804e01c2944c46d00720ea4944528b80724a261fe83e68e231c4404b52878f8a122a942c0bb0d1d4a0e05c809e8e231c4437c804e8e2f1c5c04b5281899e149a93fc039023e042a93ec6f90f91496e08f925a8e1b1c3404b5201a402083293dc039043a00ac025522f823e02ac11182a70eb1483e1cc82d08eb300e491787f30eb2082c0088007241d48be01c86fd0e4a48ba913d227042149e62e8866ea4ef207c3ca5211812e48440df5275a4561cca90ac017012e485437347678fe61d9a939c04309de04523d0c8310f4149c60ea829e8f5f1e643d7526f8f2e1fcc39b51e5a3ca49323a8c751012d49b6142926b83aa07fa387c70f012d45fe04b848f22fe1c3238cc029007202ac0b2804d0e3203ba934c0bb05a9499e92081b8a4cb074c0ff52618072028c93052638d5e0d3a930c06d009a497e37c8704849b0d54126525d80c2093255dc65d0b992a1e55d86db150d20f613182a08f1320f43c4525b807202ac0d081b9021249669158746a4af1f3c3cc870a8e131d9c3f9870895cb02ec14782d4939f0c341a7499b81760a3c03e495381820722376c6ed0f9d247e4a9891f15ca03a44cd495392a6039c07589ce92a7254c07688eaa4ab1e043afc8250ebd494e36d8c588e2b1c5404b47d3907a1f4a928c2e105f5493e1708358a49b0b8417c524b8dbe31d238cc71910761bda924c4850af5491e05b807ca48b051491e5243861a07fa91ec2e124791d9604b92150ec91d8e41c87628eab20c43aa52418e8e1be641886f8a47f00ec04b9229022148f617c91dd06b11e1e41f878697572ea436b8baa8e0720ec38147738ee60b32902c5a50d3a48143fc523b90761d92913d2270ea948d601e9234a443025c03787518e1a20e438046ef8f5e1bb604b86ef0e2d1b963a887590dca1bb437a87ad244148e63888096a44348840275237812e0f9c38887a990621ea291ac1d1041948ce1d484e507d948c600f82628e4300ec0568239024a1bae04b870d0e221b9437586f50e4248be0258005021148b69128096a45720c439052298e42489e4188710a44b1c4c8d18108a447025c33d8715059e1dde3768776a44300241f3471d90721c728fcc04b012e47e437a4735903e1cd290fc1db04c5482e9058750a43b069c084521b90721d42398c83b0e6148660ea82628f4b20e43d252178f8a122290ac83b0e1d484e240857a8f6f1cd440f87b6a42347e43a14757816e014a391c723103e1d5a907c1090096483638e920b90721bd2904c1b901de1d14903c83b0e31481641f8826a4071bb43ac4811907a2042900c759012e1bb438a51ff883201628fec1d1041547ee06c81608ee7025c3b991f990721c3202cc04100b147de26780fea3eb01140e98216a3e7008c0ff51f18cb61b428f7c3cf0aae134a8eed1dd0f0d47b628b86b883bb07740ef86a4a3d7146c35a51e980ee11a28f3c14502d94796419877d907a1df2273c6ad07c2139a8f1c2e5062547868ce8024a3bf127c28b80f909a9477641f877aa3b7125425d48298aa61b023f0c8290d391f5639e873b906a1f52395c7e1107e1cea378c6f10e551bce37987e10a594766297835923af1f9c3fb878ea3ab1f448e9c83f0fc1474606082d4a39f1a743f18835105147368e486a4a3971cf43bfc8350efd472600f80210b39471e0f1825ca38b155c31a83d508bd470e3158553086a117a8e0c4ff237f124c25c51bd80420f5a8ddc3752373075412e51b783aa0a0c12d51b5808202fc02951b3860e035407d51b1a362350c1fd8d36a36346ac6a383ff1a6946be00f8202a35b0dec1ba51ab88220fe469d51a989ee15da02ac041017a01528d3c009000a000423783f909c60f9408591a58f56468e40f8722a3430de41738310a33f0274012519d83ae0764352519b8902111a8ccc687232f121404f519581ae12c28c9c69f09e94646236848ca31f02f40e1518d817a462e0208052a31302f48c3c041083201523f5c8390fd52c6606880fc951b2a341bd8b18a30b010405f8056a307030416e518189121e948bfc8390f8945f60fd8024a2f718e48bcc55b07061b028bbc55b0d811846308825ea2eb076c12d51738852182a3fdc83d0ff545c62148532a2df03840ad516d98161404612516b894612940125169892e14b28b3cb7d0a0a2d6a8b2c48717e9) (ReplayFast.packedGroup 6 0x49c6a754078c4a18ac21f54058172359aa01c0272803113403753ff87fa0faa9fec52b08554fee13493fa9b870a941538dc2a7f701b4384925ca7f3181421653f7a4fa122a96ed25f00d9071e01b92dc831b06340e353f581be0582914c03b245149d60638169034e052493a810aa7e7165435253f181361b3433553ef80f20a7a9f6c2a5039e099c12753eb88fa16fc1f353e98cf60b429f3c2e507020c4a9f2c36b04b54f8e1a686b885270a4c9f0c0bb01014f7e2ad807b03394f762c185a4a40b160c90253db894e15229ecc0d302b14f5e1a6832ea7ab12848f753d38942134a9e8c6270d814f3e2d193cd8ffa204a9e5c62f0d1d4f262c881f90b694f1e22d93c587560f5a9e1c78505f11efe3f287bf08a94f062a884a109a94efe25084d886b70e241ad53bd83fa0c5a9ddc49f09ad4ee634f85b3075a0f5a9dbc49f09a90c561728314a76b203c3b453b387aa16e29d8d1dd24a14ebe12b91aca75b1cec3c553ab8b1a18729d4c553086a151a9d3c555274b05542a453a38b2200923f1c7e30e7612ea9d0c79f0f8d4e7e2c8858f00494e762508546a7370dec360539981f20c5a9cbc0ed02e14e563b88276a7270d84360539184ae187a9c7c58d0b694e3612b836ea7170b841ae47e780c601849c4478f8f1e1f9c9c353898b0a18329c3c4950a654e1601e87ad0f52480c91c800d04194e0e35e86bf08bd4e062a9854ca60f06e4983806ca6ff0d541c7537d861a080a9bdc7030f4d4de605780a3015a379a9bbc3a908064dd61f392ab009d378615582b71bc14dce01d84e5105e46940885371805e00ec052936d104a4dbe38e8700a6db05ac036438b85520e641c5536b805a02b411e840f009d4da62c9861ca6cf0aa41cc87150f2e0e2a9b2c0a7089e00cc0385363814e113c019920ea6c300b41fb83e726bf4aac026535d9c1e171c700456f8ade4d6e2538546a6b303640ac53578a8245ba9aac6730b7e19429a9c06d260e06ea9a8c4ed0a8d499e1cc81a324cd4d3e069817302b14d361038381040e08041748312a69702a4019845100e14c063149300a69305640ae80e10a8d4b2e2cd92caa68f167435253458d7a1a1a9a1c5590d814d063d783e4a67f03f499ec38106211d9603082af06aa1d92970d2e106ad4cee94683d6a6731f843f1852ca66f1ad41a7533587060a82999c65f0d9d4cc60e6927b265f482c105532d85ca0c42995c4710e194ca6013840908a20134993d25f00dd4c963158622a647199436753218d9a15f298fc58d0b654c7631386570c414c6e1c9837d26214c66021809ea62f160c2d45315856248e2989c35503520522988c2ed06e94c3e28a849f23dd4c361d283e4a617196404f53098c621b02983c7030e894c1694683daa607083400a83e6a5ef121497b53018b1a188a97fc06d01de1c6c38252fd8c4e188a97dc41300a24be692081baa5ef1b3433652f5816205ac0179290a5e70b841ab52f188a201ba977c55709a94a461349290a5db008c10152eb80460f62973c70d0e2e1bd43d792e6a5d3467410052e7809e4b9600483e4a5c7139408852878e1a4a1a970c7910d394b7e00f8204a5bb12dc07852db8d9a15fa96cc35102914b5e2ab86c0a5ab007c0ff52d1a33a081295ec6f9009d4986056841324c14ac62e1829d874a0f9a14cc29d0d7a0a62954c7550f911f763ee882aa5331c7490e52978c5a0a7a948c06d0e12093a0c5c18b031a1b02946c3af075a1a9214bc29725a14a2e0d5870ca4ff012c906921ca4c319ec239848aa4670994921522f82c60712913c039252d483e02e92b0a40300f490051ab807a489a41fc47525511b9601f86e4849b0184126483b815e4a6241cc471091d20d6154920e90630acc948482f88ee48ca38cc0c90e3120b602e9260904b068495e4823834249fa410c1a1245d207e237928a90370174946480b882646aa027c039009d012e01c804a809b00e40264051807201420a4c05f0291082e01e820a80e30174038424f80c2093a0a5c05f0295053e02f814e87d300fc1f443e7807e0f9a036c05d00d910b6031842c87cb00fc1f243ed807e0fb21f5c03f07d5053602f814c841f00f41074213807a084a106c03d0419084601e8210822300ec088410b8076042a086c03b0219043e01d810e821300ec084442b80c610aa037c05d00dd01ce02e807284a30184128442f80c610ba3f0c8350fc1201641a88048ffb20d43fe40179062005a3fbc83110151f7e41887de8e3720c438d470d90721c32371c8390dc51ec641c881a8f3720e43d847918f361e423c2c79b0f091dc63cd87708ec31e6c3b047418f361d02396c79b0e591f9e3fb87e68fbb1fdc3ee47d98fee1f623e0c7f70f811cfe3fb873e902b209440a4807904a201a3dfc8250f7d1ffe41287fe8dd320fc374480f907e203a3ccc799104520363cc880c8feb1e643fa47cf8f321f3a3d1c7990f451fce3f988208e9f1fcc3a747f1903e1fc23a4c81f0e911b9e41d86e68f3f20ec3cf474d90761d3234ec82f0d3920ae416869c904f20ac34e46e9904e1a7200bc6e9002d1b9e37380168dc71b8c00b5267815600e493352d386aa06a4157838aa3fb00f48fe521d819e00ec90e52cd833e4b328efc55923bd085e0228216822b010c08a4195830a0652968c2950d814b3e09c81baa4cf499c025479584ca)) (q (ReplayFast.packedGroup 6 0x53b44314851802a001c9ba46e5995204b4057950d0132212c0e486b5013a011402188511dbe3b8476b8ecf0afa08ac23785c30dca084415a82b31dc61b3476a4851808a010c00c889f0256146ca7080ff1c6638941158862825b543404c884b03921ad404e80450086010400c812d197632e46568577113e146ca7080ff10c63244112821f10a232bc655855505aa0a34572819c825b543404c884b03921ad404e8041025a33642be804119b6334c0228ccb0b86010ca918019114621a428d94e1115e03fc44380eb29d904b6a8680991096072435a80450082006444f81170a36538407f812d194e326464f8ca50b86218c1128c9b05ba53f4460550d909632a404e8045008654342be95192a4717442e986a10d9a0cd2a90c043008232ec1fd8cb2aa3f010c20a83fd1e4e047c7f1551990c601244599519118154760208cdb07f6334aa8cc0412a31546e02495198bd20f8469d44e78b0e139aa8bc4151fc5540e1be9502aa2b18bc2d95513805a01341e1879f0ded54462c185a2825b010c020812caa1f4dec037550d808254348a584151a7154361fe83fb1a95542e31b86c0a9cb03ac25f54e1869a53829b0c3a526c1345e10c821d1a2d4f0e9e193dc9c47010c24f84f69953539435a412d9c4632a40968c9d02423242096c043008204b408b8cb09953010c71180411952325408d8cce9c47388c09b811f025638a2711d50b1c9e0494711550b823204c4769472384261c8c0885507996a045c6504e5d899a1b02652c09d0afa0064a8380430082397465c8117194939760218e5d025638c2a84c0990391397604c80190232047c0e48e5d2a0f0d3407f5505843234629efc38327bd540e2aa8155032d540608f812b1c5953fe2078ff2a9fb0114a7bc65b0ba55396a7294f6a9f7100c79854f790c6212c0228041113e012469a8d4729ee33faa7cc22519c153de2e185f529bb2304a6e88bca9eb0de436054f3870245daa72c6b70a365392a78cccb044a33327fec22b047a3ea27d9cfb319b208ac7fe54ef8aaa1b02a76c0450082512aa75c0eb24a21e0c3ec944ca9d33a2c64d822b1ce1539ea219250a9cb026400c834d039203fc43194e51156010c0208881109603ac716811f19415396022804119aa3ebc1158ff2a9c7088c10e9020a9c3011402182e50661537e31b85baa9bb0114a6dc58b0ba1139e35687dd09cd536637d87ab07fa0f94004804ca9af186430d85cc8717068c1c554d58dca0832a69c69f0d460792a68c26304ba533e17694cd86f60dc2a65c555033953261d283f307c9531e15a820ca98b03fc07d855909a54af624492bd0f911ed63d087b4a9873f041118fb4a983198c2c985cca97f026ca5ec6cd0cdd52ee22d93fb875610fa39bc54102c100461aa82690e6e0524002801127f51cde39b87350ece1c1c126800700d952e61ca823b05a152de03e8081296b0df48bb54b38a56053a9fdc2a527f552c60d380cf022152be01d81af0e2952b625494ab87661a92a54c2ad0425529e1ec83dd099e108aa52c17b27b1528e0d68110a943154c218856ea93f02dc02b4ae18d4a272e2418615076611023f2c8150fc9265e407877a929f045419a487f8dba1b7c5ca485390a621fc47380eb139521fe07380ed129d214e48d899701d22b82428c87f10a203ac429487f81d2039c43f549d8e5605baa4dc65b0d9d526624f86a4a3df146c8f75497877a52562c285a2a88f1a4c34a9446a927129c27d54918d7a1aec0408198a91f46dc980548d8b1616caa45c7c110014f169e285b2a79f16149e78606a9130bac07b8316a90f16143fc880f0c0d521631f85870c0d520e1c1863900f60a7aa40c3c7004951fe0f682c304f151f667b947ba0e20fdc8395479a0b641d4302907ea8ef16142d293c3a786200aa3ac63703fa0a82a39c65b0d0d51c68548df504d242fa710c0e91c4151be1c386d09af751bc6bf844b1af551be226844f1e3d20ae415946d8fb212e2a35c7d9105551a631786c0a8cf156c23254658caa1a22a1cd4390f05518e2d294618ffe1e02a2fc6530fe61c5282fce4702ce3552679ccf3046e417aa2ec77d2499516e2c285a4a8b318dc10154578852181aa2ac5ef0b49514e2c282470c115146214852ca89f145c35a4e219c42353c0b38e22a89b124c28184baa897392464a822b1cbd51262c2824708521832a23c4bb288b0beca21c7850fb5510640a878ca87f1ffc2d1543d83da4f72a1dc247028a3de29bbc47526ed38e625385710a9d36966d28e38a863113c25e4da5a86239440b48da49c7338e47a354398fb212eaa1bc4a70a9950d6013804d24be206a6cac16b02ca3652a19c6570d1538e671c816b1b1950c60b281671abd50be0b48daea85b076c10b520da41a0422a15c1e103c61a92a14c6a503c60dd2a13c061054a1c52a12c5c707d5508e22084470aa64f6aa10c06308ee1c32a0fc23d282641f2a0ec127021d506e05d827f010150661b58158a82f09ec373c1d504b50f8e06781a700761c3c91c923f0dce1d541f18212a82b00849f9916b01f9504ea098d19044e41b2a09c23b044208e468154118be217ac5ed4bb18bbe17942ec8bd4975f2ebc5d886d90db62eb25d8cc770dc22ec25d7c6dd0dae1b7c5d7540f808613e29d2c4a7274950362c285a8a81711342258d60a6bf4d7c1f254099ad2) (q (ReplayFast.packedGroup 6 0x18c02e806108a6182c40c88170ee21f04341827488a7017403084530cf209d2229c06300ba1dbc3e0867708a5217e42f862f0c6a22a4370889090bf22fc02e806110be226c43986310c56234c43d88a78fce07c49ca881890e7226c02e8061115221cc31381f1114e566613b93b50fcd226e31986391151217e44d95990c5a18e445387e70b0a204c3fe945510bd226e030805d03e209dc3b4880f0fce1b8444d559990e618ac43c87e70b0a204c3fe945510b1565e176832ca89b03aca26545583de515244dc89b0c562242341c68308a5565628a84d2ab270de41b7543d8bba50f2ac8c01f06ee0dbc0ee837d094e056aac7c37106ee0dec8e3558d8e1a003c1f2485190a2083aac5c6a10ba156262c686290b69501ea03861eab0f02b4a6a5267825600a4933558585ce0de41b85583874a0fa2ac0c4830c3219a2a6ac85129a955fe24286cd0af552a60e894a8aafb15c49ed557ba206445430290a8a85f0efca064d979b2e50bc7a84135826a3242abcc5ed0bc217dc631557787fa42125efcbd917be18fc5f14bd98c8619045ec55758b1617328d8d1b10bbe17e451a51b19472178c5ee4417882e46c2ab9c0bf05b955c61ba827b2375202e20b8d471016352260acc15077e2feaab7c5d70bda17ac5ee4bb197ae2ec45e952dd804e4b7239bc0e10e6d55b602080b7232d55ae209848eaad30734159820aaacf02dc03f556583aa0802ab1c4a10a9155860548473241d557e352928d2abb165c012555b874e112c215555983b6097296ec0a325ba012aaabc0e10a8a0582aaac6cf0725554e24085430af5554616a863305b9548612b829aaa130aa4a7dc0b50d0245fa0fac1cd041607d43a6c74d0ea5537665181251c5d4e862028451015211bc1d293a1230253229d0c40508a200cc054850307824e8424454c78a0614246064cb58b8e531a652c55b03391b9602180410dca3294a6e8cb50dca5482a6ec04307fa53ea63ec49509711b9663e86e50082537442581192a123352a6ed4dd0dc931f637294dd194a0ff463e554f8a5215daaa6c6550ba5552e2a1815aa36f0d7c8db542783fe16e292ed25d0ece509a983c0a5260d552602e80631b91551e1fb9130aa8b12c43524d9782d605946cb552d8d460cd2a8bc1af09ca042a652d509194942168428409081e4512652cca52a5a545c7ee55438aa61192a97d52f112d54b665286e50256212aa95c70300d9549e0b580a500dd548e2ac93b6994b329437254fd8d3e1362652c041008632cc04c8ca529bb045c42548c18aae127c26c46e58dca2304a6e4cd199a233541f88cd2a9bb0104a7e94dd1a5153f678d94fca9bb34d42038d3a9e370feca9148c19e36103c20488c122894dd61368070a10b549c8914f1b8dca2304022908500863c6c894822b1082047c9ba4ca98c5e5232460c6e507ee0ff4201913090ab15a43fa87268dcb21541f7801d118232a41eb84cf2a5a01041f7801d07ae133c3724ca990aa0fbca6e8ca9118254ac0208ca09953230402083fd07f6329a376c6ed0919230602088c119523a92a9dc1cd0415230642a83ef118154a634f84fa9183133c460540f86fa056a711c7db0f0a0c0269bc6a309f5215642a84172a5201042af940f008634dca9d8cb2882f388c20b5541815a088c153870d24521bd4002804aaa7f0ff4883553d882643e2a94c0411c4654a2a9dc4e1116554e60e89200aa6f07c41809535a8c216aa91ac2ad246954ce1469242a66308749985529a362352402091b107f2351aa8cc6610da153762679519099e5372646cd3f089e3232a93c4152251537600e83db0c6a0f5a7ebcfd507fa3f5a460c01d118122f697c927a90ab549c42a88bd2a5204b446480412a665374a7ecd3107e2351a45ec855117a388e1fe840329f922f645e812d1192010471188b30a0a54d245ec12d119222ac2858041117a54d68d88d48917b04b446488ab0a162154a9383ef003a22f4460c3db07ae18d4a8c48bd88060fdc89a4855825a232402088bd10aa22ac28588c12a6334dc892840f2291230609688c090ab54a442a552f8dbe232242ad527025a010468d884b008254246698897069e06dc07c8854917b04b446495272a6222f409688c9008222ac285952f2a670fbc94048bd899e0f5445e85f1229204b4a9988c8aa630fbc00e83d7099e54c4a99c5051c4622caa98c3ef003a0f5c26780412a5f34dc20bc417082610548a44417a282105c8a24ca99952327aa93d5271d5204b446494dd8bca17c4a6e5527aa4e54b61fe952b88063ad2a94c84b0092218aa93c0410dcb1b9465055258f561ea48d192390016042aa91c3f51a59547e2c585b4aa3b1a7c27b5505aa0a340aa8cc01901fe53cc07e550d85661d62a7ec40122ad4dd6a848fd49d9f1df41804cd98aae4eda65ec4cb0d8132e665c8f4b02d236a265cc16b02ca3642655c71d021132a620a8ea8994b07246694c938c7201ec2344c7daa12547263dc37d072523061f78526915f0ea421548a383de4932443c887192a31e40b38c92910f221c63e81691979221e0b5816518f521a63188627088104b635a8ca9109604b428c851710d11b9602086e490d302640e480410032538407f889f2a3e5474a9081170dcb329c1fd8c9e825b1ad4a86812d0a36227a096c6e5109604b408c811f0132072400c94e101fe) (ReplayFast.packedGroup 6 0x2b7c30588190f224bcc59745c987c21722273cffd2136487c2a985490d3e12449ed8431048a109c5f092e1271e49e433587e104c607542dc83b707a2175413286c1151a1b6c36c8b63162a2e049ca8ba309fe0b8436484e6951b2e145a986e116ce2e945cf8a8c96a72d4c5f38c6f173f0b848e085870d5a51aa5c2cb850dc230ba3f0c24504ca1b043f086e10db62d4c6178c6905c2173c2c28c6f0c1a1ab497d47e1973e1b6458a8b8117360b8435585850fc2204c3064b9f973e2a345c2858505c218342e78813174a1ab43f05227a75a1b8491353ad97321b645ca52798aa6487c21886c104fa49e4344538f96021b6c56752e1a1364e3c213855325c2091436986cf070e18f430588190f224bcc9d5cb0f274b1b845a25395962a2d8c97993ad23814e3e2a992e126e94dfe1de91c0a6eb2b3c9b9c6e115f94b86360827d11492f867fe909b0aa615249ed92e126d92f665ec8be0a6db494c5c952e195f61a7c2488553048a1b0436986cf05060e1c9708c5597261b8462a52e18cb616d46118b43189a311417086ad0b064b829aac3d10b714d4e1e8841ea65307bc73752fb8fc2204a7fed09b1ff94bd65a486db161d4bc662586d9188d4b3e60686df16e94af65e786df16b54a4636f8b92a4cf303c36d8b74a44f317436d8b94a38f316436c8c54a137154c9cd508181d603b447250678dba3152813c0ed097e1f540b650199c4612fa805d42b04c53ff6131801f02b13eb625d83370d360bea7bbc0af2579004615480109ee3011ca0f4f5b814a4d4a78dc0a7252139d605792fa8ecb06a43b24e0d815e489a6e0c0af2ad536d605794d89a270aa4a5c4d099ffa530a67ec0b527d133a605592ce992706bc9b948d7855e4dfa46ac47d26a9234e15292f4907f02bc41f48d18d42563a467c62d2a41231e0189374918b089ca7148bf88063c6a45dc1ab296522c623e9424915b1764a0848a981524bc2453c02f26d92296318868e911f02a4994424d855e093241cc0b3107120d60588834905f00fc417471982561c62416c027105921e62aa887888a71544229488388da556a43dc02f2a4d21ce2ad8c9290d715549d2485f8c5e4e3a412c03b1049206e051881a8f1b0b9cac9476b8c524eaa33bc617238d0d76319863106ba026c040435d8c66189c31882d1088621dc04242d18742020213ac2751106180c33b427584ea220c02f806300ba0184168867706ba21cc7058dd51b261dac42f887b10d61e343b4888f06d637e436486d311ad217e02e806100c6375442f8637050e23446dd87e7102e1f0422a85a11c191dae1ae887300ba018c319862f11061dac1038dba8ed718bc319876a90e709d443988c69143110c22084a1111b0eac26c4873911a0d7402e8061110609d4439862f040e1dac6da488d910609d4439835d2ab218bc42f844900ba097401181d503c61104241876b1b7237044468db28d07171ca6a435d910609d41ae88c70cee1a0c02e80610c5e21d445388be90f305542a5468390be1aec031805d00c218dc31982970516234480c87e7102e1f0422a85a121690d76441827505a2217c22486bb00be018443c809b088611041d583b10a9221cc1d0808510ee05ec26c835d1106217c2248683010921e642f844910e602021aec87b111e21ac170878d06b921de35e86bb10db05543ddc5490d460dd2341c85f0c5e1a0c45f83bf11591dae45481ef03d621da341c05f00c6017403084551ee21eec3e181550f0e1dc4341876980be01849c543a181360d0e12e802308810b4613a888310be1aec02f806300ba01842af82d111a621b431788cf03e209dc3b587690ede1dfc8e987c10a62115445d83b7077e0eec45888a50942134c26c851b109e03941a188d485a3220c13a8873118e18bc16883a1040e018c030805d1baa217c224829300c2018c80c805d1baa18bc42f88730892426c43c80b71a1208bc454487980ba018403180811ba90e86168888304ea231c317887300c60174aac887904ba097c0ea83a101763834aa48dbb043e22a21d0c62f00c601741d0954919d236ea1d0c62f10be112402f8063016e0214450817b06d60e8243cc88304ea21ccaac82d1118e18bc4628879040e33f243cc05d00c65564aa486851c1a383c12e85c103c621e267ec05d00c636ecaa4862f19d3379410c88a8918b217c224808091433d9c7af88a111510e860b1806300ba01840ba83a11142219c42c95991153219c0f88858914322846748223204d228610c821d1a250e8680590811cea419c7d68cfd045e499a168c88304ea231c317885f10e611240438003011a017c02e80610902110422180230756150c102825d1b123d6c7b88f7301020a4c05c80b71eee3dac7a08cbf07e208bc02786fd0eee0e84168489b9b3a36446c3888d8b8e21e62ea88c290d70174030876d04ee07ac43548738c66231a436c8d30c6621e213ac88304ea19da341c05d00c22234436867983e209da33bc85f0d76018c02e8061118a18b43148875117e07c413b876b0ed21dbc3bf91d30f8211541db83bb077e22b433c84d309b219dc07288cb109a0d0e1a183008cf3017c0318491094214cc45c445382aa558a13ac06300c209d430594850c1a18f446185810b9909d642f827508a6204c3fe88bf0b0a51544324677917e22841df851b1159114e31b887484eb)))) (q (q (ReplayFast.packedGroup 6 0x2acc0f88bf718a60efc81e90450b7e410aae5c0eb097539a673495cf296a56e23dec80f0f7939a69b695cb068639a4ad7d4272b8a111a734d5cb271e03b421395af0db639a458a55afab964e3c21380ed162a2accad78b98ab970d0c27395ca924b03a449255cf8686572eae484428f7b571c57c434386861aec3188a870f7a499aaddc0e7129956666b184e51ad54e2624186ce97e71b7c54047bd8f7a0d0c35d8631150f1b4c99986cf0882272c1d8854906d21a9243bc24527111ef61a186310c66109c43b959913c218c435d8afb150e56ec3de8bf2ab7718bc6224a878c662a1aaccc3430c6618c443b938f2b32572cae781f1077e50bc40088030fb21e1484095baa88b511425f55cf868618bc58a55cb8686572c36d863116d1572e3188bf6ab8703b4ade940cab4f569c40055998686566436d8633150156661a18633156521de35d95c310ed4e8e31886330b9a0ecc220809b05aa1a32813c58503e2181c9e695ce868756941a14fada74616d21a1c34324cd2d26a30830086870d0c7d690272b720df42a995ab08620554436825d1692006c04f50279f5a0d0c2a995ab2b96058caea84330d82409c44b9599094e4f6c1b293a30d495666aeb86c4a04f1b149c780ed02c61b6c5e895d727b61ad40a184fd020607144b681b72b32409aaebc51f0d6957561e88469248e4d4aae5c3430aa6572cae895b8aba703ac47055d186fa1b02ae7c585281a0edc23486870d1e019431e82b90c0e4ed413c4b4980ee2d22ae5d36d1f5a4e3c58a80ed084e572c734ca8103e21b14ae785851cd1573e7368300ab9b538c2d255cb884e1b6c55995af83e2161452f8339060239a67348780a9175114a26472d8fb61cb40a05311836e246284dcb010c922be21a1d5a506851ef61df806b0f7939a640a8e689d4307ac52b4e9588aa522ca4a4e6d866e1ada1a1c34324cd1f0e05f82d486870d0c43687c313c23eb4ae58fad068621b43e18995084e262c4e189dd0b0a07c4a1787f9101e39a6ad7860690db15541be886c8f874db47d695cb06863a549c7909b0f86109c07681631d421b6c5b581f12b563eb4ae286c10882008c1d88101040a152473683610d9239a284dc7c3084e4e3c5fb8ea180d6426c58a47c386861f0c74ac6bf26212a0e0f789f68f873eb49c78a9101da058c3e186db15060efcad58fad2b8a1b0422083b1075604042a48ea106c21b2474a47c39f5a2aca3dec0ed08aa1ef43e1873b0e8212f49cb84910286152284dc1f1077e426aae5d427088257262418686a84f008ca1355c581365712ae3c5870c92181aae1d5c305a20df40aa8b4886873eb41d083432b8b0b545a955c3803e0972a13c3b30756509a7d6c37b1f5a1b04988c53d262157064f295bf8dbe26daadec80110061e143ec95bb85fe1a6c25e55af8c7a1a1aad3c7d9097d426ea17948b08a93eb6273837b1f5a569c9334fad89ce426c1bd95b32b4e56bc9b6938f1f5a56e64f386db136d3eb62138245162a4e24409873b0efe03b435a86b709fa3eb2adbc2ed0d4956d61d9859cab67569436255b1a522315aad7c68f04f656b62da89cb0d0d56ae25781570a9156a60f793dcab4f1b4c36086cf06ce14ec57055a587221b4aad1c3bf237d4fbe17693f2a13715549cd44e789ce426c00e837b27de1a1aad0c39106dd4fbe241929f27de027a395c72b270d567e1d880e1233e111a70ace151bda1a0470f541f8136507aac9c09b088d54862fe85e514c153660db8962a5e3158c296488d804a03ec446524b8042111a8e3c3ab22f31364305c0d301f5139e27391790c152d2607f819a8c17182ca6c9521048a109c92591c728d64bc49c488190f22567c36c8b491876564c4f3559f968a278c61b9593828a4e2aa90c60b2a41465660586dd1819182e305919524cd182e3059195244d492e57e86d916012e165c286e10dbe316a5c2cb970dba2e52305c2452b262e143054bab97561b6c925460ba6da182c362c6c52b3b1b7cacdc6d717311b165cb86db18bd182e1bd84270d82115c362860b0db630ec4f3849501da1ad427e84bb0fae20549c4860d162a16042d9460b96fa124c5cc89b7170e182c07684bb101713f435a46c58206071440584fd0a321b1436d88f117a2279c4b681b71ca6566672a83f11cb11b165cc8b872102125425d860b8fae1f4440a91d30c161b142964b85a6662e12a55c3b12955564e8ca938eab1f2bfcab5c6df159d027601080fe803b007404e555b89520092aa4c69b05f1027604e8446aa4f0ecc22351dda3ba4bcaa90d4b90d0d538e3ec8800a9b352e4a61d5550da952e6241941ea9671f9429954ad876652161d585b2a8d7098ca12c1e303aa16d2a0fc2630046111aa08c69f09e54fa61e8948ca75b03640ad42fb90661df43e982fb0d3612ea9cad4ad088d4b8619c8e23097549e601f920ea3ab19043248bda883b462c20e48f181da03ac47851958d9e120c5c2c44707620ecc5c24ffda32a1a92637c02505ea31a625586a490171ae427c84f30d4645bc19094cc882f105c4054c2f892a4e1c8ea84b897c3158c6104ba58956044c27d4b9f81da03ac46f4b858d4a0d9c3694b67816a4a1a395c72b272d2d4e241868a89cf45ec2734b15971e1b6c6254a8d8db62c023f0d38b23ba4932273c4e72136109c93382450da61b3c1c3863d1812) (q (ReplayFast.packedGroup 6 0x281243bd68906fa4e4c8dd936d24ce58cc95b82ed10ed477e1df967e85a35a241be82e705a21b6c929942923be4e4c62c896d24ce5a04960850d17a1494e173837d2cee0b44b43939324a55a1e16886db05ce5a241be9687272625b461492670a065a02b43d6892d0d59fe1de8bb285a30b9cb44837d17262da4168942923be2e1c5ba8877901621da168c2e706fa59dc5be89332d122da45c982e706fa2dd4b3f8493077e140c16890af16b617d4510568986fa156c9849688ad17538ca065689a726489aad5d1ed066e56aa379c6f30ff15a1eaeb82d1ac1e0df42aa86c10c760b448dd5685876e42bab3bc34d2ced46eea1491baaccf10a4b335683812e1fc42b4568198762fdc43b8c0ea5e310a4978567f96ea2df4b3f8503126557b6af686d2acff2e1c43b8b68a8530df4253815505da50a240cc1ef103159f628b93b6acf7156c9845679869a1adab3bc0f9062556ae28b95ab276e0edc0728b48aceb0edc2d453a78b0a182213bc1f104ee4b1c18051bba74e1a8c25091baa85350a4aec53a78aaa05549d395ddac1615328ddc55502aa0df48dd95dd069a4682b39c771100559c60f688f4acdf1b44b36c4850da557761be95dd2bb159ae00f80feacd3120ca558446accf4e1cb32c7e50c0d598e01184b0acc312f4a719494acbf176c9ee565d82aa580243bc429077e31f461787d70286205443b8374acb74a341ec42d186fa0b9cb0781552b0a57641ba801b00460b441ee85730d9a027c34680bf083d59668e987f8acaf1a3cb2ad1b5083d58761df90aeac1f583cb0e565381ca13f425d563396d21b6c5fb560fa726489cb19960eaca32fd4b27c6df16d1593649986e112d1592e5c386e1186d59265ad86e11799591e0759018ac8b03aca22482b8d5a124c41555f5813615f2168c5550a960b441d095f4ac87143456b56418c7a157c367563f895245f2b1ec481088558ee25486a4ac73481c3d356378abe0e1c3695635a90216cab19c58b05da0df435b85d12c635564b0dc31f06dd583e31795d50cde026c16a868eabbb007cb07548b81d6522a9c9c37d05da0e44aee8a872b4a1b449c986772c355876b0e8b850aaa0df4a34562f890211028e0c3b9238158b661c962b8dbe2e1ab14c65f0d0d589e2c585b6ac4b18bca8f56238c5e16eab10c3b916b5066e0cb819b01720202b0fc02307ad58761be86c52bba2a1c5c2839105da5694368865f0cee15dcb0dc4f10d4958662c586a4ac2f2fdc1dc8bd090d715c44355611ac2225aab0ac50b2c27143c4a156118a1a2f3ab07c0ff2c01583661c849518190cf619e833914b9582e240857cac1357dc1b744ffac16582427f560b980230342828bb8ac1314042858bbe89ff2f3c27f8c26ac0f0454199560588864e262409388ac0724642848aecac030df438955ff81760b62afed5f706e157eeafd85090a222efaafdc9430a0a256aafcc09b0aed57de17982f5004957d60e481988e27065c389819aabe705548e355f1890a15daaf7c3b50049577617683912bba0cd2af6c577090a1b42af5c36f2bd319dc35255c787561102ae2c4c30d6956ce0f582f8ab57127c28b84d2a7d318d49f455a18c6a52d29d1d19d03fd4bc624b92f0a7270bb41be836f06e255640a8894ea38f0bb41c88370950f0bb4ad04455a48e107a1a1c3ab0889007600e83430aa2471c543845526d9471e1a185510942152422a86310d820d84369936ca2f318cc9cd5027a95a1102446d46127b9115622a801d86860074438c44507620eccadb401d803a18c42ab94b5204e111c01180210762223222ac343094215442a48455150e18c49c944558686154422984a10a92471c43884410906409c9d18343094215442a484532b66471c43884410136120c8bc81c3204e18cc03f95eb0286109cad586db2b8e2a044db845516d156ae5598bf718a630a45e88b9913ce25b41f0806b036e36a28bcc51b084646d43465027a7365712438d38f068656cc22984a10aa21524af486310d820d949cd91ef2b56109c58a95ed0d6e0cdc8bc86872abe18f4372902710e157b631883430aa21b0421895ecab8f1b6cae38b90abdb19bc9a24a8383e22a0aaf5c51709e557a62a884a107aa45e2af3c1ef14b957962c38c62abc7008407d55e18b2e1a92aefc563184d5776aac836eabb71a7c3e055d984ba0dd240cc1f113e9205e17694988f8308542ea440b8822102c1ff91228e831a841b744559032205c3a087c108a9573e55981eb14bd4e4e9c986d2ab5f03ec26c4b499692503222ac06b08aa05c41db80e509b1509ea31830086bb03949e0434386ba0d0c60444e78c5e509a1a1c3432b9e18c427395af09ce0d74aec949b24cd576621395db0c7a301c2c3860710261ff4aec55db8d9e499a273c4e72b9d57666028a97287a28faaeac62f0d0d573e1a1844326660d74933546d85da0dda857d0af292947a61de9497215f51b4400509b877e570a1aed5a506b941160f881ef13dd410e2ad91e889cf18c42734e698dbe14045be4dff98921ef636f8b8e86bb4db41a18e690c6211141d9844309061734319802304ba18bc10283ab06ba109c82187bd0db62c545c88a8116d219240f883bf20891ef63de87f915ee29cc56c909b077e50bc857826b1bfd410e31884450766110c24185cd0c66008c317820507562c0458a86310c66) (ReplayFast.packedGroup 6 0x649c688c9025a0d1c372889f258222cca70888123d6212c0e488ab01fe03aca76975d19223892baec04109ca047c64f4c9180860104719822b192154be2728822a71b1abca97489786f64e323c6c2570f190d1e1a38896aeb753f42dc4741a722095c3a053918c5a4e421a3c34706722324a708880aeb350aca684db588de36d267ec2ab19f9235e0d488d6aeaf045cbab56958aae5a52a5cc61929714ece31a93b2919f0dec46748c7814e231a0c6c0b90319229e05288a6985b155461653c98c6e4f22098c37902614f4e2a893d2ab23034408a5415804650521f1c05f07c554961799590a45b00ec916536783464d9a45ec0ab1179118e01d952488c3118c35d84609a270aa438a87771a255d5e0d096fca6bf1024016804c9047047c6da83fd2346208c009800526bd5d560db87d4aea71fec2d557518c5e51caba7c0ed24a15d361bf86c0ae97479c8e59250ae93197c04f57478862151a3eac49501d212ec3ea91e6ae8b19bc343574382363a4468f81191e115d0604d866aae7f044ca8e573d822613dab9dc11306615ce623b852b115d5cdeb658c68ae6b02dc04057338b1e0f342d94011814e00422b7c5550add5beeb7d85ba995f04ac08b8caeae631a84197572f8e621bda2b7c56f013d5cb625084a502c15bae2ac96eb004945de1c1862f22ed5cae0ce97298332034c07f55dfabbe30e2b93c5912e055c9601281512bf95c8e25483b4aac300ccab05721a0aa352410e9092927b2b7c63e8af086970d2c49e571f87025b540ce571d85ca4fcab8dc24704e15c6681b8df504d642a2b8bc2472dc6265e4cb860896a7110c9498b52ae2b0d3c81048378f0a20dc359501d87aa11a26ebc3cd094613626decdbd213e37a4135902a9b7b36f4133826d1bad36f66de826920395c4eb659710985b054c6165711894e1a92b87c4e708815c3629384f2ae171634317951f0caa505c30f5701ae02217ab84c24706ad51963179464ae0f47cc1eb5705ad860b52b81c62f0b6922a601988a8a9bb07541304cb783ae07fa098c2e70625046ea6e8131023632dab80c62f0b1a4f14b7956ff848e1f82717c3ab0049335e222858f075616e2651ccd71cb6328c08f8e2eadfb031c0854cd799ae32dc0958edc99af045c08c8cd6adf70f5c2c785b4ada302ecb6856f98c0a093ab7bc3b1087d5bd608a8330ac7f5bbc634963eadcf0e04b73526f81924c4c93788d6ade7163431796f18c460754b6c56ef85ca1a92482c43308bd0d261a3834912095bb6b17854c96a72d4c22156eb81ea0544b0056e7a2fa0bacb7356e9ad961a92b73c0f306255b96014804c9a1b18bcb6c8260918b343467188c520095b8e0f5924cadc30cc4b6fc0dd0d495b761fd84151a355b6e275919cadb3096c31156d78b6a1a842c78591062e5b560798024ada71634311926b0b690bae17482eb00495b261c083cd2d915b2e17796caada35b0c34556cf863a1a92b66c4ed0d495b0e04d866ead57129cb554d0dad863432b65c2f10049431e337868ca107431c69382232105584eb098bb8aa8300f4aa056c981f24c6a73ac1391ce95b1e1728316ad8b41e481a821d1a3d5846b088c0ca913054c2a6531ba9120c5c1748024867b0cf498d56c3845e086467b4b73925e2dcab60cd21217e088c83e56bf89560bc435256bd8ab245ac01280f509a95aee03d9466963b1a8c196450b8a162c72b5ccc010ac6300ab5bc95f2d6b158c4ad4d0da0c223146864b2d9656158c5965413a82608fc11d822919e95ace06a80d70d495ac631686c0ad5f0bc419656ad8f7641841158d0cad5715542a3548586720cec47d433d867a2e5c1a08a20a6372bfc5028347159d1d960e88764985b12bc2a447bb844a08f467b43738706163431682570c3e30b40aa85550f760dcc366931a985b56842c6862d04ae187c3118483290a10fa60cc075053d2e0e0c186c096e72e0c5bd492f96e614045b9850f125d2dce5b98509125925e660c89790a0630b25c1cb830a0624ea54aca950a02143c4854a95952a14244844aa395362a8c2818912aa6b54d417c533184da4b7281cc1f103de27f2819c1192661405680a90390c0a40cab54c5850c0d5a9e2ed8c6cad4b0e448f84a898dbe1b745444a298be628a25dbc3bf176d5a2eb458c7cad4759cc13c56a1813615faa3fd43d2ce651fa5dbc3bd176d5a7e2ac84d4ad3b258c2848c1e8fcb1f948b8567facfe0be2b4dc6070fca14c2b4cc6810ee55a5e352955d8b2a5572b4ac631079e117ab49d5e100495a460aa8370ad1f14244b6568d87921362b44c02304015a1e3e7874aaceb1ff43bf830105f2039434c967509b14e4e28a93b685a30b449c986c4ad0318c42345677877e569ca17560f89524fcaaf9d2570911573e3189472ab571e6c38054298aea1b3a92ec2a524b94db605a867b05561dca8ddc631296941361be95f2a07f510c25e4877acb25032168d60f05a24e4c58a463b8cb61732168d60f2d120b4431d942927264db495b938f25822a0c43b85592b5521deb19922726da499c1ef8495077e10a4a0687f923a614b42af801d077e10a4103903e8c770b44b44960f06fa21dc2ac86c10c764e4c8dd936d2c664adc2bc938f085200748f58207209a1b6cae78a5f2cee2f42826cb7d173241142b1904cacff5184a0656778bea413a929c1f103da))) (q (ReplayFast.packedGroup 6 0xebc1d584652db202eca5b57018c4e1a3cc0d9589051a6184313868f2b120a3434381ff06f25bccb80843524916186ac481fb2c3e5b6cb6984350af1617e8fa95890d6e0c6c98254578b0e515a31dc69f0c75617624a80e90975390e6cb8e42b0b70f4caca58598cd21b3ab32c4292cca14b2c2bc6310d0d6156157922c9ce308ac11e8e70b0a709ac1348e64b0a31a842e6505f8806421279ec1b701ce393271ad05f1c69367e6cf8f3d02d2391ac27c1b701ce391a801c22b047a08dc80156e3adc64b1e963971a9ca719bc3444da182d23682670ccb91ca5320e6418ce118fe099c6424ce184d209ac670584d872251b2a7cd4f919b9612e0b381baacdb133c1ed52a7a3d60f7291bc03f015248da683c7af2cd920be41792a71175320e6418cdf04da341ac04c59330116126253854e9f5b18d47d658478d7e1af41e884690b76266c45257e1afc22292c22c6350b65610e31986c0a9fb155c1ea94fd2765610601084ad02b24e02c1fc07906f618e41508253004957f61bd95fd04a65822afec02502ae57f2c1ec58d0042095c17a9391260246b42418157087d233e12b837b119e60ee15080bb00fd60e62c881f9276560de1b686a4b06b15c4367567384f259cc2d458338a8615dac18c0c70219083e0e6821d041d3a865028af703da29ca555d2ed07b52a0e5418ea1155560be34c82f8b05b59344b2582b977203b44e0479d8f4a1e72c14c46f23025d92c13c0a92eca1134a87535f815e4d7ac12c1d51c5d608e00e85468aeb15d499958218a1e25924e9c9d301d6267abaed7f50d0d5ade05f8422ad3700dcbae54b3ad6e25b28b9d69b085245cc34b94b2ad3710a4b4d581f8c5a164c30f581d84ae0964100581b8c4e606632b8686b02f16cc2da830303f61a9494684af004960569c49026b027164c330861eb02301d4151580f87064d0ac06c3b10a7e111ac05d6b30049601e31e946eac9b601cb2658098cc21732c03d803300b5ff44b558038cb647c4c00c6b72fff0c7c2e957fd8dbe24cabfdc63703fa547abfcc6370b695fde2ab83d509a55cdeb9b8024afeb121495057f3890a12049b44ba1894e5bda589ca851742091c5895505a0da5414677506da0da088c10e902ea0db4044117906cafe35b1c1a74f39834e06ac79c57ef834e067c0d58edeafdb00e401d803f19655fae237847321b15fa601c80ad054a025abf3c6bb0d7a0662bf2c1d326f95f8e2a886c0afc346d49a957df8d761afc14f57778ab25dda3dac3a7085a1ed41e1428185020b5a379c4950b0a0efc2d184290de55f7624b9450afb7121433557d98c6a16eabebc55909b1565624f9594afab19549b44d8782d605946c357d387321ac409d893a8d0711f434157d189c65d5abe7c0a3009d59b60d180b30e2d08b6333966d0cd1088611697cf044242fc10c907caf9f5f3c118821f20c15f3e8108225200908b6116823b046a08a4801422d8442086c116906c918b504c4624221a05e404411090369b4f155c26d4d8f9b1e05a40b28da69b1f363c0b58f489ca75f3c6b14e379c6e355a721cd691c86059c72d4e3b9c76059c72957cf9caa059c71e4e379c6e059c7244b039cbe35b40b38e448bbf177c58157cd82d605a47aa4b03af9a299453685d714d1298e5328a0b03e227f22f5c1eb03da2c0a2efd7cf0bd6298c2ef8a608bd717642f58a66af9f179c2f985f918c15f36be68c670bc6318abe6c5dd0bde31b2be5c2231b995eb601597acaf9308f402857c7805601323bac7490ee95f160ee8216af87033c08557c1ad6603eabdfd19d26f95ef6240854327f54d261b59348af7714a4bdb57b99d6a0ff475457b789024feabdac11f1c655ece75d84e51d515ec6294815aaf5f50ac12d521185524842762c1a31d895eb6117804aaf5708ac2e194d4af530ea423a83e6aac7009c0264caf8092329a64dd563195e326abd3c06100be3622bd2c5af04095e8e01083d8a54706849518108af43045c0908d5c8f471e8c385579f840607fcbcec6370b655e6e05981baaf33036408a5201801e00549005797846e3262bcacb9913ce06dc4b6579387f21222bc8d77f0a9a15242db978f875658baa76c62929d95e3635e868eaf1710d49c0578988da122abc3c21503fd5e161bc8316af0716542e8578181f24f9abbfc69f0a9215341d9962e8e5b1cb425f577d890210fa551c90d0a1e2a5a54aca9515455dee2b4814b0e621fb2bbcc55708d15dde8b584d28acb159404b57758d7e1352bb9c4ab09ed5dc62b896aaaedf171c2e090feab0f0a9cac3576d8c6218e416b52ad816a4ab2414c17b02b51c4601c871084fb1864bb686850c32120ca5c826304be008c13e882908815db6ac2801caed702d4166848b0f9e1de2098c1ff0262096abb4c02901920594055814b2e5e0132a64c47b29915d9e23784e329915d9623a83a907c95d8e12f825b03c61872bb0c1a519d15d7e06c954aa5c706bc971575d874a0fcc25b83c0a6df21ec9b78824acbb186433555638256047c71354ed8b1a187aa70c6570c3d4e362a89562a48302b40274e2583de59fa274d1cb02d91266063849909d132462aa965c91930df41b848b38c321102455d17905a1227e05581b924820132440c3d32a29218e253857109f5212e83984e520f51ba608c811719b51b9617086e8868f218c04c80450086) (q (ReplayFast.packedGroup 6 0x3562c67c1ad0df200ecc61987f1ab21bd43d2800b00261c3415982a91aae356c8da8c79319e50b2300c1ad0076630c08f98d131a61bd437c87a50e3a04240098d6308de207cc3f85bd0c01634ec6198c7009963460d68009000a00ac0848d550e4e47d43d798cf8b7a207c6b1524184464902c4fcd63313e16fc6b6589f9ac60e9423783ef07ce1ea43e4989f107163362409885083d632e055813900995be615896f888c7118c1f258c9855662146ad58c7882a35b2c62c6e11071630e05780b3317163061158d6cb17f0fc498652b187de10646b692b11ac162f62e18d62b17702c405698b99aa6463463c57ad815a5eb2c5bc4e31ac562d639387af07d562ce23e8d62b16313941f558af8b7e358ac06c00f1ab20fb42de942cab3302bc38854078a7e501cc06401b83b635640e98d5500360ac46b798ad232e5662c56c2a53122356a955c32b063e353c6ae812525552146201822b0b862142c55c4811ad562a6059950529f21f3c39358a786fe478ac52d865047e0c8c6ae467d88de00ac20a98650dfe1f3c057867d091d628e02283290d4a4a3406e916b0961628623683a70859627e3398d6cb13b0ea41f3589b8d02504a391c00b001a1c8a5b3c67b16cd625e0d09896b13362546a756df81b65b7ac4bcd4f034662561958d5eb127623c6b3520ba416013ac48cd67311e358c0608d53017e31e408f81a100c200e46b380a101360ff441184e52f8e13746b586f50df21c34c3f82b11abe4c846b7588f88de358ac46c0df0d4a007c2e58216b1171c74195831f1a9e3574092810e8d6335a46ae86b9027a1ac4481517f88e245fac44c60304c5621e8c28d5ab10b010405f809eb1070c7c1958d4f2f424872c40c1a305521c32955c403047e0f9c9558050b0ff01841579238b0fb08fc6b6587ba51a0092c3cc0452f5a012c6aa81d3005a61de012928d1ac161ae09e986ab0eb3574c39c3231a9d61c618f8d5cb0df02d41f887c928261a046b6586d89de5e62c35d2731ad161a61f398678b8635b2c32c0af009d618e16791b51ab5618605a8681091d617e1fe83f907e231e46b491891ac1615612b801d302f1204c06553980c254e267ec2251ad91fde1f780588ef302d415a822307fa1a0a300d42d1ab10b3e237803f07f61de43008cfd047a08ec1128c791aba355c8c6831f1aa6357c0d182cf27d6003ca8442cf8ef2180467e823d18f208ec6ae918d1aa608946ab831f1abe068c33d80b505560b3c132846f007e1eb43d487f32472235403086032ab23562300c601047a08ec1128c791aba355c8c6831f1aa60e646af46018cf602d41fd846f0c021f2424746018cf616fc1fd87f70dbe18023bcc3fb0cf602d423787790f9e123abe5c46f1acd5e264a98d52ac2b4ec4927561386be58461c1825aa9230e0c03a819c9ae718c4a484d43ae921a2a697cd431a5e0ff48964d4387e20fdc6a14aa3ac22584cb0a8511129929be537826b04ce35da537cd7304d23ba24c4caa3156125664788958930f5e24537898901d6261a537c0e701d229babc4c90911b603b44835665892e5992a05d40b1d3d5b06b608ead089e359ab60c45108963592b56c02303be5c0c1ee55e7874a4faa60acc1518c554160d084e3021d53e623783f9091d53c60309854a86b028ca1a541388965e2247ac8f511ee03b446c5011815e104c247927d00993716af38c489a13495c2454ce3a452118c66ec01307c927364e6903720fa087469049cd939a08ac10f8ce2939b401411b8cf6846b08d4808823f19b908d611982351a05266647489cd01d62662642cd091b8a32141128c809b8b08ac11e8dc49a1337acbe58c8e9343504cb5696c0924b3424a788cda91e323c449289a099e3087c1158cf0999753a447d4cc999963e741158cc8999708dc10f8cca8fc712543f1852ca9d328840db8980993353a464c8ca7044639e2738c0df02b132667388225193133d6a828cf5200653e2b6cca21286f1b6c52f4cf5aa0a08c411b821f19e947660a291d885130a24c0d8f8f97a21b6c5ad4c8988924dba144c3470c4e4664313868f0d0e421435b83470cb20a24c0d82d301765b647c742898512322445f8d3122620fdc6a34d3187fa0fc46985085a30a105a144c289068e189c34386590d1e322420b8d3b210a4a847f1865530364a7cb6c943730be43fc8458137044e23eaa1bd6d9013e02ec7c7cf8f2b121634a1b83d7302e07fcb6996db086a5a82c0bd817249150de946830323e53e3e1ef83db0756550c2bd4c898c4e461434742898c4e1a3c8c282888f6f101c8a042898c4e1a1c32c981b082e0a2469a84071a5215ec313981b0d1e1a1c32c8d35068e4a8466987b71912150c94f91990afa02ec28b84650d6e0f7c2c698172da53226644843513965b649e283de99131534a1b95c50a3d1ede30184cb2e0234cc236857b0a5215542a9853907be3304ac49301033e266ca0b83d719120d441d18167085e1edc0a64289868e189c34386590d1e4a8432a981b210a10547ee82890d82132cc2f9089045615ecb8080ab0a5215542a98539237a0f7c7c795892602067c4cd94171c060d440138167029a1ccc37c804b025603f4752570188ae14dcbdb42898c4e1a1c32c908530360a24b6cc5170af90a2635f86270d1e5c041ef83db075e0eac2328023264a0a241ef862707b6) (ReplayFast.packedGroup 6 0xd7e111924104a3001c105421198f2053e9b58d6c807b358c01e8d6f25a600640a7809f01420e546ab80d91aa2017c00b85c708fa08446a9819f23550846050918d280a051ec2f868318f100f69698019029e027c05083951aae00f406c8d5100be037406d80170422180cbac8d6531261a9430b8d5903a247f43a9875524761ecc91c8251028e52a2108c35f25a600640a7809f01420e546ab8017004219bc33585bd0ce2358c6b687651aca11042248d6708de0fec24592a904211d969698019029e027c05083951aae03646a8801708ea1d940cf8d53231a5014c2f94d518f11d9602f91aa86bf4b4c00c814f013e02843b28d5f072a355c01e80d91aa2017c06e80db002e0314010801f0d9a1a946b581ab06be359423b852b012e1c5438b873524061ee445d83512952098c8fe8d58a953180ca9752d3829e0e5491acd57196b49dc6b6435f8c2a61a20a7c7651abe0e546ab835f029d235636c856a86bf33f46ad91b506be31e20a7cd631ace0e546ab8281029e3564235803d01b2354402f801711aa35bc2428d6b03561c5490191fc91ab074423580d91aa2005c65a85c70eb654e43d781ab246a35ac1d484811ac9053e23587651abe0e546ab80d91aa2005c0a781ab033e35ac6a98485231a35bc6b18d6718f2171cc2f94d506bf089c1908d5c829f11ac3b28d5f072a355c01e80d91aa2017c00b80970e2a48e438b87350fe61ea43dc808f1ade4b4c6b18d670b8e48d41d28d61029e180c46a8d6c829f0314010801f04c609741a8835f029e14a4222863908ae1b0291ac46b01360f9c40f9234a5a703646a8805f002e11ac1ca8d57007a025c39a87170f72023c6b792390f52026c6b28d631ace171c1d4928907ce48d602d8c78811f11ac062801f090a120c6b18d6b1aca14ac45d83a9011d1d961ca8d57007a03646a8805f01b6005c062801f070e06a4969828130aa1cd43b2846b090a120c38b8d631ad635943dc852b11760ea41aa94a9085d1d96c2a873525a60a0406c8d51070e0e546ab80dd01b6007c3b285bd1ac635b493b98890352005c062802103a20d54a9c9235029e11d43a985291aca48ec223860304a149de112822b1ab6621463c4765a5a60a0406c8d51072a355c06d80dd3126615493b8387003e1d94331866f1ab21b0c46b4765807a180c35286170ec962266ac98d70cc561a622384410aa615223b2c7651ab1615614080d91aa206a41ca8d57007a017c00b9893012d5d6630a86a4a5a70a0496954a98c06198c6ac52d39ade62cc6b183951aae171c01e80d91aa2017c00b81a90e2a480c1c380dd01b6007ca54821323561a946ac81cd19fa53446aa8d5b0b1a6074a0b466384c6533412e439581b2354402f80dd01b6005c19583230d4a357c6ae81a91ac600fc60e927b0b2635bcab8921f08fa356414087150f2e4b4c1ca83972f12356a140d8c31acd023e21783513111005e1408d6f1ac6023c00b8095018a0bc4bac85bd0b961984331927b1ada31a406e84af1a9e15fc6b592e30e4e1ebcc5883fb1acd5d6600b8c1d803e085a140c08f002e007c31e82b1055635646ad8c1d042e4da43138280983b023c1588d590c3618f400b801f0b9a085a047cd630042006400b808f1ade0ac46ac921f2bee0adc6af836b0656038c257835f0556356caac827b062e30746b2844730aa4a3a60ec0210032005c0478d6f0562356490f95f7056e357c1b5832b01c612ac2578d4f072235440628c1d0af235aab97d7590221307629584e51926192c60e408f818a023c24284831ace358c6b58d650fee5cbc6a784e525c65d668d29764ae5f005c06c80dd0656357cbac98d28fef0ff43fb8c78aae30bc406c832b18dd4dde6498d4e811f005c04a80890042006400f809f011e098c6ac82a5055e356c6af9885018231e46a982170b7a172c6b68d63063e3574b74832b255604dc11f80e11a9e002493f8d50811f006400b8021003e57dc04792db842e49ee2e586a4811f008400c95f706a2005c062801f01ba12bc07084ab1a9e111c6a88d65011e16f46b18c6f105e4b6c6b54c6fa99a55641bb408f8cde0e44a68946c802f022406280210032007c6ab82b505660a9c1568d6f1abe356c6ac8d67002e4a8404f98851aa631e404783512bee0dac1af8d5118de0974ab8929f1aaa4fc4334802b043a35ac9bb80dd095e353c223811f1aca49ecb9788baa6ef16f404a80890d4a358c6b683fd26ee3ddc6b28449139531be6ab82ad1ab20acc6af808f0042006400b82b51ade007c30b98691ad631bc99058699aae0ab46ac82b51ade18646b286030566357c047836b1aa20d4404a80c50a5622ec39c87b92a5f10bc1d48d62811f355c1538d5b002e621463c82b31abe00649508d531ace0ab46ac82b51ade0254044801f04c60e4c17886cd31ae35ac06e8d4f2a5e358a00bcd570566357cc6c8393056a35bc2418d651ac60ea42428d6b00320ab46ac82a71ab60acc6af8095011e0234062802106a257dc1b5835f1aa214ac45d87330e721ea43dc842f0c0655c46aa81cd002e00ac63c87f730d1636615a8d6f090635942428d6b055a35641598d5f012a0244062801f0d861994131835106d6354429588bb0e721fd42b558d78c2e1a92a11c4830c2a508ac6ac1151a9d45fe0d2917e8c0b18146ac55db85de576caf058d3855e))))) (q (q (q (ReplayFast.packedGroup 6 0x35b41678d5b230a46ac6b48d631ada0b3c6ad83fb0ce6630c8c68d530832358414e989f0f5235ac3e498cd260546ae97b88c31ac635b41fd8673318611f401f918d29f21f243e787a907ce0fac1d484dd09be35946b591ab0902632438b52f79ac635b41678d5b017e0fec33998c308fa18f42e9929b25ee4e146b084191ad253e43e487a907ce0fac1d484df315635929c2cd630c7a174c97b8d6d059e356c05f929b07f619ccc61918d1aa60a74c4f87a91ad61f242409303a826359297bcd6d059e621a41fc83f02b14b8e3d79582a5630fec23781bf2d0e6182955c2a708de0fec2e198610f921ea43aa930299fb11bc0d0812307f2138c67e800f19c533f609183f919f948a600b8114a357354c0d2819f1ad622ec6a84cfd8342138c231429d88de0fc414e4c1d834a354a458c1af0362626241fc351071520c608f813730e91c8e0608d671aa61c8c09b87151ab91c8e8fa8d55005603046a98d6700720284c4b87151aba08cc02586f9285a623c6ac987f3122626238ac323063e353c3008d5e821f1c5427e87231aba043c1919408821f61cc37a831f1abe1c740d698b7021d1c8e6ad823d09fa0cdc35847158c0a19468fa8d548c0b00ac05098cb009e354c11780c11ab50e3e2c685b88427045427696ce8033068c00c41479ac6085c1d285bd1ada359cc61846f2555023e31682a2807b0694a104019873206fa00bc0211ac6023c6a880df01c2005c235847d08f611d46b78d6b1aca150cbac8446802f359c00c80171aa500666b1883f1aae617c00c81471ade1c8c6b597f51ab600f48c68c7930ce561a01ec1471ade20fc6ab87231ad6006400b8d53231a5fd463c82231ab5005e0a38d6f0e2a0a04109883f1aae358c01e8d4f0076005c06281a1104648a491c8c7902461ea441841478502084c6b1803d1a9e30746ad8d67028e354c41192b0828f051c3918d6b003230746ad8d67042620fc6ab80171ac6171c8c692a10182617c63c848125260b74458821d1aca19c43d68d550fe609ec3028650828f359c6b1883f1aae171c1408213007a353c00b838f0342354c8c68146983b358c41f8d570b8e0a04109803d1a9e005c67e838f0342354c8c68c790ef2359a109c2811ac600f46a784dd107e355c3918d6b0032084c0d081ad1aa6357c8c692d318f235bc6b387791ab64a7495042139ac620fc6ab87231ad6084c6b78715090a619c00b883f1aae32d48d54213907e355c6b1803d1a9e00ec00b85c7183a48e48d587a90eaa33f41098d5b002a0f9c6b383fd256346d463c4c1d9ac620fc6ab85c70c7a1c8c6b5808f1aa200840308063118635646b284810a86111c30d85d4907f023c6a880e1107e62346b7483f907e359c6b1803d1a9e03149588c7907fa30742de83eb0f56468ca51810d1abe48960929870907f359c3918d6b011e35446b1803d1a9e005c00f84dd244a041c9718d6f256231e445d8d65240220fa971c08f1aa20384c4652259ace0a0401e8d4f002e03149128c79231a354c0d092b11ade1c5491652b19ac6618c6b65225807a353c26e87231ad60a040478d51002e03149589225035a357c45d8d65003e085c6b183a9050216f49558d6ca5a7121499052b18e4635ac0478d5100c6359445dc48130651c8e3918d57117600f46a781af1ac613940478d5101c2037c00b80c5050248fc03080631ab235941b5921f2553186c35252018b7a085a45dcd5f1ac6031401e8d4f25c61c9c3d7922b0e46355c0d784e50076005c140923f30fe6032391cd63117635bc2e3803d1a9e06bc2728017018a0a04391923e917700f46a781af1ac6139400b80c5050248fc38ac08f1aa2008400f806100c6356438a8d64906335a495880588fef18641314765b0ce0e3a38ac4830c32098c0ab8446871f4e1490083ec811f358cbe5805f071e355c01e8d4f034e1c546ad98bb011e16f400b8cfd23551c5601e8d4f034e017c6b18017018a00641408715013e62140608c791aa6359c08f846f24591c5638a8d6f007a353c0d3805f1ac600ec00b846b0906121438b8d651ad6359c3d783a909ca1fdc1f2408f9ac65f2c6ad808f1abe62ec38a8d6f007a353c0d3805f1ac6005c0628019247e13946b5919725ee4b14a5f408fb1761c546b7838f1aae00f46a781a700be358c01d8017003e624c38788310eca22ec39887b309ba13946ac83511ad6023c13186030c3235941d4954f085d1c561408d6308fa00f46a781a7002e017c01d87170f5e1c54901838f1aae171c062922d2356084c67e80151ab60f9c1f78049230a31e21c7cc1d0286358c01e8019071e0a049548d5b05e20c7c07184af09564b4c235847d08f6027c6b78d6b26271b34b5052d39aba00f46a781a700be005c062922d0e425e84c5c52a980be00f46a781a7002e0e3c140803b1ac6359c23780972346620cbc4438f871e35b245dc03d1a9e017c0d380c5002e00ec387873126ce05249178d528ecb00f46a7805f034e031400b803b0e1e1cc4989835502c64d9c0e28d52871f357c6b197cb007a050c3b282810b9616f46a781a700be358c01d8017018a008400c87150e2e025c3cb87af23464b8ca588d6b09ba12146b383fb07ce0ea46b2838f0d8615fc25796e8871f235c1c78d5906a2186490f4765b0a2173434f80e28ea70dac6ac4683823e354a1cac14f1ac1) (q (ReplayFast.packedGroup 6 0xb3408f8d53280a003437a86511ac208443ad87550f5e010c03080631ab260946b24043803631e400280151a9e047c6a99405014200e491c80431ac60ff497282808423043c00280151a9e006c63c82cd023e354ca02800d0dea082c00d8c79000e0842006c107003631e400a8d4f059a047c6a9810f000a028401c80172436003438681a7041647f46a881cb1ab250649f291b702f20a1c360400d801a082a166c2cd1ab6043c08380151a9e001400d8c7906be0e540d381af034235446b58d53280a0e8437a921b1ac61de46b786cd072647f43a943a1800a00546a781a11aa65014050801b18f20144c2f8d62872b0b346ad810f002a353c00280a1003631e401c870d247247e4aa086f50eaa001c028820d07c2358a1afc0151a9e0014050801b18f2022c3ac42cd821e00546a780050142006c63c80c11aa606843ac4251802a353c00280c11aa606846b380a1003631e401c870d0dea053ec638050821f001404d8cb4820f357c0838d57021e053c6b0801700c235640ed80631aca001404c8e2e8423001405098c7009d053e087800b000600546a781ad000a028400d8c79029e356c0608d671aa6102408f920d0099053e087805f1aa2018c6b280611ab2002c00a8d4f035a001400d8c79002e053ca028d53023e0e64084925b0e4a058c3cb883e829f0ae400a8d4f000a028404d801b18f21024061814f0e3a04240928d5d0636084437e86ff0eee1f3c6b6823d0d02122c166844904ca07141d091751922186c11cd6f70d49084600d8210829f006c63c86f5029d043e00a8d4f035a0014050801b18f200e438686f51ace043c11c83951ab508e600a8d4f035a006c63c80050142026400b810f1ab61c846ae831b026e3554015822f318e1c4209bc1d330f5043e002801b18f200546a780c10c02354a083c0151a9e357c0d680050142006c63c810731825432083c0151a9e357c0d680050142006c63c811f1aa650140608d5b0446358c1fe8251000600349979240802b041c00a8d56820f358c08387a51ace48a426e801b18f20ff4237986707d5005608387a5000a00546b3922909ba006c63c87230b7a358cc4993fe820f001400a80c11aa6041c6ab87430142006c63c832b064620c4c4b8d5f1aba0e5c0df41078dea006c63c98c1000a00540608d531ace48a426e80a1003631e40838d6909de358c6b583fd08de06940288239026e0acc6ae83211abd041e209813900a100566b18d5b021e355c153801b18f2088c91484dd020e1bd43d2921b06be619c106801507d10d7e08386f51ab6043c6ab82a72452137400d8c79080235a4c3384ef07da35aa083c01b18f2356c0878d57044648a426e80050142026400b835f1ad613c42778d690802181402780511aaa00b4083919d30ed0d7e153801b18f2088c002847b047206946a9940530be0a041af800926821d6a11cc00501421d92087cd5b2452137400280a1003631e401c801706560c8c1948d5f1aba0aa411c8d63021e1bd4c3c986b106235ac6a9847b11625014c2f92e700060a02087cd63003631e46ad80170646357411c832b1abe0aa491484dd000a028401c87a51ada100c33e810f1ad249cc6b5847b1162563233ec017064648a426e801b18f216f41f686b124e635aa1f6c47b0f4a0014050801b18f200e41f583ed07fa003ca028c1d0e1900160028d628ca300b4204986488d706846a94107803631e409e831d1ab9010e00b84dd020e6352002cd67008600146ab82a7003631e411198bb07fa11bcc3394d484a300e491c87110eaa0942167c53902b500166b38045008662ec00d8c79007235b411e8681082a027c2358d63059e35bc24284831ad635944588063000a353c191832b1aba344c6af400589ca5cbcbb280050f5e1bfc14042b5854a4e12021cd5b008635b2140c3fd30c908fe0f9874f0df9010e02185bd0ca246acc5e8043803631e411f80451aae08ac0218d4f003631e43418840847f006c63c8017056a08ac11b823f1aae35546ae929b03a611ac18d828130f635846b1936110625e2215ac851056a174c15a88511ac661446b3801b18f2100c00b867d1aaa074cc3d8d61053a00b43d786ff30c90ad615a91ab9aae47d46aa8d630cfb006c63c867d1acd0ad64288d6f003631e415a82811ac611f420194d490a3214404f4651803631e411582370ca2355a428cd67003631e42418d651ac64a243d786ff0f5a480c2428d6b08d61054c6188511aae46acc52804d1a9e1a0e4a98682a357006c63c8017000a00b40158d611aaa074cc3d832926ed214600d885118f1006e8c592ab0b7a358c8d58d6f1ada010400b80bf1ab6359c23783fb24ee355c00d8231047635546ae81d30636009493d987b07460ec46b083e71aca1ea4c37401ba4ee355c6b680bf1ab6359c3408d6307f611bc8c68d530036353cc3087cd0eee20d4c4a401ba4ee355c6b680bf1ab6359c6b183fb08de028495585bd007e46346a98041002e0684c3087c90f8a1ea41f3829d07d6003c1d48d610e1a359400d8e2ea4ef358c93b8d6ca557358c6b694091aae462c93bc09b017e49dc6ad92ab1acd50268c68d53285a47d4c4b8d591aaa462c0308d63007e35b405080bf1ab6359c1528267046211bcb4c51ab9ada62bc8d5538584ce0b328d5d1ab1acd4c0e2ca85cca5ef0aac91c51ab9ac6) (ReplayFast.packedGroup 6 0x18e4a5a52e7842e47d42c885b4a5cb15cc99952ab8ab2565292dd25b237d4a6e28d93d4a5330e0cc21527f842a079293bc6392735496ea1f87d6a48312849744c77861e040a63ac0ed097d31ce076816c85130a24ba24c6d8b4a51848d546418c8231b43248c728c8319043218c6a98e331c463b863f18e948d62b7843b013d189633093690c4a48a63169174a44b2e84352521d8b26165c131520d87a25452901d75d0d1d356e0c381c494df356c5378d74a40309640f251f9899e46f407f51ab85c20bfa876d7c5066142867d58eef023e33da84ac34d2659416624f84d307b20ebc27b831d2931413e172963ea03f18aca5a438f8c520e3a458c3871161404e25393a89deb11bc24547a380660f043d1806e9dcf07c43fd877d305e1692734c2b50d3e5e2a714c559033a064c1be972c9c4b081c101863324e1376e96592fc845339bc7d38dbf1dda413c828844d26dd086e114821a9adf133caf74c7b8d9a35bc63d839302aa55fa411c46f104535ce0d081ba98f731ec0cc4d6f8aaa55fa6b6c6850d8135ae097979a9ad304acbb449b381ce03ac4d94d67a39203ea34ec5830d5a1a726b2c2e12a69358e1e897d89ac317649e1401788f2005a695cd2d089a34aa6afcd7b1e39357604e83da9ab701945378ee704da3bd2571c01f01f92666079955c92a30c3407f491d9332254407480ed123925464a880e715c5356607690189aaf11a42a9844708c1355623b93fc9aa7035caad4d518c1251041ab4d4f85ca5c74b494d1386fe07f498d4d0581a6056a678c0b900fd32d61a691e2996307bc2f9942698cf12bc256917c98c35e540e28fc894c30bac35249cd890652ea11ad5df18bd089e11385d70bc228ca114c9cd045208d2113ca350bda298200ac0152af2089c2f885e518c1089eabc8cb118cd086e4e68235044e086c6774cb18b3e55e4b53485183de21441804cab886a4c7264ec59b05691bbeaf3847d0ddd32463198d7298f30dac39b4c1d803e0802600d6a30b492fb6316825706f60a825d8c3b308892b9e2ab930895bb2b7484a9059043a353256eccf11a0a08dc80949d1877e38924cec6570da1264e1df85a2917b1954c2b48b1848a0d5a456c383032d2146a3085a6908316d435e932c907f0c6c10a8c6930f520c60f7947690530dfc9de42998c720a6415186bf06f652e4232477988d211941d584468ee7503c1b7476581d203ac4ca475b8eb603a4075899c8eb727440738ae68eb31d644e380e715b91d6607480eb13251d3ea63874f0a1e30023aad821180d1d4e240809e8117022c6f58dbf04ce376a3a7d4c7184d1c8e339867b21d91c5638a896a8e430bb49fa411bae86046c3908e29026632c2390c127023a327238ace6912991bae351832e8d63017415282690ee51a0e02281368cfb127cbfb460581da1806a7384be88d7154cba643ed879e369a1f4c38127310e86ac49790872b46d4347435f81e6066a166c62d04ae188a15ac435264909461be9342826b18e4b5d411b823604a409e8134846711c40d8870c8423010420c96bc829f116c1a1414781a620a2098c0b125ed026623880a9089a14ac0a587390e6a1ee4383842b001201ba047c52b17d9022e04590a104d640ba045c26d04d2407a00dc0b32655005e1d393f8802b2ec4456956f17c90036333866d0906188a005c4e51d6500160a38d57002a353c00d8c790116354c08f800b000a028400b800d1ab60a941548d591abe358c6b681db08065f240a786f525323542006c1471aae002c00a8d4f000a026400d8c79002e08446af808f1ab262b46aa81d30019023e1088d5f028e355c04780151a9e006c63c808b1aa6047c00280a1002e076c0a78d5124fe00ac6aa831f04f604c2108c0051ace051c6ab808f002a353c00d8c790116354c08f800b012a024405098d100961bd4c678caa829f0daca0c93e502c21554a484147802a353c00d8c790116354c08f800b0122005c15382b3055a356c6af8d59028e35441b59419282e058c45e8d54828f00546a780051ace023c00d8c790116354c08f80a1243a468c37d814e821f532c0b0408f800a026c0479234820f09ec16b408f8116354c00d8c791ace1c54c3e8d5c8117002c002801b18f203046ad82a70552355c6af808f045e022c6aa408f801600140608d5b0552357c1558d6f054e355c04880151a9e006c63c8d63011e1bd4c4584dd09ca4b4c6b5408f800a501400d8c790182356c6b183fd00160aa46af82a71aae00546a780a1244a0142005d8930015022e00281d30132006c63c8017001b0c94045400b800a026400d8c79002e041c0068d5700160c7c1928d5d046635540e9808b826e051c6b0400b801a355c08380151a9e006c63c92250015010e1739784801700546a7804308d6010c1d086fd0eee1bd43d28763002a353c0d78d6b034e3544083800d1aae002c1288d5b000a005ca0283251ac6022c6aa810f1ab2076c1b5941927ca487cb09808e821f001405093ed056a180c338867b27e235ba045c005280a026400b81d3026e3584900829c8087002c00a8d4f000a028400d8c7900721baa005c0151a9e0014050801b18f2022c001800b241a012a006c00d1aaa0734087932f001a355400d8c790056043c00a8d4f000a0284025804f023e354cc639404801b043c00a8d4f000a026400d8c79002e))) (q (ReplayFast.packedGroup 6 0x6d44e4908111ca0cec4e9850d258227020dac145036a56ec4a6833b09d106d60a284dd092a03b4a428ac72e9e06d43bd878323a61e1c39f87d9270e14bca909397097a11dc227803321de15b43f5870088cf1de41ac812d07060dec35f86bd161e2e1c4db8b97028a513c5ba92c108ce5d3c499833f1441119e07684950ef61e0c8e9873f0fb24e1c9cb84bd084e01941db84671ca52ba635a84fd15d21adaaa6c58303de50c62ee8c6ca7fb2464b218adea62317a472f477987060dfc3bc8c77959e30be98889948ef35744096837f07060dec35a944f09fa2b044ca8af115be1f5448c467d8a2e19f2349c6bf0d7a1de2104c37f0d26563c1ac8693172e0d64349837b168e08241c1812d06b21a4c6178c3912d631dc19d9250985f0d64349820915d7039c4b5475f8dc2302a349c80b15d61d7c10486930d7e30bc9fe80e501da039cb3e892ca7fb513c35b8ae916e930be349820915d61d7c1c18c2f18ee52149284c77828a1dec3c187870e7e54848f39795036e5932617c2090ebe1afc07280ed01ce59f44a64aeb86f61af458786e1168a51cc97a475f86fe0dec56092c106fe2b5c1bf8acf06fe0e0c10486930ebe4b0435e8a0515ee547ca27828d18ee01640e289192b3e06dcabf475f90162b3ca278a050bea051456f8495077a47a46178afb084e4ff49b94693825a2e1c9608209025a0dfc1bd8e6d15e21a4c07381b716762f04527925100921e0c378880b02811a4e096895e84130d641c1837f06f61af44db89a9132a279496089c111ca260419d804904122774a8f948d289e1ad40f383b7139213f43b291aa84130b840f785f5249a51dc3c089e10ebe090c12082c9041255344f14359870656fc36f94312c22579c575812d06fe2e1c0a283590bfa28821accb872b360d64288893286b31abc19e82e124a220dc3bd869323a61e1c297963706b120de41b9250a863585c36f8b5b025a2e1c35f985b16ea1254b088383136e0514af38aeb0d5e2e14c238b692c4249443bd878323a61cfc3ec9387286205c2b10c6af06fe0cf2b0bd6170f7922f64f189c3117a2782b0bc6bd2c2e1af457595e72c22588436f8b910b0631b4b1ac1ef144158862ec96170dbe2e42b0bc6af0d8a584ea398b84ac230decaf7c6df161d579e35795d186fe563aacfcadf0eca2462ac6d6cb004a166ca4c5587af9a36c40b28d9a936326c4073892aaac717e42f389e328e6277a458c6610da222c4c0f4aeb87061b7c1bf86af2b1e56fc073893293ab120c21f4959a73e16ca478c8f112b227540738aeaa3970084080505d8d421a7c639c11301c52cd6b5991e0958f0514ba791cb18e526be9e4963492972b1c4d780ed16691dd602f852b08ee5a0a165c0b105961dd40df41cd839e073482e47598eb2252c0768916a41f1134236920ea9cf0fbc0274ae9866e274ea7391da89d349440db84e89247248c4e980e901ce2ba2491c95711de03b4491412d86f60e0ca9c812d0d89524e071955ca1df02940384605a2c608ec877412d87060deca9c837b06fe0e0c096944f24ce4e3cadc92f501da4b0430286b7066e49443c187d91ca6202c63a4605a5821b6cb0b860527b70cec4b6460590161812729d62116d104b61c1837f06f61af4960944f0d6e1ad419b84fd025a499c9c78f8f1ca656e430292f49ca70edc1de948d162904b61c1837b25821ad4ab186bf27b6528435e94930abe04b4913929f1ca555fe72f8c95047a3932abece5f0dd23b827e1cfc31f7a19d47fa4fc38d0219cc7e155798d4243b2ab7ce71239a0562ab1c517094e0e0c1bd978b1ce21a942c693052385556e17088309d831a84178963490433dac7a08f631d82208465f5541863a13da6fdc3991bf64dc47885539894e1afc2b8957d26b213ea561c1b7135126ae59889ab01da2b0aa9ac4a70ae255f49ac84f4855f0acc157905aaa632e4c4f081b712cd46ae25f944323550bfea2182feaa5f4f6ca49548f8b1a1af42da93c5291d4f6e277935927b5549632b9834aa430e24927550d8d46402aa82c1590a994dbe0cf936e8c4b164c31252f7a03e4bda6b4c19f1ad1508e1d99422a9f311ecc584cfd816633f2a70c1232a09535605994f89a630fec698506d88666102801d00320d9532603097e8a98f02b4be452ad88e64ab2a5fc69f0ba100460d480109ee3088c7b848af88ea22baa54c44b3141528e23798be88d718e42355491850a5592a2fc5572d19510636697daa87f0764bd254278146558aa10c0272f9d503e241965ca813137ca6454058c4e53829cec551273933c60c28cf0a7ff05cc682531f8c524c7a9fec6272fa94fe602e97a6a7e301048f053c387025b5a9dec37d2e494ea617896e0a73718cc41e536d88e64db20edc1db2a494d9e0589366a4df06a49374f7185723dc278dc2a51e35383609c8e0c920b154c48247bb84761eea9ccc5552ba117c62f89520a70b1514acf485590aa5bf29bbc20704060754bef536f814a612a9b4c1a72f854d0e1be9610a6830eac22d83d8859f034c0bf82cea65f150c8cd532b8c3246e2697c3f52bcd06c60d886cb28bd10362068d2f08020fe41f98d2c881b54c4995840d080a34d2995d123082634a2992c0f52ab9496e2c185d90a02496a82cc51720b247b2455c55511554c6e319980ea5ef4bdc16852fd8ae21b4c1909492a5ef) (q (ReplayFast.packedGroup 6 0x4ee65c8b350832074c02091b50276085c2bf92b5040609946f0828505060bdc172918d2316478cc3d927b01420c8c0708e331e6e3b346c18ee1005e04bc8f3457f8276074c10b85cb0b7a46d48a983ef08322cd465c88a708de01041e385b107a215fc76094812d7e01146d898a31c663cb47818ecd313a02d43d387031e2e360c14297349e2f00bc0b494009def54ac3d3457f8b620f1c09d81d3042e172c8da915307de106459a8cb9114e010476094810afe0374b74457fa9020f1c10b85cb0b7a11bc01f83ef1e5a3c0c77b96bf008a36c4031989d016a0a9476687a924723ce40d484850afe1b3478b5153a00204ea8a8c3ab22a104ee0e9813b042d45461e894ed088140061d5804103a638bc10b85cb2dd25b2c25795bb2cd20f44a6b8ebd9bc24ad2453c041228a45247548f27231a0cac1918fe3223a43fc059812f03460e5c0df87450e961c0c3e78ebd017e0b541478265114e381275ecfe301660ca40e990d71d16453410b927b01ba04da745c473254932e665c8e8b231a3fca745c1d3042e32e420c83ef008216f4745846f20021c9c3d78ebd29f20fac2718ff922be02f43a9500199722cd420c918d1cbe3fe4063811d09c60432745ccb9231a3f8a6d8c3c729020384b744cb9966a10641f78041034236c465c942d0b7a04ec2e58e8b104a1c9c91587af0e8e40048a48d6b02c605ac7028285248d40062de846f1d7a53e41f583ab0c32138cb74981722bd3a2e75c8ea908de538470fc4e3316932e68da91f507de10646d8813b0b9616f40d081b3166a074c0208e8b256a49942d883d105ca5cd493d987b01c20314add86231c3e0c7c8f1978d28824004393922b0f5e1d1c75e91491d5232e46b5500183422094bd981109c3f02cc0d08e1f022e20948d290009d1710648fa813b166a3784bfd8e8b2315400675e90b1223a44f423694f09d7b11bc8004e8b84ca02dc35a833d069e37d49b88e929bc347d40e9804104060b941bf8757053e4a3493d863922d60f7209dcb35083255d409d85cd256a1aec31c869f0b2a13541ee4db187de451420c915709c62cd475a97d10e4e1ebcbb29151236a1d5c70991f526e209949cb94d72ab12cd620c8db11d1604146f0802101ae2cd475e9157228a138c0698f9901ae0bc40e987571c2647d40b384f72c32238c0798202966b074c02081210246443c9be924323ea18dc59a4ebd9bc2034c0628db11d16068420c83ef021248ac3a38ebd1f224dbc3ab8e049d7b03140d081090e4e1ebc05980d701a60bc40e9846f042e16f41f583e709c6003c75e927b22c246d415590e8a0030facc4e84e322a53af60d0846f19fa48b40678f9a9bc3074c0208de09d17074c0208e8b1d7a03446f04ebda36a3c0a745cdb103a601040588e8b1d7a3cc47938f1708de00fc18f8217064a3c2c1ce987b01a6035c766961924f6017c0cf92b51e76099415592229d7b010475e4e8b80823a2c75ec0d1065204da745c1d300823a2c9be91f50636162cb5981369d17074c02083872e625acc6f04db1a31a3f8c7f9846f08323fe40e98041236a462c3ab8fc1014236c48fa805d1bc2031417880d101a6035c7708f5524f6138c0d39001055648fa6f0d87b29020c1c101413baaea106409d85cd0b2a164c34f81d304060b9495a837f04ca0fbc020918d23c646d48c58757063e0c8c04d829f29a2557c90f8157018a0d442238de11fa63f8c7fc8ee11fd606b470cc4e32e5d37866f08f311e4e3c5c7818d8308e600fc02e93669bc3387c9b88e191c2638146f08cfc9c3f3a6c75c8eb51d523a2c1548cfc82774ad40e9820306fe099409d8ebd231a478c80087570646387c9b88f3a827745848ae85cd0d3e074c10182e500824634bf29001222a02cc09d91b521e20e74aaf80c501a24a8c79d42db81820b6a59ad51f0b162cd2b1bd0011fc6171c7da562188ba01fa8b6c2cd09064e424bcd16d12f1585e18f86d0ac23133c08155e7a1c213948684f4783423d3a762cec5034e06840d68f469d8b3b140cf81a91da93b167628ebeaba3069c0d08f56a52f0dec12b92968ee71dcc1bb4045808a009410b84af2c3156ee241821727f612bc93d48b3890622caab8d42d2d96535c90f84452ae2567e0ab84af01c54dee05a840731354a2ea51937b2695485e02f928a807b11b4059803d242d566e1b48e708737160c0f7839aa3cb47943595521803a4e72a65c041301524863ad88ed01da24825b3c47316cd5216c298004a72f42dc709826921c54c468ac867521bd4bfe2719072a4ab00bc053826923cf03240b492fe98e331c40c9410f821e064a729d619042d012e01480ab0256012a638d4cb23f5300e03082a524713006afd8bce8c8319046384aeb80c201746e949dba4aa090a4acc63712b24f24a4049d3858607b460048a3877e569c4c9488d89be1384786477980fa11922d3c1ef06b21774446452fafe615da274c1ef0bde3592233c48327f50e6e2ee85a686b30ce445141b587062792096c38306b206d44f28359025a06d4233877906fe0dec5a3833d15d630e40a292510ef61e0c3c3873f249e0e6c8f3420982ba41720dac12d07060dec1bf8209289e119c3bc8265036a30cc52789db180603b40e2810312be06dc98892c1178106d6a2781b5168226a459780ed038a040c49381b714224b049888b1e836b) (ReplayFast.packedGroup 6 0xfbc20c813b0082074c70f91b5012a00441c58105026e03143ab918d0b9a1a94b5f9001094a0384257812905060cbc98986b11ad6198a358c10503425fbc0d78f528cc710648c593130d721d5c0c985bd236a0fbc33186b10e4a434c86d8c9321cd1c963a788e48cc7390c3318ce08d63106435c85b10eae064c4f289c913022394287823b2ac61b5c630428387de106409d918d236a1d5c02081d31c3e47d409b838b012a1734b5f90010d4a129407081290022041406285bd063e3b146b585f90d021ad48da918b23ea16f418f8105231a3b142fc87571b4a064c01d80a103a60a0ca688e3324ca0bdc3928b73152a198c1618df70d6242aa392cfd11f1637f474c90ad022e4952331c72514d917e686290c10e4a3a0a141c65513ca26042fc89e28253064c8fa81d3256a080c6f081b925760d3418f84490cc6369430188bd13ca17e44c04095820a462c8fa85bd0eae46d48c681d3008204dc94680c52d66034c06b85930b16172ca8e92b504064df4346826506fe03cc07b86b9257618e414f921d06a2471c094809511da2cd423997eb050644047f2839d0f2923b6237847d21ca456488689d91fe904a622488ed16ce138c1f587ab23465384a58810d02523d125b3c03b16ce36bc7a88ffb1f7e3fbc7e4805d034e08ec9b64b67807606845b3812102121c7c39387030f5e1f3c1f3800921de384470d92ad1bd12d9e88890bd1be6441c155805d16cd23b604d88ed0afa61a259acfdd21a2450487c89d9873a2dca476d3812d4223b45cd8e1312f123b66fd979519962094aef85f30bf2311a412d0fd047643521c5c1050082074c70f91f5070e0cbc09b838b2d66162cbf2438b8082074c09d918b013647d470f8387251a3a3c7038137018a106408286eb035a16f40508757236a46341f780111912209434f80e1095e17340c994d10caa1984b50838b19c2276459a88ed29661a0486a4b35822e04747ef49d9800a38f475180991d4d0e2e0d6838b06a245d413289d9000a017472a49d98e4a365c4ec8e091926385a4ecd3711ea23fa404c8ff68717064c0d6810500760e2c02e8e550e4a365c59a868126ce27642728ff69cab06b401d8a6d2a123a22536ca6d09c6048c72b4825807616f4b74927b2c32487495a835104ca39541c5805d104a4dc49b38e8d1d1219cc09198a8904b06b401d882509c61c9472bd72f1cad209602e8ffb1f7e3fa415b844d16cd0e2e0d68005071636bc392c11d14d90e2e0d68117104a29b43928de90f2e0e2a72ac03b1caa36a46f18e0100c64d9a72ac1ad00763a147dd8e551fb60aa4017920e9d0b017401d936726e23a12703d4d72ab2198c9c2900b2bfa111a644d1f500223a3c02081d31c3e4a3409b81ad0eae46d48c6841908e611bc6b590012ae23f947038c891d5535ae236846f1d46380489d8fdb02d635ac92c88249d1f0e1c8fa804103a6387c09b8419236a1d5c0828e190b965acc1978ebd0b6238cc932830924f6038425783d1094a46343ab81930aba1b02719c1fd266d387e17882e52902080a70cc1d330a255d42e6832f026e4ad4101869f061a5f7c18484d5053e18e495d4e15807e018ca7d83a900c63c146bb85bf246d384e8688675228d37ee7dd8fdf19731a044bc4b9ba29e45047cb882f22a92cd677f8f8121a6436c41790e694db387c0844a298a022922471c6811d861a047808e271da235dc77d88a782ca026241fc1790d810e5e237847308da44fa141cfc30d0219cc87586810ce63c1467e90d88373074c95a820306fe0c4a008c397027610641f78041231a46d48c587570142064c453857f050629b47628011104a045c6ca922b0e8e06e437588e3107e447c1cc90de907f28a4271839921a11bae27b951d107e1baa008cec5018e3d3c7f78fdd1f7a36b47e78169023a138c008927511c65cbc7db835109ee129c7f394d7283d29b61f7841902760e5c453918d236a1d5c2bf8283018e462c0508041064a04dc071869f0b9a40045368f4f1fde3f747f381a71c3129b60d08825022e48ac3a38d9503750a0e0e98ec91e5e3bf46bf8edb033e04bc1418399073a3c4418f8f068aff074c0208323065204dc06e96190afd229e8c68757032646d40e980411c823ac472c8e87000a059c4538e2d06560c8c74b8e8f0d725f4a453c19f1d4a3ac408280cf09c6048cb9788e31d5a13dc2558e2e872f10641f78397114e38b47588ea509c647d42de918d236a3964a7087270f5e5d941f58ead08fa400475b48a783a6010445382030b5e36c2514cf1109c6446a453c8a714520e5c20c837f008246348da918b0eae3b6c7f78fdd1b5a3ef417291e3014200ec08e84e300ba0c7c8fa98311f9e04dc91581ad0552038491c927b08fa3fd2515ca6d13fa0b1c51548a7914e28a695a926503a60104a4080e1078e16bc53048a7872e04ec0e9804104ca46d459a875723ea229c2e58db104060b9451448a784ca1a34aba88a70cea38549b88f32966b1d5c77e93711bcd28a635280e1026d229e13281d304060dfc3ab91e3196a0c7c6fd8795973628a45d6439783a601041918794827710640e98041166a32e409d8eb522ae3cc48c683231fe604bc1cb8f990f2b0364a40857fa56a629c1014397a31a3fcc195912103460c8c88583971d6a074c14187571c250a0e0b280c9014a00bc9048795260d)))) (q (q (ReplayFast.packedGroup 6 0x5cbc39392e3225504862be854f047604847ab8fed105e3ffa090c121199508ee8828c93222504863028121296504d6c0e9809072504a690f83910cd6173486c8fe5220245344cc823a821b02648da81d3002246348c591f5012a0c1c1868045020a0cbc38a92b5061e1d5c00b829f04ca16f4050809b09fa00ec1f780410c7a173434f85930b2a557409a8999243a355c22080c501ee0e4408684dd0afa1ac42a78129072e1c94239839d0cc63eec7ed8da905564d8a331c4dd29665e540908563217619ec61b439da2963f844128cca82531394094910922b63fc411d95e682531c8c33181291fb243341ce90f482530a743d387a90e061f249a594131c150436094847d0f561ea48d187c92962044408681a11eaa3d0c7a4937b1e9904a61cb872502521c2c393934b29623642392c03b21a2380c89c8fdd055611e40d0936282531f3c09485290af61ac4088871f0e064d2c7028de326f638021cbd0c91faa44a4879823b8476332a094c7cf0f72220c70090cf08a24ab200bc1d3002202648c6918b23ea0254183830d236a0114082832f0e2a4ad413285bd0142026c3ab83ef00820a1c31c862d0d6e04a48d697e70726505436194cb004a11042e580c501ee148426e8397002e043438f87270e061ebc23e90d11c0644e49b2912288fb11f41f5410da9623d1c088401788e6005c1f587ab0f5a468c3f994b10222194c0d08f42802f005c39394b1021a3e140908f4a802f1ee43cc86531bc6426486490cf08a2005a329c473055619ec329439780765744088872724561ebc392839707d6436460190b28e4b451cac191328e2b01042c59619071a13142bfc6b70a4102660e98099042d04ee1bd836e813302640e98011012a46d41818041069a106c09d85cb24f60e342bf46ef85860b2455e46eb88da1134244925700e1198e49c8b79174e2e345b689bb01d210a43f145f9a2d613622bfd16b0a410e36b1d973687171d3c38a40998022074c04a82e5013108460d488d706aa1e4c398814c83731b7459341b18d4a04de25784ad004901160228329064647d400881d30082025404c80d12b22583c0124045a3ea00440e980452cf20252022d1f50022074c02280958406162cbcf4045808a0c6c8fa91b503a6010404a916b0361025609b8045063647d48da801103a6010404a960f004a03840d8d27b02771a345c24137808a0c6c8fa801103a6010409d927b083645ac09b80252c1e148209bc01123ea04ec20d81d30082011418d927b22d60c3409b96bf0a4104ee02091f5008a0c6c18685cd026f1a7ca49411d9af6357c08e8d7c808b0114094c01103a604a435082e52f3d04a68fa8041025204d62c5955d01a606e2094d1f50022074c020979f0d4a02648b58d53012b148420d4045a3ea00440e98041008a172c20d979f05ca49ec8b580991aa61482022c04523ea00440e99575256a080c132837f23c64c0c04a411d88a23ca204ad18b23ea028404d8757236a46340e994cb0b263c847988f031b063b847668f3b1e4e0474019819f08e60aac93c4045a31647d4050809b0eae46d48c6801107de074c020957530a2173402292b5040606e42c985952aba099408e80f3012904762248d7b08823c742288d7c813306e418986bd291902568c591f50142026c3ab91b5231a00441f795750b9a4ad42c98595008a025431c8d56812b02643468ccb012a251c4e281b716d502562f785f318b501166bf805d1db63ccc77e8f231d923c7c155803f033e1bba008c1d30082106409d918d236a47d470f8137012a004406896b30b16172ca8e820326fa1a3407980f70d72011476d8efd1e5e276478340999f863b4476b8ee31da611bc155823b2ed5011608e8ccb02523c1477f867312f1004604a918b23ea04ec02081d31c3e46d409b80c5251a463420c80110afe026435c81b9065e16bcaba8db1008a5afc800931308320f4c2d88757236a0e540c9811d199604a478081a5042104a6340823b12f23c2208eced119723b7204cc13b231647d42bf8011012a01040e98e1f236a04dc050809b0eae463420c83ef063e1bac08e8129013204d493d84af0aed04d637595751c324ad495d82872a8615da094d18b23ea15fc02081d31c3e46d4946809b0eae10648008e071c31026618f80991e2a38ac76a8f0d1e263c3c6bc888d005e05acc134099863e0314094927b01c212bc76288e3026a08440d88e431d96360479580991e6908466bb8f011df63b0c4538e2683630e640d88e311e4a04bc95841b187320aa441c87cd0f961e5c3a4838d037a06fc71096b8826b3b4476b8edd1db23b7c75f82a9007e137c3ba4129863e074caba868d0daa4ad410192bb069a04d40948fc312f23b7208ec041083204ec8c591f50afe026c18f86eb002202540e98e1f236a4a342de80a10eae46341f783d307da45ac10893c1040649ec9fd8577069a1a343688397023a04a47e18d711da23b5c7718edf00ba0aa401f81b082535e540948f050d963c02094c68107321e5208ec3971e2a3c6476a8ef91e1a3c3c0d282ab1c2902568c591f5027601040e98e1f236a04dc062928d0b7a026c3ab918d08320fbc082838b012a0044094858b0b96080c0dc868d069a0c7c70c8e07243a0e5c9de85f91f863f44728811d12d117e60d085f90d021e54141c9e3036e25a2094d18b23ea) (q (ReplayFast.packedGroup 6 0x28c45e581ef0bba516a5e2cbbf1462124c0f792e096af15c42a99525094e608a51acad7178260ac8ed45f9a57a592404c8bc71766477c5ab8a350bf22f1a5abcbbf1462568c3eb87ff138a2f12435c0992c924af41bc886b0c624c24a3985531bee15d404f8dfb151e2f1c5188bc9178250f424a88010fb22d5a6fdc63105ce318c03c868b252e59a498284609bef21acb24809906f24c242a98bbb872257b2435d649257a02641bc8bc714622ecc8ef95d710d637dc6fd89c1151e2f2c03581ed177521ae43585f9b03617e26fdd5250aba4f426fbc3793086157451ac5712b4917e651a8bb2868f0d1c2fc41b1868e06c209bc347026d0e361a3838c9be70d1cac64de9868e47824acc34712b126be1a389ae9bc30d1c7604ddb868e4c926d8c347246936be1a392029b5b0d1c6ed4d6f868e35ba689c3471a25319e1a38c668ea70d1c3a94da9868e55726d2c3472d2d26661a3899894c30d1c5304d4f868e353a6cfc3472615365e1a3987a9a870d1c6a14d93868e5ba26c8c347273d36161a3983e9b070d1cbbb4d81868e58226bfc3472e9135ee1a393bc8adf0d1c2b74d79868e4f0a6bbc3472dd535c61a38e2e9ad70d1cb894d5f868e5c7a6a9c3472dcd34c61a3904e9a570d1cb5e42eb868e0baa680c3472d91338e1a396ca99730d1cafb4cab868e3eb2652c3472abd324e1a3948099130d1ca0a4c87868e4a82631c347253d31861a3928297cb0d1c8cb4bdd868e46625ebc34722f9027e1a3809e804b0d1c0124bd5868e45aa5e2d6a517912ef6319947297770b0c2c29672976f189ca39428785ce0e449eb404380860a1c5434bb5a89a0cec711491581da03a448a4ba78b3258ea5cdd799065d08ee5b29390813308ecb24809925ca2ed42a98ba7094e15c4a9298350da6526c5cd854f2846489419384fa976b08ec04c8b73174f575c95e4b9b82b212bcab7423b9772592404c8b1f178e155494c8b5b151e2e6c5e58a31166a08ec5e495cf176508ee0f682c3047650ba5cdc5550c4e54945b19473177e2b5c249869c96e715c45b94b8d8c62195c21a976319552de632b86ce96e754bca9a4b6387024f42563c471091102665dc809916c62c7c5e08b5b13822b5c563894296c759e495e40998132592431894f322f62c7c5e38ad7151e07c4a398b628d3b0b845e48a310d3a2efa5b1cbc9128628c42c180eb28611a761ac87850d392d761ac946128790bfe24a80eb05fe572a563c33b036e2b1a5acc23b28b52d5e9f1965319692d5631c807b0541026604c8bb2966b50f40f682c3047708ec40145d5aec61754bd7409997724af404c8bc7303628d65e08625179528ce98e8b35280917662f985d9146921e62f38a3286c710a49e7409996aa02645ac4325892642ba04cc36301320c9443c862588520efc24a86b509fa31f43eb87d1102a474cb5496410a590c961928bca8b4710a41df86f32c824f3a192c3250d3e17542d186610c4a173a2d1cb5510f20c9404c849106c60efc2d18bdb0d6a13f425c87d70ffe54442ee8a368b47168c5ab4b27803e598a2ead6f700824c8a192c5d50b260c922eacb5510f202641b183bf0baa2c9c5e245d596ae02641b185a3877e168a192c6a50cc2175419286d0964f2f6c35a84fd18fa1f5c3ff95110bba2c9a2d1c6b509fa31f43eb87ff0b461b845af4b55976a1b845aa4b59978a2d5e3708b5890f32eec3708b5686c72f543708b5c856b0d1c2c68b63056a09641b181b090db2ef45db8bd68c2721e49cc861310d92dae5b286a496cf0bd417380fa96cb0d1c9654b638aa64b2259ac5992ef92c9e1138a368e13189ca1944f58ae213d20e0c17303810936018826b039e01b4384824c952b0d1cb6a4a83adbe0452536cd2b190d0f061d283c0917b22f418b4a6981f20fa435197d6947303e41f486a309a927669e882d084f301ac13c49c58bba54424ddc551277d25e66648fa7128f336c10e8fb491af033c46b48ed88de0f92471c529087d235e294814a917b1a8c26c48a78c6e603a446c7fb0efa60bca2a482f834a06ea412c0f907025f5c35183128fe718ccba647e3845e34022d1c5830bae168a3e6c25906e91ee6250916e8f6f1a941b697ae8f5b125c8ec47998f321eb463185f517b91eb62f485dd17ad1e6651c8a650bb629a23bac7751a8e551c8a247978dba296a3c9d7af0c451dd6abb8d311a751d3ea1695968e631984aba472587a26112391c0e10335136e2ac84da8e2b16440e985b48d630e444ce4663889a206a302cca50ab61af4234459595063a821cbc3971c69118e231816902ce3962231c00502ca36b21cec6730d0243aa1cbcd9f02d605946c2423b8ee25c6a09ac19305a20582094c121276e336435d951f07b104861ed83d70c6a547a088c3f50f6d043689a914907e2455a00bc0171dfd026604c8b630dba2d9204cc6df0dc22f9204ac01100b1023e671800f08c5011602e80631b25010629f84812ded005e86990cb21ce436c86f8f810896023a008c0170022106a00bc0990022074c02091b523ea025418380170d1a59e42e5927b071a1314290401783a6004404c918d231647d404a8307061a46d40228105065e1c5495a830f0b7a026c3ab83ef0082005c14f810d026a487c094835107220dac33585cd0d3e1654aae8999018a04446ab84408223574409084dd0222) (ReplayFast.packedGroup 6 0x36446719498868f0f542ab86351bae11a41a3983900fa026c22391c49f5b12847d683ab0a992dfe35386a916fd3cee9e08f3b13753f465b483bf16e93f3ec16896c8a1f143c49944f5894e13d27e4c69709793f0e31b94ee9657318cc08809e96371afc35e975a8a0b2c6c2828b2a9f7702bc0264fb787aa26ea7d6c4a12dda4e327ccc2d1165d143e2878b74920b18d41e589049f2f0be434a86b29f17162ca4c4ebf836e278a5cfc2c3154129fe1628a7e904b20941e68d529367466c00e492d973e26cc496495581ea3642490cebf01f91d6e490875b12a92dc636b8b709af318dc6bc4bc5922a2f144c84ed780ea027a745c525221d34a69d98ed729f9344e31b97332792344a4eec9dd29b22e3a3ccc6311a5117662ec8798816b02d4745456d88e215b27c2c1d32d590ec624083b09ea702cc7a94f5181663d42411c0ab104532ae7848caa9a0334045344ed989923b62784c58f1e11011602f80449f030d9ca864d6f8946517a0c4c189099a040a658c4c51add0d061a08cb09eaf06acbbd4f5588065eaa058c0b13101006e0d2801a8adb06942b6435f87020d7a1d8c3b1280d233e31688ce9ea711bcbc94f51834a06f27a5c6292da5354e6a98f2a9e9343dc87f83f122153d1e31a85b49e8b447469383f7223121e6753844127b221e27a1d28d07b93cfe352928d09920f5a79dc3cf0a493a8e6d48ea29e43129c6d2439d873a4c42391c6bb0d4a5acc3914a6981f229a479097d69e730a3c9f047958dba1e5279bd3570d4938de28a93ba9b430f4cb11454b803a152a6c3ce371b0e368479f4f358c5e358c1e8920d114a266c2c78d569e6707545ab4be197c230ca797cc932a29125624a945088ab18c42ab83cf08aa11a2796c2f52b3d3cae175933c9e532a5418b4f2587022a5417583128b9f196c2e74f23966e14244934b5785d22d5a789c06b1e253c860fd8bd49473156407c8dd7147213542528bd69e3f3a9c9e04f1d8c724b5a78cc58b1dc134a62ab8464917f417c45f8d29080e34d278bd6dd1a3a100c87c4f158852091c0358dd49e2703a40024e8f8b1616cc2e882151d1d3b262d78ec89e230e0ca854aef8d521a9c5774f0fa31a5cd40ce4f0d8d521a9c36f8b7e9e130f2cc224f07a9da4c04782c665087d3a0e1c88379150e50b47414f03ad6603f22f9c0dd065d179e43f959d0be65d442f34f01804a3644b1d4eff86421b4a2f3c6df1442179c5c84efb9c8656fa77ccedf139660d2771c4ab2e793a3e1e68e8e9dc30f54c224edf8ae24d6a76ec1370a8d3b6606b80fe8bfb008c2fe4ed78b1e164471149af8c6e26ba76ac6a10d3e2f6eac890ec94cf034419a45fd804247cc31b8eca8bcb179435791b1146e179c5ed45e58bfa17dc2f28a66945328a451f4011802216da747c58b1d1d3b4e357833c9a27388c689494181a2034c4a04ecd8b1a5afa765cc931b2216ca4efc09529b525964ef81b712c93b2626186a49d8b58bc00e4ec18d423b02761cbd70b1e34c2760ccb70b693afe8e496b29d7b181c31e86d09d5b4724b5f4eaba4921a1a695c3c51a55359e24f84fa90f34e342408ea68be3359cbe045d98be217642f888788c435d8c3104ea789421544a8280d30a993a8e5ea86a49d43206450146558c4e19543434e9989421a92747cbd51b2517ce3578dff0dbe17cc51040118022107a746d4a7083d3a26351832909f53a1609682a09d070b9419a8e57af32561272ad18b0845394636b86df145938f61769597173631ba71ad30508bd38ce54a819c9c635a3c6144e2f89424b423cac6df0f2938ae069815e9c4f309428489689c4703dc0124e1faf320cd26fbc2150ba12f4e36e8c46979303441984bc7a7525bd23a0c37b0e812f0e2548da496c3034c07e423b85ce4ebc0a8823a95932b245e74b5f892a40fc9284b07828605149c68bc095ab2f042b18bbe95931b5c04c8bd0945f0e0c03d855b0331286631894f28d3b50ac1304099a57a592404c869d072247c44ce944f05da0e44af684a12b6e472408a89b1af8a0cd24a0cc6f066924ae9d68334850f56941c893e3050e61b4ac2469dac924af434e9679178e606cc018941160e2b245af8a191bee2d8449582e10bba0cfca3b4941963e28c45478bc9166a2f2a2eac6570c4e175234ec0992c924af4319931b178e51cc34e85510fe62c7c4e08bc91462250c70f8ad68d3b18cc98d8bd328e62c7c4e089b10d3a28bc5e18ad51282387e0f785830bba387a34ed44f0d3926c65648b5f143226c4aa6469d977e2b5c24b869c97a71fcc1bf8cb5099a4f8a3f2c145092e1f9243cc87917a5276698d855913b114be297949a8a67527429947e58fca5122710c5710da527661be89d88bab17545194e1f81ce31b2116c22d0da1386e3fc880f274d386624f8da49c2f57ac36848bd86fe136445e8e15894a128c0fb80248cc3198436a4e1182d220b2646d19d040529b65368c8d0896114464544db89b2384426d4e1386fa0bb41c896912bd9384624f85249c0f198412f4b5587062d526fec0bb05b937eebcc87129bef41145644bc5922a574a5abcae3062d026604c8bb8810702ec0414a358b0621ae03589d2901718cc2fccc630d1d026604c8b5a873751841cd4099a57a202cb24809910d617e431892f7178e2b5ca39982b17922f145ab8ad7146a1f5c3ff8391133a))) (q (ReplayFast.packedGroup 6 0x3cdc330512984be1b9c892d6c70d7a4486c0c8b84a23f11442258dbaa2272c5c52e49e9931a07b44f450b5ac52202a84fcfd312d53fb616b8cf4975b154c96146ef8dde2eb4377911e9c3758a46314d0188420432635d2cf2b6259846ff410d813214740864c659c36516a60ac27b0d1d0b3ea6682cf0da52d463179818969f28645c24b4b87965f62514d19d268d0d7e16b8a6b145227f450b8a2b213d054e2aa815306bd1996332809e966718b4a774325981a312462b8c27221a0c92595cc6b18c929a68898c149473285c4fe8fed14d6091c85a48258c662caa2d1cb29169e2ccc59e8b4b0b462d42181cd01104a28e453483031d913cce79982629ffb29745cb8c5703da0b0c7fe511f858a2a2a88ed11d1561427e123909ea23b17bc0f682c51ff9446e93d86d08a1314244724fb78bba3142284c50913ad2d6636f8a208b4717742d149ad83da2d644d643479f6e0d1a88cc1fb1e5d445e2f386b310661fec0f6943d28b63132884d69d03da2a7e4868509153d2c5e524850911f528d67d38eed023e33ba4d6cb4f135a2ca451a8b16982b07b460a9108a2274f34a244c15a87a305279acb471e6a315a514ca2914b9444620692bc9e5f364479750ab8dce5c9c12d4ffd96b22d1a79acc51166a3122782c631303131066208c489d4f18bcb148f3496372c6c18b4ced89425414b14844098d731ac2ee8a6a98831f94558480fad3a308ca2d87f9101e3104493890d128a51244af4c41a156142454f8b372892306a611cc230a12259a3f2cc27168e30e462b89e50fca2fd260bc16103352e263f98b8496ef196c5c24b1189423cecaf08e2293732e1c49989b716ea2e3cae6985c8fab277449a8b8913722c443ea8b7685071b841414ba999ca2b8c7fe49eb975227ac5a88c41182e5d544bb4b7b8aa654e436049bd937a24ec0748b7a97d71dd404c486d90da13fc6768dfe90db2fac4364c47971e1b846234ceda212200496787d9237e309a4e1c487138530ae43c94ab1d4d0cbe08a832e98233c1c1d59300973b33b478286228a0730ac4b88b9d0a063042887c0990a4e1032789c4ab239938ee789893a9b1f363c71d8004a21b2fd41df92cea21316a4a06858318d5441ea8095069e272a2c4de8b6f1e262dea882c7f30c6606441515101a5d64a342ce50fd9892315c606960d2c3943ee2938aa319453cfe1828f3ea1f313c477f4ed1ad660092666cc9b1c9a333408c8ed09a37346c4a1428180560a0287ac4d10d81398ea428e62a1e74a34aa250ef8dbe1abcadf95b1161e2a04a1d8b86a1d7439c35786df2b624b3c6ff8b690b0a228a873c6df0a1d436e2908420a1b31abc36f92cf1bfe2df47e8925b17214356210840d01313ff62ce8ffca1a7367c30f4dad804a10f46d650cf8a6e1b3a866d77d2985432ebba91e2a0db41b42ce9710a1930824b5f50c5879252ac9c14b738aa22dca2eac6572a4a175285dc6570bab1754367416d836e05b24c5c1b713153f5e0db89e49fa742ec4f24f45af72329a74dcb651d3133466688fd7081253fa634c631187b0f3cbbc4a6d8d761af426a86a3062d047674e8a6d02320472537ca6f0232320a5cec971182230f45a589e92eaa2e72374cc690dd2329a693cd271fa604ac74d4d239a463d12692d39d2965348e6928d230806445a692c40f07ea34927e3cccf1f8e3f127f0c1550aaa12b421e854c88174a742be43f3982e3f8459942a1813619b2130c2a103225d32088c61904c10436086840b07e644c41fc9128821b0434088912d07f644921f9c40507e645125fcd83b05352fae5f58c1107720ef45fc4beb87760ef45f550c1a2ca2f3a85ec5490a9e1aecae49868a17706dc5cb4fc787ee3f1a859c6652851003612d800ca15f5aa4af28606980357742a4456f980215ba856c641046a458a855c50917dd3cae871908f043241426a6cf2b03ee3c9268ed14d1a3a3532835c26b15612f665ec9114a0bf0fdc8234dd797ae5ccc35d8dd69af307f46bc4d87905207f435097f8910f361c4434fed9fda29aa827c52b1a8141167f983fd1fc531a6abe812b2f692f0e6348bc300493a76b60940b1d393a5603584291d2940fe01083da9477296c2438a3a9dab162c76a502b8ab2156c1ef500f81c6250c0bc8ca29ff7098c14f4ff78642038a374c6e919753bce31785910b71361e1cb821d1b0d10062008ffa9a3725a42438944980310dc04f4bdf9fee33da09ec13d18012f665ef8bd8827b57ec68d4125824a41e40938eee824b04f40928ef29be3566438880a31be1400680085c10b864402800d0730b7e41fa7ffd10b21ee11446fa4ffba1f654fc68f4ff7a0e6395e1fe9076801b003430f4d178642395a676cb650c3d1f8e3f18d1719da088c81547e3a0d61f8c8074ff5881a250a7f8d19d0d4a37a42c7820099cf40146e3826b20b5339601080fc954346fc5504bd199ce33ac1f88ce495ab2b545e84fefa90e516a5f3c029004e00125efcbdf17cd22fe05581be8eeb22fc3ba4d1d87fa457268dc96b0a0e309a200c4011a3a0fe468d4401880254f21cec39d22c243a433d91569e2f3c5c690910b07fa43fa7f6ca3d085229527f3c1ed16b13f9607483bd2b4e525a5f3d1d517cd3f861238a9a9fbf2c641894fdba20241fc2e191149fb3085c1984f499e2e3d225f1c75d04852f665ec8be29fab) (q (ReplayFast.packedGroup 6 0x3dc00b85571a5218c457387f306164314b7a832f065607d4a4d8b11219507d62ab87f305ca2b9c185863121da13142648469248e435200bc15f01ee2e1417283471856005ca4d8c8903ea085467641f5970a005c0af80f71b52173a00bc15f05ca2e141a38c2b1c5607d4a1682170046077422284c5098e13243f98ef3010a0fb4195831f06221af4865933321aa621400b91130842236a00bc8e91b7a005c1cf8a8087db1b4cafc918b21a907d6172815f170a0d1c61580f72dea0c2c1f681f5027a444c46d8da1084310843f28dfe8843442426a41f582be2e14172834701ee5bd418583ed066e30ac0fa88e887db1fcc3198bf9098e402a0fac2e501ee51a426381f4868f03dc74d862716ca42ecba684c70d490c962c68f02855b0b940facd910d49057e330815f06f22a1a0afc66105ca07d434f845502be0ab41bf8639062e221c0e28b8515062b9c235838b02ba328c2d683098c720a3c03c8d42855b07d45c2863b02be2e1431882ad2c52621445242ad83ea1a7c5c282ad06122a0c330940508aa0e2c0e28ca32ffa297449d8f3512250c2615681f502be11540e284a107da057402c813d0bb23fe475c8f9b1a92059409588e4855b07d434f8661170a50140af8455038a0b947538347154622f48fa8059178e0c24984855302ba2a0c87d82ad08ba390c20b88e0855b43ec7fa415f82be2e1431d81f482bf11540fa866105ca057c1bf8829062e38545c287f30c66157444384ad07ba34020afc45503ea1a7c33084c102be10842568b85280a436419281e707ba0ab443643258982057c1c581f50d3e198422a8b85280a43640e283251656021471d850312e2240c4898929166a25d2281ca5d1fae303472d8fa501d227a2192c38b21b20c92210c15f098207d434f84910cc22e14a0290d90716140c4f584d714ba31442ee961d259d057e260845503ea1a7c33082e5094212945c294050842079c04291f5178e0cdc0af8c4109ab179c407415f82be071472184d513c910860fa869f0cc22e14a0284a1094a057c26081c5010a10848898c4122120e5c284442188aa021418a8337098207d434f8661170a501425084a502be071472184210bce2792210d05509aa27a452e42ad855a108246dca9f156113060fa84c118ce22f65c281f50d3e5c0a2d6ce4311c913060fa869f05ca13042ae8b852e0651a48fa8309178d130622a81f5094612945eb869f14da16d222ac1f50d3e236c0fa85210982130c45e81f50a42129425085250b5a1a7c17288df11ce115427e91f52dea0cdc474c4d51881239e33081f50d3e50145c248df91022e1246ec69f05ca085c5e348db96ee173222ac4551709236635f86bd0eae11a22d6d6c706fe07d42908b85098616b420f85248b5b1f0cbc644d795262fec5fe8a3d16de2cd459444d597e61b7c3de8b7f222e28820fac2e509ae1354af093f303ea629c5c2865b08d6345a0fac1f509aa0b94af0820105ca1354af086a50b2616b426b92ef03ea1984b63837f11b2573c1c582d71f7e1d5c6de89f72126179c55e8ab9223a2ad246cc2e525b627ba26ac5ad09ae4bbc0fa82e50d4a198426a919d0402629c1bf8639110e2e1423588d914524a3468048d98b32195c79b802489ab135c2d681f50cc25b1c35f837f09aa5f141c588d90f86229485c48d985ca1a940fa84d72d8e0dfc2d686bf09aa5f14330838b21723c148e481c51f7e0b54ab781150176328c72188eb11b6236447388df11d22cd446e4fbf871607143f18ccb13ee3e947dc82671f7d42e62ef82d72127415485c90e92126099c10c89f6a19757e474ac2d51a85135e0fa82e50cc23a548ce84d704020dfc5c28633110e3fde7a1810da1b604327d8c657219e4c7226bce95233a16b40fa82e50cc2432c26b84d506124a341ec86bb0402108c443c757110d3a56b6382e503ea16b435f84d51e862e2620d810c92fb1b7c46f45ad8b5a1482443d1b5053d16b6172888703ba25f426c86bf23c60c7c2d6497d910e07740fa82e50996085c93d897d13df585c18a488793de136435d86bf1712221a68bc6cf1e6e33b68cf8576971314943308b1b2caa0a7a58dc757083d288e19a92730da5286e2cc8657219a4c72443c9ef09b21aec44381f52c265a241729121145127be443919d03ea132c4becb890401221e29296c70d7a1afc1bf84d923fe0f3c44385d313de196c16b4887ad8e0dfc35f84d9010a0b9494683b70d7a07140fa86a512fa47244f782d719da55bc1ce88872b810e7652e85e7073927be3478b8492fb3fdc16b8657268916b696d86d0873b1b7c51189ef12fa286c50f8e95144d07d617286a52c32164410b82e50d4a16b40fa85af055a108488842ad8836016201ac1c505ee332c72d8fa51f6200d47dc41f5ad8e0b9435285ad03ea163441496190cc20ab41ce918b155f02fcbc6439d8b5a108c1afc41725790ab61c582d7055a1f8c3ab918b1b7a026c334839d155d0ab61c581c506be332c2f38ff883eb135c26a85af0d7e5b1a01ac2ad006a07d22d6c2e50d4a148429283d3163616b4b2b8b848cc319841bf9129238e0e4468b93570da5345e172866122520e44c538d17066a446c74151298cc20b941bf831703aa098c33082e506fe0c5c13d8ff78e122e1279bc6d102ba3fda330c2e522520de47418391238e5e6419a95590b26) (ReplayFast.packedGroup 6 0xfa42908381062e03cc8798b88841337fc8868c6a83eb2d6452e41dd9d9226ea0afd61925d104fe09b8d4e806b36440d8401785ca005c01a83790722471c5438b8523e21b4ca168571125500d601a8b85177a005c01a813f03ba057c95a8035027e2e148f8831f073e4cb20eec035027e2e148f8831f05ca0e7c189415f85ca162c7c58f02827f00d4a7b8b84806b00d48fa813f006a057c1bf8b57042d057e09f8035285a005c172815f170a15d410b81df15c607745ab9711280a27bc18a86bd0d7e59a418f86d309d607d43498e35248e108a0afc03502be5c9c10b415f827e00d400b815f15c6085a0afd42d05ca5f1418b83150d3e129c25484ab0d7a0c7c7a38b9d045904fe01a801705ca52640ef8216806b005c1728035170a15d409f830f061a0cb419881131fbe526424f8ff10fe618cc2668c6328221b34345413f806a04fc0af8921006a04fc00b8b850412358c29397032e7e03f2104c035027e33940af8017170a4f642ba8441041251a471c855c841304fc01a801705ca0c2c198811301f904fe0af8b85002e127c805813f06fe18cc78e8bf8827f005c0e2815f170a127c805857516e60b94a4c9527006a4f64184932d15ce04fcc42820906420c444b58fd3064a332452e43259472251c51a4209802e2e142ba82e5041204fcc42803501ee288c20b8423013104fe0af801705ca52641048b8506122b9c01a932d038a127c805857516e6549c9ec813f06420c444b58fd3064a176428a91930d9a1a32188c5e721dd04fe1728335002e2dcc5c286d10c7a041401a80f71446057c104830915ce02149968337038a127c80585752932549c072831112d637fc7e984d7064a17645958423008e04fc3948811215e10a461c432594723f047da82191f4d0c462f3808b17e50c26104815f170a005c24f8b730aea0b94a4c9527006a1afc185978d310a49a43cc830909a60edc10d839c8613133c1884209802e00d407b82e51b2252620afd81b170900d600b82e502be00d41bf8829062e07dc5c287f3064a3c4c104971120da0d1a104c3250aea15749ca8209251a0c242304325974e5494104c02504120e3201ac15f002e0b945c2803503ce0cbc1f683252d12606c5148491098e312425683f313d6516c40092cf0fb212ec4de8ffd08a9131e2f390e7098d130658e90f906690cbe5c2803503ce005c0af82e509fa0c94b44981b1452129c27586cf0c7a13042638c4913d62d1c6328c39048e0cbc54544c78dbe1f54ad88585137111561978aa8864b00d400b8b8505ca18bc19297110ae22dec5d28346864b0c9400b4035802e2e142ba815f2d8e1af4a9c803508aa07d489288a5013e02ec34943f39ffa26220fac0170baa097c2608b5303ea26248738ffd189107d61f98c4913d607d4489893b12060b0c4d64455802e5b1ca9c86bd170a15d422a98190d2649a4bc6445589fa057c01a80172d8e54e45c285d508aa13062f38c49095b3edc52e445587e6312487e84d687e71ef4ad886df150228842c281ed137100d600b8b852d8e54e40ae831502be167c25681c507e6358c5518035133a195c1c7876b0642016422d8ca31c8611544774035802e5b1ca9c857504be1a4c9239269006911566b1899d0cae0e3c3b5832100b2116c6518e4312f90fceb6386bd002e54e45c285d519ae057c85584ad08aa13044b581f593d607147e98e5b1f723fa41f981f501d2091c4c64455ae4e115455144c1802e5b1ca9c84ad02ba07140428efa895b005cb6395390d7a2e140af97270a4e1156b818209192616ea197ca7d15360cbc48943edaa7215c427a8eff23c50d1e2b8983513960564c2443259d8608246984201a3fe236201ac7e30069057e00b82e529322dcc0af820904010ab602c8bea8403005c172949906fe0c5c0ec82ad0402365c46042ad85ca0dfc18b8829093e2dcca4c93bb251a28a40ae905d1be50806414851500b2596c5f5415f802e2dcc172949902be057482e82ad03b23b0c10042ad893e0b9418a96c70d7e4edc511832109f61b349a2415f802e2dcc172949902be07641568200862314545f542ad802e0b94a4c815d20ba375a0afc2d7002e07145b982e5062a5b1c35f90c9276e4e4c51180590642359c67a86cd1996057c2ef86e92c6e23fa0afc017093e2dcc86482ac802f057c00b82e51d0632241c88379238e5e6419a821501a6009200bc15f05ca2e1400b830f061a0c4407e8f031fbe035c76a92e9177a43b2188c30d061e0b9407b8ae72dea0d1c8fa81d31856526c6448cec802f2e140af82e5002e2b8c192821723e20c7c188839f8d7a51ca192c15f002e2e14192865b0b9e164c90e93d9073e615c1f6439f82be0b94ac883310616173ca4d839f2bf21154235c553261111562c9977f08431aeca39439f8a420b548c58fbe864b005c0af8b8505ca0e7c210846b064a606c5d44325873e2e140af801708420dfc3f9852115c6358c1928059273601e4b10911088431fcc2ae92e507da318c38443ed8c660dfc7998bf8873f057c00b8b85073e0fb46b18f0512410fb61c5852100b2105c51897210bce2f3a1cfc2e502be005c571825b170a0e7c210940507da1a7c1858bda884324840af43eda1763ec49e8439f970a18bc00b82e50a4216ec99d93cb236a108a197d755131907d659484291679005e5c2815f05ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18762a88fac87db165c1f64287850e005a1d8c69f0761175607a8cb08b9f02cc8bf45ad85ea2502297c6270a5d148e0b187588a170bbc6f04505859a45b421f450183de29d226ac0ed2a6d108668383e4881b07bc6b0438f8a0a140428541cd839a589443f434786fa2a1a0e6c4c7039907ce6b88edc839b1abc5c2840d039a56741c186372c5220920e6c6af170a56740e6840d021a179cac481f309fa18bcb14809f2d6e4f2a0f9c2d1071d073643f83472b3a103408686af08424c6c551931b2e4e09942cf82170a4e01641a78d1f2d8a135481a90790056098c0e690a503e61d348fe44218c5e10342918421095a16e2210c5230b5a13f421095fa8b5b1abc086834f079a179c6718e8b093e057c2d1c11321d9148e1a3840d05a204342f386af15460e3e35786df2b1e2fcc5108b91161e07ac35391e4868f1034ace838f10fe163431483470cae267430e86cf07225c040208f112f5d142678686b289eb0bb470f837089af02a4375440d881a131e0868ed2881b21fc20684f5098e3684afd440d8d5e2e1429184f52b3a131c08685e70d5e36842848525278210349e984d701f5148eace84c70d5e0e3c2c683cd19c61a9474c8bd51822096412a8511a1762e1227ac6af170a13d426386af1b425ff428892bc89eb1abc5c284c72b3a13d408685e70a061426b2786af0dbe5ff4ad8958f2b7e2e445c380e70d4e161c21488370d662c3c419839110223af2281cb730ae2548227ac38f1d9a057a26bc55102ae3eb226ac37b07221d3c54344c989261b92263c10d0d5e0cf408685e721ce1abcac795bf05f64b3a256c69f12aa5f5a22ac69f2af1108624f973d02bd103678f93c127a60eac43c43f3861e26ea1f6c2ef24fd0e7eb579606873b01640614395878e35ea1c0c3831f850de61e9962685f703b4a2382fb0d650d2e31b951e869302fc15143478cae53b218bc63705450c3eaf1887885970aa41cc82ca860719bc631868c84c3098c5fc4209925653320f2c3810d42163c2c88f28832350b4b0d41538d5e005c1a481531459057e1e68fd482a71abc00b8349069504363578034808706bc42a40358d8a005e17280170702010c01a8391238e2a1c0a8810d04a635ec6d48ea317864a3429097fb21aa41348c595f92b4904361c8951905a100d600b8b4f006a010c5de8b84806b010c00b810d02a600d45c2815f0322266495a85ce83230e042aa949b03361504974415fa3e20e04172933d062e0c7c4cc85ce806b0b94b0c858b006a319c93f8e072bb50436021801705ca0434b078b850cb6057c4cc87c11529057e021810d02be2e1400b83810842305a0afc043002e0e0417280f30956057cb63410d8086005c5c2949b0cb657e486581c90d763244aed8161004202046af4043802e0e0417281e504c204341c88a87285a0cb4168830d008609ec3478308821b005c5a7826103ca005c1728b8523ea0434079830d2dea15d410481f70fe6098c0c88c632fbd0826086801701f20b941818f4303ca47d418680f32dea0cc4072826125d21244276820908361762104d0eb04110c0e0f2810d002e03cc187410d802e07941308b8507020c0c1a3801f1d5a3074131931b0c66221c95d810c868f0c0c00b81e504c22e141c082e5068e1aec2ac837903ee098c4438ff70aea318c60c809e86f3005c1a385590aaa1aec18181e504c22e14b4483dd06f2595c88743798eae463409a43478606005c0f28261170a0e0417287f3182e5a249208a2907ba3c3c253810c8607005c0f28261170a0e0418181fd28d218bc2aa8b53068e0de4b5f81130b5e41740a1818302f20e548da93ca872b160431786870c7a0e541ce811d17e90e764ab89611292599c4bb43958bce1ba4bfe437985ca005c0f28b850c5e0c0c1ca8347070251a42aa81fd27ce432c3698321071614843178423237a4ee4206900e868f07945c2801703f60c0c1728d971e5e3b0c291805922210c463ba841f01310c3e18681fb03fa0b9476188dd1fe1098600b838105ca09841c88a871d0609645d38d7a84c3079400b8b8514322d8c32b85550d9e1c24a0b8a3283cb005c1c082e5062e07948e38a871d0605fc0b9817b04c20b443f982e5002e0e0418b81e5238e05cc0bf817b150e3a0c1308309872208b2130c38104b22e9c71941e5802e0e04172831707d207941848b85220a1fcc319826105a61554131900b164e0c2e2ba809e8613005c1c081e51666005c1c082e5062e03cc0f28b6506f218b41848ba7071a09545aa8b9c83cb005c1c082e5062e03941f48311170a28641ce83471e86079434f97c5061e155477c830a861f2ec4187898917ea29742d195b1187229a46ff430f861e2cac9678c391bfe2fd488696770852297410f9086861f583410441e5802e2e1450c82e507d20d1c7a181e52e220c3a0f2c2e50d4a12445c2839d068e005c1f48a190622097c1c0831701ca082417286a5002e28641f48f43267a1764184838d03ca0c7c36984eb08350e765c2801714320e04172831701ca0fa41bc839d0b02179c87387bd259e1b7c4518b68873b0b943528491002e2e1450c831106f20e0418b80e507d2179c3de86df1fa231aa1bccb85068f005c197c38105ca0c5c0798d912e050c963778a2a8623005c5c28a1916c6155485d430f802e0b941f4830b8a422e22184c01705ca) (ReplayFast.packedGroup 6 0x24fe9f4902691e727c4a4588f2922b24fc4c8891515a524fe5e289bf01ce24fa5e4c5432ef90e9e1d3844f1aaa56ac0374bc789860f6a537ca6f120f241c7314bb580c24c5229dc53b176a100c1fd8cd4976b3f7420a8cd2956b55b463d464b8c9610b2532c5290af1298e46e8a768bd7298c53285eb207229da532ca650bd62ad25d9d54325652d2e5a581cc976347749284ba98ab241625d3c4970ac64ce25cfd28f0cd1265e123899724a12e6e1618a60963b20cc0f3945c83230bb40c884f494c307acb7149b187221b420c3c1870709014e31794ad00a6111421f87c181361f02029c05327951b561f08b9a8a8b07e4012453d97ce013229dd04519b5014e29d80530a8a14f49a289cb1712545229ec0530a7a51a229dc62f2b590e8635089b080a718bc36a85b50daa5454317853b0d7e0e849c68549278a1a8c25781370d0654b458e80530426108a36ac62f295a1a7c2c6962f217914eeaea848318c6575431794ad1ada14ec6f48a6125a914de6b581148743150c0208537074218bca348687139654541d58a610da90dde65c83768dab0a3424086d50afa32dc9124b9d870a32dc1bb4689a82e1a225cdcb9b173a34ec1128cfa973b08f4111908a9737435c688822b20c92e26352919d1703037c6b84b7f815601425bdd08316f608f4115906296f7343c1128cf88dab18bcc0c862f295a1104b1784830da90a26317828896ef5f1418d927a96e70a9c10c953a96df03445b1d28d1bd10c5618a80fe96b31b44346922696af1afc35d957305452d56317965692cb25945c84b53a58a431a5a7cebf172919fe33f8a5a9667063c0c088108cb3376cbeb411183aa2ccc0889565241a163412e4111822255921cad48b126904465998b3d263e075432c8395282e04443464659967a2ccc31781d5263e0f1c9f286870cb21a3c79c8c8703262a540ff4b3d85a25372599d5650c5e1b9c8dd82d104a216349dc95b69657091cb8d93b5274d0e6e31a935486b30e6c1ac4b2983e24c5a588c45123020a72585c0a718052b8e05682a71ea920ee236844b10752afe1f88ef4957b0da49fa4a9f8e3a1e94272847b19ba545a54dc02d009a4d7c0558fae95171b6c5be4a7f92da293636d893285230a4416b4a1d94d227cc50e82c7149929a65348a7f170129e64a9819c94eb02647c74a6da95610fa534c2c9173d249666686e91932249411e8225022e32b208ec943023a2eca51cce5919aa046476d4a35938228ce0db8b5a945b578c07d8ce3179128ae17891cc943f41cc23d907a943707ec5048d3087db094c1f6446388c63d3c2318d951c812866671838c94131a7c2d1c58f0b4508d62f3823493c74f2401249c39382270c4f145a399c6168c01249fb8c6e16440fc85b893df0e4436245f38be61a924f5c4351e952046178881093d3358c9068f0925aa1a7c9f89352937b5894bc394da93731b9c869411184be185c0888d0c935b12849d149a399c63b22135c26b213126660db89d686e30bb45cd83709313156c961497d842e2c9cbe249778796338a4bac057043525c62ef832505ae255e333895692c339b401a893a92af1904878491786f6471a3e0c6270f8123e63c3863d28de4bca46eca9b01da26321a2ccef230a40ba19fc21511b90cee19d8345067e0ce44984345959a0d1448b433b91f2287c19d8a0292ab1b0c9134949a7b62e62061c0790185251e3708b748a03251c28089fa928f07b40f88a0890333a8440c81ed14e125068fa96f4927724ec4a08345067224624a0cacf067e24ca49dc8fb140a0cec510492b8db62882494c2e52679241e002948504da39ea41bc83711e607bc48349218db2297a489d5911bf523fe0a2924e91df0bc4b9d48eb9506472408a48e9abc635ba473d4ab0889238607a8b6a8fab14543ea48df81f626ea46ec69f0d462f1a46dd79910a923663708ace861321e418448bda07a41041fe8bd090ab154442a48b1a182316a44bd42b17f121e61768391112d117e2ab845e90db1ac485d48558942300218ac2e5267e0c5241bc1f12ce120a61c88e3c902312ac639480fa93e11a22fcc6390aea17e23f2c3912b2d1f8e351838c8fab34ac6c147c19b3e1a1a3ccc07b0706156cb9493de8ed705441ba4759894215ccba3474fa49605823a6d2ed1bd11cf697597a31ae11bce12298128cc30bcc3304153839a054c3de44d5825a0e121aec5632cc9054e36b835d0d5e054c19e44bd877e12f21aed64f0d5e00d42f381cd0d5e1354176959d07221bcc36f95a50da212143a6958f170a56fc8f8835d0aee205c789815b11a10d762a884a11d3215c48bc977f1502050c0358ee703e220ccb3a85090e7a13f41ae81708e9b0e44357899d17090b3e1c882ed2b2a1d3416793ba8e9b0e44176849f2b2a1afc70b46f389aa56741c885e7039a1abc36f95a50abe21fc8f8899d259e56c486c86f30ae22e1a26ac6df2ad613542f39291161e0b84b1a947689ab1b7c26a45118b26364a26ac6af1442135436e958f03de567458782e1249a35843bd87870a2222c45d14511977a2e4226aca210bce1abc26a8b0f2b1e07bc9268d650f020edc3ff85a50d22479427e93d30a221b1226ac5e714421abcac781ef09aa3f446b244d596160efc55f8a7909aa268a377c6af2b3a1bae00b958e8dcb286ca0246a781d62ed2330c59b2401)) (q (ReplayFast.packedGroup 6 0x1bf400483e5103f13742718c008dfb02dc6e380bd1f5621ec73980a100de1bf40b181670a521eee6828f648c9702f47d580b71b8e307483b80a108a200cc7a987c90f8e1ea43d087032ece0f04b4d806f1dde12cc7398163163115b60079077014241cc01f846f0c96371c2b680bf017a41847d587bb20e21144019881f20de41f43408abf0f921f1c3d487b30e06528c14e86fd09ba40042949312903f02f47d580bf20c2017460e907701420aa40d18651250d1eee8ff856c8f63009c050922f00dd194e26e94a285034184802828124be231a2b6c09b001e41cc32582331f56321c8308cf71b8e30742b6800f0c96026c83982331f56321c83087c920ee41cc2378c1d18b508ce6e38cf720ee11bc60e80a1036608cc32387470f92194c838848926de112422687779eca1d9ebde90748dfb028443d806f115e3102329c46f08a21222325c00f183a02dc05d80b919ee4184323864b298e41f2325d077001e41cc05b8cf701723eac32680bb20c2026c37a86fd0f621ddc325907d134220d4837857d0d861b3483f90010ca5193626e84ef10463bba325c0bb20c2194483b46479f562ff467b442b816e33dc83980bb20c241dc2378c1d20fa4dac37f87cf30c10aee60e9077014241f4644868127ed093e60e881b0ada1c12007d07720f611c460e9073001e371c2158fab017a030467b9061004e00f483a844d0dce135c15d8f76807b02f467b80270182418401e907708e23074050824f09123ddc3e388c50e06206c13282691819093e0609061017a33dc02e803f20ee11c460e80a101361124228847d139641c482d83ab27f60a942208603049e48ec3b3870f295e06ac7778f6501b214da127c269054a00fc12781cb1ae215b458581ab035e3d9406c8eee8adb1be4644442b80ba00fc83b8471183a02840d2842b0b9e48e41198cf7017e1944830442b807a41dc2388c1d062a33dc05f906105520a94837905b18d61f243e387a90f661c0c2b6907507521134bb28d55085613947b285291dde0dac8fd456da0ee028430c847d118e40140ea91b90fee09941b58c9100e511f6224845111660eac8384315834a41dc2388c1d0142026c11987c90fde12242478449089a114483a907127f614a446a4233804e011c0d98c1d20ee1ea437c94273196428409590791ce60344ac884dd09da528c47690710746133c6f48314807b00fc83b8471183a028483f823320c2030405f8fab19ee15b483a83a9089a122401e87c90f8e11f43d9864a8adb41fc1199061017e33dc0608fab007e307483b87bb0c8e20e43e487c50df211f43f594270c9a15b4850812b09ba2fe2323c23320c203047d581a5017e33dc83b8471183a028404d86450c8e2c44838847d0f921fbc244856b089214a49fd447d983a1ea437c847d29f2509c26e8eef02562fe23ddcfab20fe017483b8c1d0b9e08e6339907c8467017401f907708e23074050809b05720aac33d80b50b9e1f243e387c51f561be4381870d0466485c05e8281035e41bc7b28cf70dce3bbc013907501b22fec22484512f3241c45d0919d1ae1003e839803f20f6307483b80bb017241847d5800f20ea018c11c907f055619ec2e74239a0ea0ea405c8fab0176418405b8cf7007e41dc83d8471183a028431e87bb20e208e4224807708ba122401e87c705520a943d9906f20b65ce49a48f648f7711c4016883b08963ddc3e487c7007a1eec11787a10f660a941e18c65295108e683a806301723eac05d9061007e41dc60e823920b60a942e786518d0241f211cd0750176418405b8cf7183a41dc11c8281050a075404291b92aca044483e89a11e961a0451b83c71e490a0667b88c50502401211cc3a920ee11c460e80a101361bd437f87a50f9e4a241f2848f0b7a137427286710cd23bbc30b8a82801f02e47d581a50176418401f907708e23074050800f0dea1bfc37c87a50f9e300c11c8489016a416c1d18449116641fa007c0bb20c241dc2388c1d001e316a11ccc1d20ee02ec83080b520fe11c405084890892272c247867101723eac0d280b719ee026c40f85bd2b020a8482d86c329921fc42b585290471003e05c8fab016e33dc01f907708e2307405087c90f8a1ea4328801b18e6485c00790a11eca0f94651c4dd2f31194605d906101360aac152907f20b6186432894ab0881194605d9061054a416c155907f016e33dc83b807908b64cac83888c50ca132460b38f6499133dc4a104c7b983a41dc0508489089a371c05d8c5b20c131ce01c87c90f8a1be400d8003009931ae60e8c5b20ed319e3e78c5bb0c241f2373ccf7004e00e4830805d20ee11c460e80a1089a135c2448f7704ca09a43e288c520b6485c11986e71eca0dac8374411882241f2620ce731857304483a4c1d87de01645ef4c1182c6059c7b280d32a953036995905a980356447774bfda14204ac2778bf897f701c4037826902c6506482d4bf9ab2239ca5f5cf6530da3bba5cfc4ef1ddd25063e28743015a06fc1648dc0867f4b1c926413f869a0b94494813f16d6129c4a04137826e5224012413f869a0b946d2813f1e420cfa56ed01f05a1280631a948d0b1625dc35281b10e2a52fa4bfcadd173e33d247bc97f1402039c47b4bdb9cde329c10e8e7892d32d3c4b44bc5a9a604da569cce3065927c60ab8dac937f16a44c8c7d91f91) (q (ReplayFast.packedGroup 6 0x371c00786a3006200bc8028e7301aa4fc2119c1251f56000c00786a102462a0c77740b1824a3eac0078047049e15b477781a1016241e435c81330df61bfc3a487cf19d2058c32690750c96371c05d823308b626840eb81531205192e0b5864a8c9b41dc2368c7a8467003c60e809b1ae252ec06a80df0a5239cc6b48f64816304947d5856d1dde0684023824f0072003c83b80a120e611bc11980bb20c2193437c8c0320b60784058806300be41d45c08f648163011c0928fab20e608cc05d9061007215b477781a120ee11bc127864d0df2000c058906f02624b4c83f464d808e04ca058c047024a3eac83982330176418483b846f049e00e405886f5026515b6001800f0503036c08a424f824a000c00786a115064282092c003001e1a8405e8cf7049e41c41408a831dde049408c8e73099e15fa140c24f20e2026c643906118c2371c05e8cf7001e1a8c60e9077284e1bd43b182810892113483a83ab179258bc7b28603084220b40b48e7301aa00946f481e1200a4fb482d4421801e09941368269200a416c0eb8cb904b50a0660e94270dee1c0c013800f0d460284a1a88c700de0994134808f200a058c82d8f6503ae4ba412d816919720f3417391cb1ce5093e04d8c8720c231846e380bd19ee003c3518c1d20ee028422882811eca093c447943502d209941368e73200a03546f492e90746167ca89424f813631846e380bd19ee321c8308003001e1a843518a831dde046473995f901aa093c132826d04d2401482d81d71bd246cc12d8fe11679093e83b8451049d0a0604d8c611b8e41dc2288c8720c202f467b8003011e206c380879b2bf222ec0d6c5290841023e00786a10d46099413481ac800741dc26e808f20e2000c1408cf726be1bd4289c7a5294641ca210c88320e9000e0018281a0e6023c83880b71b8e00cc83b845109ba528c3d387b30e061bf2001c08f20e2003c83b907308de0a042779079064e4e8483780031b8d0a0626e808f20e241dc67b907329461e9c381809b214231846e384510f61023e83b8019011d06b63db905a826733dc60e942716fe371c05d89a0812f179c289408f89ba003c83b808f012e41e427790731dde04cc8ff8cf71b6a468c9b48f6506d22af42b88392826747fc0078cf7023239cc06a84cf05ca03fa04bc08f09fa003c35184f7064e003a047c4dd001e1a843518c1d20ee026c83780031b8e025c7d580bd190e33dc83082a9011e41e40d681a91eca41cc09994270dea1e944769765074641d45e48b8908920a02099c1331ce60bb49a741ad99ee009c830805d183a02847b88710811f41bc04d80971f56321c83082a90006371c05e8cf7004e00e402e84dd001e307405084ef20e63bbc0d6808f0e2e1c4408c87af118a39ccbb281d701aa35c483a4097812e41ba15dd1ff20f1025e04b8cf7017e418415480031b8e017426e800f183a41dc8398ce3007e0e8c21040978346000c6e3805d09ba003c60e9077014200e401380b520f204e4c6586f50df61c743868749055e4dbc674941d1eca058c777836d26b1000e60e9077014202dc05d80b919ee41847d58399034602d483c8e0d012e000c43d40b58c9a41ca04bc139252a632a007d077001e00662379072801f0aec6e3856d20f2025c67b80b91f5604e483b80bb20c2003c3289010801f006426e873920e20aec6e380b91f56025c67b800f20ee00a40158e73200a41cc4118eef09e22dba00cc73920e215b483c809719ee0aec6e380b91f5604e483b80bb20c200e40078c1d014241cc237801920fe0aac33d80b519fa40443e28eef000600a4015870d1ce640140cf80d11eca4a346f48541028d006683b907308de0aec6e3856d20f2025c67b80b91f5604e405d9061001e307400c98cb16fe000c43d876720dd21ee09c8039034602c44a040198576371c2b69079012e33dc05c8fab027202ec830800f01421bec3a48767003241ba3b3c09b26411ce615d84738856371a15dc56d20f241dc15d907108e64e848394473857641c4239809b0e723eac6439061012e33dc2b69079183a41dca1394350dea1bfc132826d04d21e6c3e7900520b649848dc907f0c061864a549074857711cc04d87391f56321c830809719ee15b483c8c1d20ee1d9ca1394350dfe099413682690f9e401482d9261237241fc30c82bb106b11b483a476788e6026c00787391f56321c04b8cf70ada41e483b8125026639ccac880d109e24a346f4828120e511ce04d800f0e723eac6439061012e33dc013856d20f241dc224844d08a241d483883ab2f1e5edc41a907f08e619ec808809719ee15b483c8125026639cc3b380d116c920d6224800f20ee113483a804115c11d9e06885368e73025c67b80270ada41e40078c1d20ee632c09c86f70df61bfc38187490f9e4dbc7b2873920e220d4224844d0ecd20d660e9077014221ec03784891ce611b46154739812e33dc2b69079004e3074c6586ff0f9e1bdc3819077001e1144454883b10f63102325cc111ce5025e83980b71b8e017405e8fab017e41842b69079001e41dc050864b20e220d4224844d20ea0eac020978f2f6e2f242948f6502ce067c04b814b018a2daa04bc46f007e1ce439a872f0f9e025c3a194d5058206f241ad07708de02f47d580b71b8e15b483c800f183a3d4c3e487c70f521ecc381887b1ce6) (ReplayFast.packedGroup 6 0xc48389765089e543a038c4dd20e601c48ce8ec31b2e4ba4838947d04ca3bdc986403daf3213b406894ab1bd200f4038d33d2342056201ed79909ba0344003d1f7006241c498687a70e0622a483b4003808e06cc09c90790c8e41ec0d2812b1ce6428406880ab0072000435180031b8e009c19382ed05de0b9483791f720e200c48398a1f000e3d948fd93592f325aac0b1856f09ba00f46f4907719ce4a2a003c02720f606940558167074e001c83a400f8f524c32003c14320de009c83d8039001e00f482d82af000d00f602e825b0fee099483f806d056e1d42018c0d123ee51ea007cf6520de41ec0079071099e03fc18382e705d640141d183ab049a0f9483a905b0f4e14aca8687b30c0610ba007cf6520de009c02e907b007200041d3930d20ea1e9c3d4870330fe48e4036905b05520adc132906120fe09f416c4003808e06cc09c90790c8e41ec0d2812b1ce602ac01c8002800f0d5402f856106aa017c0a682110e6a1592001c6a10c8e42840688a83064e0bb417782e515a6137483794a501f603fc1d19073143e3d9426785d500be51f41f287a930fe48e482d82b70fee41fa000c00f007a3eac0008dc7016e33dc0038163000604ac73982e51459000e0008dc7016e33dc01c80bb20c2000c83d803d1f56069483b803108e2003c60e80a100e6416c0388265050a23145bf82cb0dea1bec37f906f0e921f3c55e81bf10723d94160921680e700e40d2847100c20a94a648c030b9e1d2437c81bf05922dfa038c0011b8e02dc67b803901764184001907b007a3eac0d2907708e2003c35086a30142078412d87b706ce3d94837805f07324842003c0011b8e02ec830800320f641dc2388c1d000e319c3a540078002371c00380bb20c2000c83d803d1f5641dc0078f5107320c9c8374001800641ec01e8fab20ee11c460e80a100ba01c424487c70f8a1f2c3818749011e3d440378001004e006c67b91b520c20af4039408f811e39cc01e8fab0062058c0b387ba80e341dc228807120e1023e83b800320f600f47d58471183a0284017816b024a41c403895f300dd01c601890770136112422693fb20e900f6001907b001e026c63080c11b8e41840488e73007a1ccc038826504d2023c82d8f650356078412d816901924b62038c03d0e0a026c6308dc7017a33dc013803120ee02849a5866300e241c483a844927f500f60488e73013631846e380bd19ee000c83d800f183a1ea437c942702323bbc06d811509ba41ccbb2803c812302f40608031000641ec9ff8f6503562684007809103ae026c6308dc700ba02f467b80270182418483b800320f611c460e94211be21bdc15482ab054a1c0c837907f20b63e041b3825b0c32099433190748123026c6308dc700ba02f467b80270182418483b800320f611c460e80a1118a4014a108df104da1bdc15582a50e0641fc82d866300e211f483a4031801e14a401880911eca02c46e381691ce6000c9c681630d423c0a058c003001e1a8c29480910a92154c35f86bb271a153c7b2803102c602e47d581651ce603540428101060e0b9c17582e9087a0982048c03102c6003c06f82ed02b100c60588fab018202f40188dc7000641ec09180910dce41cc01ec03d20e9048e0509077183a000c83d84710062371c0588fab017a33dc06090610246003c2b484dd02660a047774123804e1fbc3f687f10df21c0c3e5942100da0b1424740b18062371c83b800320f611c40078c1d014206cc0d280b120de0c9c777812520e204cc2b487f50e9606ec8508123057504ce001884a824b1144af988a88163000c83d90770062371c0588f510732418405f8cf7062a41ca058c00320f6069483b805d08e2307405087430e961fac3e7856b1072122436186cb0ce2113483f974120ea1864157870d007e41ca018d077000641ec238800f014202dc05d80b919ee41847d58039034a001c193906f07320aa47a887430fd6485c2b48ca31ec9001e05c8fab016e028477790a11ae61d1c37c81328007003c60e9077000604947d5856d000e41c40de8cf7049e2a6c01686f50dee1cbc38180311eca056c454889f0162371a0adc2331b8e001c21590708063001c8388c1d024a06f41278cf715361bd43cd8031001e41dc06f815b2a9606b2119c00720e2307409281bd049e33dc54d86f50f3600c47d5800f20ee059c3258f6520ea037c0ad8529110506f601881251f56003c05b8dc7037a059c0b58f651ce62d9c73841bd800e41c483b80b71b8e114405f90610062003c00181251f5615b460e88a90e021c2c39787cf255a41fc0de83272b364c4c77788d71ec906f6001839e816302ec83083992bf241bc29483270296033c777403182c6001c8389077006233dc127888f08e500c60b1800720e2003c0928fab0ada307483b80a1017e02dc8308dc708a222a4383870b0e921f3c956907f156a41bc1cc81bc800f02c467b82bb016233dc05b8dc7017e418400781251f5615b460e9077014200c40b181670c963d9483a808f1ce211b426b835106da0004003925d20b500c611980b119ee02dc6e3800f024a3eac2b690772f361d2c3e7842100620eac8399075089a3d4a210d077046604947d5800f0ada5e6c3a28703016233dc05b8dc7017e41840508f5b00de108422683ab20e915b60d181a120de0c9c7774031816e)))) (q (q (ReplayFast.packedGroup 6 0x2a4037870b0f9e11b424440ef88260062016c0ef19ee2f7c0609077005a00f2077d1ff007b41dc838814720ee41c445487050e361ea400180091ce600bc01e84b5024603bc83988a90e0a1e843d4870108a2017401f8073074a528c14e83c30dc61ab40f485d705c64812091c0091ce6031c0648eef1eca5e643299072807b22a4382871b015200bc01e801301e1013e09180091ce600bc83b907308de41e4338800300024044027407388de01ca091d0730ce241dc0048e73005e11bc091907100e711441f880728247048c0009186824719c483b80091ce600bc0018cf7111e41c45ef942700321bfc224844d0f9e41d40d5812320f622ecbdb8f650a52059a091c8390181024667b90050006418446293308087024422d800100fe0024a91800108b60eac1ee907700fe02046a6812320f611c4021814f08ce53b49369588808741ec26e80091ce6000c2948c2d0086364429b8eee8247000422d83ab00fe5edc6d8962e8123000422d8081025a000c04893c70e7a132ca348122812341cc22d800100fe02041d584dd001239cc00183ef0832145467b907720fa0f7401480af08de4f240268d710dea03143d281b301223bbc2778c2c83571374001800103560fbc20c907319ee41dc83e942708de1bd43d283e507d6004c80081b309064c6477741aba0ee06ac0038cf6837b0024739816b005906ae0d58001037a120c04f41bda0e611bc26e8003001239cc01780a9009a1bd43d283eb200241f20d9c0031b6a468c0d6c0012a2e04ca0d5d07307f20aec5ef4167801239cc0b480c90dea1cbc0a5800102b706ac099c75320f5042ea049639038d04169af927d107502d611c907e8163112422d8835091100b60518003284e06b437d907b0e9220ba00cd42701464c9a004c0b120f6056c8389077005a02d47778019001102d60688b192b2203fc172892909e22d8a004c0b520f24bfc004800120e604140d381c11ec9041605a907920ee04cc1f78003234e041437a800f1f7633da004c0b520f241dc09983ef000600047d58009255e41cc83e8eef09c611bc0d081050f8a5354c3086712ae64182082c7a50e3a0f94009810a801341dc7d580b120f6056c83880b520f204cc1f78cf7020a00240b38dc6801302cc001800100fa01fc224845b20ea11b424487c90f8e1be43d998cb2f8e0024802842d050a2f94a3c410599ee41dc7d580b120f6056c838813307de058c0d681051b8d06b60598003004e509c37b86fb0e061d24037940326de11243bb410582c633dc05a907920ee000c0bd8f65033e5e6c3a49073103e36d2058c0b520f241dc09983ef0006000423881b302c6041477792af19ee02bc0588fab034a5d8473a87470e961be43e794272f8e12246e3900508923ce44d04105816a41e427081050abe000c0d641b3816a41e42af802d00062c6477784e1035b13e44ad4167805a000c5b08c9111c901460d280b300061f243e58c730df21d24a1380512f8e22fc6e382bf200a266c830415b806202d41db8133008e1092098c001026205365f2907e81fb33dc00186f9284e01446e389a115ca086a05ad0770002053402780fd20e23eac059813307de000c9af86ff0f9e056c0b380b5158e41ea0b3c0010892114403f8dc6816b00b405a857e82b7000c07e907126be1bec3a48fab0166058c4478dc702f63d940cf81ba81fb3eac05981330006106467b907301fa058c0ad8eef01a249cc83d81a503761d246da84dd2b21056e0999073083233dc016815a81fb04cc839841919ee3eac01680fd01a23bbc0adc82309ba15fa0a6d07702660fbc000814d20e210640e1907719ee02bc839800302c606140b98dc71eca009ca1386f50dee1cbc381806f2806112483a83ab294e354c8fb808f018a3bbc0d38a9f02965eec83d414d829a463467b414d838a000c0b18185029904ce35b8132829b223c6e34133826600b42934133a0f200b435c8aa28247346c83b402da0fa00b400186b90bce25aa016d077096600042679071026611240278147000600b4091935e828f0fc48394133a0ee000c4a284cf20e200042288dc719e201fc7d5816302f63d94027819f0166000c97c935e824b000404f4123a0e61bdc3cf83c081b7149c2ac84da8007000c060cfab016300040e44091a0e65d941f59075139a4002047c0d123ed01ce0548d0900dd01c60b1918e809f462c67b403d88a21e8a001c003006333dc007c0012315001e0008056800700c402381b3027241e43238a1f20e6000c83d81a5025639cc85080d1015600e4000811509ba13b4b6680071b8e364401e800f01fe47dc28a907128fa00b498687af0dfe013c3a68974801f41cc99e919d29224ba41478d9720b64184838947d001e300a01ec12b1ce606cc02390a1027241e4068811501fa133c28a803d28fa28ca003c0d1022a5b342768f65143e41cc83d80ab004e059c00380711eca01cc99e400781a2045426e800680e746746f48d97076641c41d3907480e3034402380fd007b133c28a947d138100c602381b3027241e43238a1f000641ec0d2812b1ce6428406880ab00720004bcc832d09ba00f46e3805d0062058c9d694190a52027c82d96830ad20ac43f8907f0f96120c83b8bdf20ea1134244403d82f6051c04f94a100fd00c6bcc84ed09ba41cc0688047004e00f483a807123ee) (q (ReplayFast.packedGroup 6 0x1c839803f007a41c201fc00720e647fc72b8cf6800f000c0048e7320f6001c67b80290156013437f87cf0dea1be483990770122371c01f8eef0342024a01fd07b00b602446e39077008601445df9073002641d423a83a900060024739800719ee00a4055804d0dea1e941f386ad0dfe1f3c37c803f09fa018c0008093033e15b47b280d917ca41fc94685c5004a072c37180cb019a1f7424c4093802641d423a83a90f4a0f9c01f806300021c34098809f20c2121483f8bb50c8a416c049848a800f010c0034071a93e33da02dc01320ea41cc23a83a900860144838805b0f8e01c41f3803f00c641dc059844b2826025c387819f03422faa04bc6710b7a00247398037002641d4322907f090a19a433686030132167c3da407180a2010c009907520e60ea43d3805b801239cc01b801320ea41dc3cf87b30896220c1e185290b3e02642bc4051a0e6004c83a800900b639ca021d073002641d40048e7307de0144021805b89ba13bcbb280a31ddd01461f7801320ea41cc1d48475001239cc0018001083241dc67b907d016600a402686f50f4a0f9c5f29000808741c4009907520ee112c059907320fa010c55f87c90f8e1ea43d9829d1106400429495f080870004339814c8027004c6e38043012d004e00990728033186412f4013824a006483b801320e20fc423780431f5602cc22480091ce6000c240843120f6016c0d281bb0912058c0b287c51eca2a7c9d68eee8033010c7d58003000241dc0598019090241ec02d81a50376058c03f4019a0ee010c7d5801320e200640048e7300a201c426e84ef20e63bbc23783f1261a028e8d2975680e341cc0388cf72e6a559c0288043001222ec45685550aed01c683b846f002641c41d2803f00e201442af80431f5602cc0048e73006e109c001935f26c21bd43d2872f29461ab445d8f6500be03240cf81650e32052c96686e322d2125c1708589239d01460218fab20ee02cc0099071000641ec0d2805b037606fc0b1956719ee102402898c480b7000c00990710e8e1be402d40718026051c8384043a0ee010c839404f8a52111a021c003002641c40078cf726be1bfc3e786f50f4a1be40578039009e010c6e38001053a01c477797991eca017c0ad846f002641c40009239013e120c83f8bb50c8a0aac82d8abf20c2024e224941a80e3013c0388003002641c40078cf726be1bd438e81ac80e300240778e72809f004c8388003009e1bd402dd35f0061013e26e80130a2641c2021c05b0086019467b80a319ee1374009907100320024739800320e651f429e86f50f4a1c749868093143e5bf45cf4043801239cc038801320e2002473980032f323bbc06388bb20f641cc50f951709ca1c9c3d7930d007b0fd483e4013803200247398003007a371c0d5907320ee004c054816b02d23eac7b2918919ee2f7c29e86f52f323bbc54f88bb20f500f61d580091ce6000c000804308b601fc0b1803d19ee00a402783ef20ee02bc02686f7240e02d41ee84b301e203be06380c91dde5e647b240b58002116c03f8081279235c407794bb0aaa02d2077c04f07de41dc01e804320e633dc05780fd103a11bc83e800108b601fc240848320f630b483f90010ba60d0c3398be10c06193a05ac00108b6020403f83ab005a1102027c00108b601fc04083ab07ae229c9a0403d8002461c00cc03d1b8e013c83d9079001239cc000907309be006403f844908b641dc83894a30f3a5a6a00cc04f20f641e483984df143e002473980191eca032401e8dc70006058c08590710086116c7ab852920fa119c80085d312b9013e0008752805b0e0cb584019800204cc83b803d1b8e41e42138003003200b40ba8fab034a02cc0dd874b0f9e104441c804f024900b600c803d1b8e109c83b802d20f20024739956708b641c46d384b71391006601e8dc7084e41dc016907908e2058cab3844908b641c420280b5091200643e440b5a0ee058c213802d0166463c7d5402d99ee02bc016403d807a025e7d58091801239cc0b58012807b0024739803d00e33d940b48012807b109c02d803d20f6150c240801302c645bcbaf91a880b701c400940198f52006201eccf7014600b683c9075001239cc67b8029000641dc2098471009a404437a87a5009e00f4016404fa0ea120c05a403da0f241dc67b841308e2000c0048e730052013437f87cf091211249fd852919ee41e483b8413001239cc0018029009a1bd43f58471202241cc26f86d90acd00b68388019a81241ca009c009000641dc027803d0026025c67b801920c241f44d084150d024b744c28a3704ca09a49a6905b078e354c9354019812e2f7c04b802d04ca33dc01e804f20ee06f416d8faa8027013c00090050026099413682d920c1004e83b80a9001239cc017806d0e0a1ea483e805b0032004c001800100ae46341f78fab20e63d6c23783e7034a40045f2907a80b7013c048802d99ee000c5ef882c803300f483b80091ce600bc001802d20f2016c1d58411012e33dc00c942708921bdc90380f10966108c1eb409184ca000416c8090812f41cc016907900b6000404b84df0265025e83b907d012e1a048da9060812f41dc839846f005a41e420880a90006123c3e487df012d016e016907920ee0024739802f0006000483a844d01de33dc02d80091ce600bc83b9075089a) (ReplayFast.packedGroup 6 0x3c40778edf0fca575c1a740f1818e241431885532c4a53d40608431003a4cbcc0b974505da0e4436895e906ed032e06389050c62154ca34962529ea03049c18ef32d0210c400e932f013e5b4412e984c8193154c31880c72c4a53d4a1680c90196055c65540cb818e5684b1280c10aa651b41c880ee81930074c0b97c4818f154c31894f5019603c4064801d302e031c17697c524f61a1a063c6310aa653d406085950c62154c06580f1019253d400e8433265e605c21880c105a2031ca368391013e5a043478daf017e15f4085832109ee5844082410b92c23e8410d8cca820b0e5cadc403f906e00fa07ed79930da4d42078ce69193a27c2077c63108ca5b443bc40cd869e0cb2065c6310182032421a825d03c607842a980cb302e1a92065d4f5003903263189543018f0304318939900fa18c42a986c101765e32060c55306f64c2205acee107aa12b2058c09b2aa22f7416e40afae6a5caa055c39105da1dca054d2c10d6a13f457b8acf0086281457683bf2b461f5c9c780a90ffe2bec4e2942f15f22ef42ca40a9a71e1b84c0d8afc81470f6428d83dc812f4a4c04f40938d3e16bc26c4091974213ca038c0230409016e94c92268087016c5ba86e11816499c0218a97259e1ad428f857518c62dd40488043152e1d7c31980708123016c02c8b75180e253451f8bb9009217a40218a971a320b2460580818c661a3a02dd2cf128e016a038d47324cd016e02d8c0a8087010c5ba405b807a499a021c75f0086302436d981b181d010e967804312c228fc5cd967915bd010e3af860304ca3e6459792cf147e0b0c93389c9129a06dc0e28a3f007a0a1c1c886d117722b7c0818d7f0092039c79e80bf192900f6c0d86b718120cdc01e8c07177a47c454b8b752cf20e4451f8adf17362cba01ed81b0086301431796292fc22fa401e8a9700a3318c9e5404396ea59e456f8043165e169c51f40438b3e16f44a686b7258228fc2ee83911c261b440c88103038a23ac6bf8aaf0dd100f651f8c0904ca1adc19b803d180e161caea863d129a302422482652cf22dd456f82c303d65c5c7cc89c90206071403580e71e7a613c79c8004807b18bcb12858b0ba21c54b3c81fe807300e436e803c807f243c48d81eb11f900f601c8bd3069e0cf401e8501040e40da01ec79500730b5c19282070bd60cf4b8a4029867a29745cb8c5715622d1c5cd8afe801f27f45358a170bd65bfc50540018002003ca6d8007143623bc6c889af23e6338c19896cd0845003e007858b000e074cb5f92c1192632a45c2400fa3ea001e00392c10d89001e014800f2e061644b1280012582005c10b800680534b046b181cd14b9003e9608b8480135f1467a4007869e086a000c00125820d3c00387570072462c05f8029078e56246b1809b0882003c0e692c1002e5d04aba83250c8231444ab8ded21ca43742268008807300040039589258216dc2dd962729be1a7c350858f0b221aec35e985b2fe20d3c54a80171e02044c5b097c52bb200c61c98334800325840008757001e001c6b181cd2b124b048c580bf005255641929021212e41ac6ef4029825a0c5a000c00f000e358c0e695892582536c8c58c51013619a4000400f800e588cb8184192e7e3642003c00f000e02fc9e54007801e001c6c889af05aa4f2a007c007012a536c960918b013636444d7800f263e19a401480170d9e07fcb6d841a80534b045d7400f87a6001c8c583c717ae03fc64981d503ae10641e88d91135e026c8c68757012a536c9608961069e003cb888f070cd2000409a8c51123a1d54748400fa582462c00383c717ae0d3c4b083d301fe324c0ea81cb013646348da8757012a536c1509151000231442f38fcd1d2637d4abd90a911a642fa000c00f0001006e847915d0b8e4512009d0910b86451a007d76f1fb5002651e85e317fd001e04a88ef02264b048c58021012a273c1a78ba519c6005c95983351e5a0e4a000c0010181000e24294bc8003000c0008007034a41dc04880b31b8e003c224807f02c606ec0048746801f02446e38029001e00e4038400f800e41dc059801320ea11dc0d280630006003c00d86ed0e864ae2007c03d1dde00c4004c0290122371c004949f17bd002637c9077016600247398003001e5b9467b40318122371c0189071000e41dc05981a50abe004c83a80091ce6000c00087470f9206ec0df919102c60594160807d2c423d94830827f051e03649d681f329a6151a01ec00720ee02cc0d28003007e00f49158747257100f60048e73018e001c001803c807f002473980c7000e41dc059801320ea11dc001848d0f9248ac01ed51720e500c601480911b8e41dc0099075000604140384029a0e60fbc0488dc7000e41dc05981a5002641d40018001075200c4838803d20f2137c47687ab0f521d240144031802641d483b8003020a00c201ec3ef0122371c0039077016606940018001083203f43a380298f9200a40dd4007802641d4003847520e500a60b180b100fd001e003907920f6004c83a80091ce6000c0009077012202cc6e38be520fe00f467b8029020a104cc65901120e21bd437f867b0ec61f3c83080b10102506c79c826520b640140e796f8807b001c83c9077000241ec0488dc717ca41fc01e9073002641d41d4907d0ce64fac3d487c929a900f61f7949e800f))) (q (ReplayFast.packedGroup 6 0x55ac57f86b509fa575431e8a050c5e2bec2c38a73018e097c123860910261cec402824915da092c56b91eb008646fc1db965684971ab42f485c8849328149608ad7123201642f480491a1505c6ab58aff0d6a13f4aea863d140a2bec2c38a7302e25f8456b85e90492031c12f82470c1242c440983e10e762bb433e893d00b20fdc6854249abaa197c35a85bd02e256942bb84eb04035f140a7406580ca2b6410080c705a2265457d858714e62b3c50285dd10d5080657d820114e501969c78afb14e6019497b824880cb2bec53980650493031c100ca05166a2b3a032d56b15fe05c457d858714e60e44ad28acf140a1b44b3785dd13a601a4032869283531994a7641a3878e52320b8c6b725fa154c98486b50402246450284fd30362bec318947315f22bb4a8d8ad723d65f8401e8af70926107c2ee9684828b4bf435b406987220bb4af59357238d019e21481452e96585492881a30f021dec3c1881523a61e1c39f91710a624e2c0b8869709361274124824b00d2019c303847f242905a62c686292de6139c21f809b1371029e31990b4806f07c42c282e1048e49343f0967f0f021dec01b876d102a1e1c33c971b0c12183497980a702d2113c15b84790352488211cc24712c249444cb88f90ef508169ab983683e7514cc03970883d31ba41908d2681b7036c0e241e59e12278a0e3c2c503d6276cad940c7961e4eac0e38ac101de079436f8b472582284459b80c7124e07840f78b3e83cb03bc8f581f283bb4c3c9d9834f1da9071e587967903e503be4b08205047203bc9d581c7168258940ee95d6838f2c7c13e85bd2756071c508892701de08e458f804903d201640ee8cee838f4eac0f381e51582071c12780ef0c5e08e48bd96fa83cb071c0f380ef03ca5c0c9d541c783ce2c3c07781c70c5e4e920e3c9a9038e2c3c508823900862c7c14283b7124e03a40248ac30e59071e11c8043038e2c7a142c5bb01dd09f62f48a10849f29ec0f58a10847308149d580ef289e031a077c0ef040908260f782c9048622343ae40ef963e2cfc1048ac101de2c3c11c92f512c2284449385f50092084453d863928e64e9211ccb1f167e082456080ef12c22c3c5a085830bb628440f789270092084453d917b13522b0c0738851077a3b3c0218729289e05042838b36842307bc1618ee717c503be58f8b3f164a0eec1048ac104222c3c50889610bea07bc2d588030ec21e141808927009203ac121804305920b0c2ac80ef168908ce07588a2842308244d48b1f167e2c941dd8ac112c228442fa81ef0b56200c3c2830101ce249a104c20512c22c3c5088b1f069a0824bc08927038a2b0c0248059199d08261a68b1f14222cfc2fa896100860ef487b82e52609081658781f38dbe2d1a077d29914f5031e59b862f2cf22c3c560892703e6547c06381e703c203bc4de41f3acf22b04587892714222cdc31781e923d607840f58a7b0d0e1a3c1698d7f25e907a65a0892714222cdc58f80592a350786353804283bb010c0f392c10d6a1adc58f84fd124e01644b0834d158203ac80c83b7077232a45928a11124e01245a085e9069a249c0218ac101d6329c081895103af45ec96a40ef94224f2431791eb289e2c7c59b81d71e32155c1ea80ef1682085c40786d483af47ac58f862f2e6628440fe8ce3124e016435a804903ae0e0418781dc83af2c94b998b43167611142148d410bd23a3c5a041c78a1a249a0e1c4a10aa2153422c861c80173a940058e2c83831b8449641bf869e3f620dec017007106ee496898e828f146c0de8c390a361b140df81c10a36005cac7814703ce36846e241478a36005c1a7851b03763f4c0e28961002e563c2a884a11f4227940738e4f099e46ccaf180fb028e034406985730a9a21a4198947323e9070628d8017094206fc28a89d926365ebc1a781c1005250145db8454838312842a889132f32564435e854d271a26ec79d98192f1d06fe28d8b84837b146c5c2851b03ae145428d81c3184e125cb4a84270c6214a40e38c57037a0704a3981bf18a218f4b3486ad0c0e0b7c97d41c185ee309c213852918be15e43558ba7003a07020e1c1c30a36315c0e3c51b038e075e01a8afe838f146c0b38c490a2a14a4362852f0d6231445cb8b470b4e29720e1c5150a362fd46138429092e06f401a8aff0d8a06fc31e865b2cca181c628855f102a1ab4ad2882703830b845a341bf8da21b3c1c383910abe2d1c8b482e10f5a1fa44f2879126365c2455841bd8a3616042c28881189106eebfe851b12d506ce07b91191b4106b69d981cc835703044d941678b1a22020b2c34f0fc9056e35b8217063e1c54314822c829f56941c882ed029a0cd42c6986d11a10536adb839105da1304a9680dd129d051e25085490c1626ea099c1c5185e3f8a098c4a1277104966698123822e32ca085c21f190104166df8dcd043a323a078c2ed041103be146950a81974b54b8140c98c4e1a24a7640c7ae165192060c0c10c62154ca7a80c715ba081c96a9469056a032400e854b27060d941b086830da6536c07740c98aa6031c060863129ea2b7410380c92796266c23240c98aa6031c060863129ea2b741039469056a47cc218932f302e081c65b91b9173a0324366868681935864ba240c7818e0ad42a98631018e358cad0962529ea030406480cb07aa) (q (ReplayFast.packedGroup 6 0x4e6c31c81531162118c4f243a1ab166144bed8e88873f00543338bd8869b0bbc0968f1d069a18cc31b81c50faa2ea45c243678c662e121a6d80f03890d261b382f10c5a0d341a4980f01f50dde30f89d50c450d26316980f06ce0bbc178812d06ee00941cb83811ade054c0e28bcf213e0d221cbc49f0a2e55048f643498c5a14ec02bd49f0692015a1c5c34f213e3f1a1c0c3c51c6d0dde1b386a1069a18b41bb85b305de080a1bbc36705de0bc41a6815f04050d9e1b39499069a16342cd820286cf0ddc1b3812d093e2dac4088381093e26ec46097d7119e05721c0c4cb2d610ddea4c85990b360ddc089802486ef5474a4c436186c224621b3c367093e2daa1b3c1132932547409684cd2d610d361a6849f2dde16642cd8e22869b005c0968cb50d89001e255811309f60d340038ee30a2a4aec04d83670c622f721a6c09f1dc6001c28a92bb0a32044c0a28811095613ec1bb83670c620e0400b947306990e06aa98bb286ef3b8c28a8007257602ec45283679dc614645c24361a47a031a003c0070042007c2d78a18869b044c178801f037d05160899773028a145428c80350205051601081452cda3b8a185d44f069d05a64ee85ef12d1051625582f1028a23bcb0c97c4828b044c0a296112ee505160899773069a4a0209ac9770b5e0e32001c083249a57ba000c001028a000c09a9751002e5c0c2c883af07ae513c1b041358aea005c2d793cb2d7e318c0af970680070514b1180032a4a05a2001d6232ea20d9c0a285750002005c00181352796318c65b80cc826b4f2c09a801707221354a3481452c4615d463191f32e1e4b541b28e390aba127c6f44003aea218bcaea944f0716000a09ad6232ea2051431780010702218c0b481352baa513c001d51527720e8400184fa826b5d441b3801702ca0e044318575028a588c0b4844306ee0c2c00b839725aa3f549e58c87017603fc09a43978c5e15d40968c6313f601d47fd4169802e163435894050e1209ec0b44381aea20d9c1c0838b82261adc35a8321063a288a1c0c00100b2005c1a7800112c23d2495e43778b1e5c8a1b3c21723ea3bca1b2c1612ee20562171ca55148a285c5af8a0a828b0c2c31785750002606c78493cb0176355c1ea8145088e519c1714145894e15c40a2970c85c73c242ba862f30360c2c9e580bb1aae0f541db85f9190e6214ba8800105c60d942f383670002005c4b0804301062a3c5e789c103d61ad427e8d5886cf17a44b2853a86cb15d49e5975100023c24c4282e3002e18bcc0d830b0176355c1ea810312ee4b9c64382b90bf225841b28915123e261c20b8527029e05140ae88111b225b34374891914c2031a1b2c2e3002e2f6c72f8f45237250fca9882db1d0205341238b1e86c30d3c504410b878e338c2c58287178500069608017069e0002082c105021631fc1158db2821708dc0854351843e5e5a1a1c5dd12390ce60818757231a5caa0ebc10303ae03fa198c67514b50cb61aa80c685fb07bc1df82fd0f021e0c3ff89be864f46bc4a8413d827a0c9cafd969d07a61b745aa8e26827b308c09e85e70dae38c400b960312c22eec79182e128ee07bc58b413d864e1abc09e84fd27a60f4cb4e84fd27a64f04196861d01a60edc0728c230bce52544b088030f0a1b5c718801701f6580c0aa92511e450cb627e86af064e4f5409e43278d5e0e2a192d251018d0c5e25089bb2682153218ac12b007d0c3e30b8668860f40a4834821f1e550bae4b495310c7e2592171c1c505c5005eb3c801685b70b6c48642e985d20bac7d482311f690bae10f82191f810ba67cf8f9d044a3e9a173ccf3043e087468542e39462332c29d42db93162a0216cc049149d0b2e94c801d0aaa58f2160cafb0bce516a15fc8e907aa06ac22f42bd8b3e0bdc0f7820720910aee07682b783de0c0442889910f050ad60f7975281d323dc07480eb12f50ac60f381cc835706ac76242af86722e6a154c9df2a3d0a961d68bc6854317f4976429d81822e32143c5971bed0a1635e872280e70e0c4124033806601ca13ec58b27920bb45e1424f8db6314a064c0c92b11092626583de8267046479840a98942155c3ac891727de055c6c2809e81072b3c9b9805180d618cc0288af928e64e3a028cacf00d6020c50285e30bba2bf457b86330db62c04b14805081074e3c567806b2b1e02a48bd813315ae47ac48c8c2f038a020a099c06b015245ec56781330152236457e85f900d502a646c8afd3036236457e806b015205c6aea865f00a102a657d858715b2563c46c8afd15ee02a4021862513260efc57888010fb205c456b92c10d6a2bb427e91be82e3010c035863307de4dfc576812d29de24649fe8fe5132902a6ac788d915fa2b3c035931b23d630bc56b81c50152140c099caed07c204ca054cafb15b22bc4b0284291fd5020e02181030eca397a035d375159e01acc0d8a8c80d72b3c9b9806595f6019457c806b018e02a40418af6815329cc502956b15fe2b3c161859f24a63f9c59585f50c7a2b5cc2b91eb01522b62041d751271d01ae0328af92d4a4e3a032c06515ee4e3c502956b15fe05c412482d101062b5c2f4806b289e010c081891900b21d94657406b95ae29cc56c899500d62bb41f080851c09020e5398ad9132a01acab58aff23d6246402181030eca001404193ca8493) (ReplayFast.packedGroup 6 0x4aa4918412f80421b3c03d805f00ba36646ce82551b19008602d805700f6017c02e806122f604bc240977d0af60084a55816112c236246c594b906321b42097c04502c24fd439b801f0d4a04bc2bb857b000e005c130412f80ba018c0308dd5090a48740ec88c280af4bdc02d807b025e015c9c4960514da095c0bc836927f1015e097805700b601ec0ac827327f22af4536807b00ba00141c1929d033a32d42ac8043109a03ac041427386d6095c0c9929d0885056603d805b025e056402b81790886120c94e88cd0326094c1b688e684a701740308ddd1bb21b2c6e8417997da0dcc3a0878d13964bb4282415980be0174030963d2aa6095c6c4412f80f6017402b800500b6018c0308dd5008a0dac12b8df9025e23343648e0b24921b1c707412f808a0e0c02f806300ba018400b95ed0da61b442af863d04ea1b040bc8dab025e211c4229173109d04be031805d022e04bc6be84ef1c11015e02d807b00c6017403080571baa01141b6836b04ae05fc6fc929902b2094c13995ed2c1e08b2139c05d00c619ac2bd8e0f1c16095636588cc84a7015c03d804502fe018c02e80611baa094c1c1825482b301ec022817f2532018c02e805b00c237541b5815104a6095c1b68383013659bc0ac8255952a08ee13a86c082b3017403181591b52230c33381d9a6ba085c6e4415980c6017402293ff1b5658ec08a85791afa382ca59811f2316322a02bc05b00f60564438848317da0dcc21c823b00ad0566221843f2dee1664adb405b8706016c00b815880b7155402d413f912622dc1c4888a80f70e0c09f801702b2095409f801703b201ec1c1805f00c601841308559301e5ac414596051ee9098602f80631172031c0218083270e475c3b44255827e07641c191c6827f076403d8383244e18cc98d94ef027e233413082550db6224212ac25516290986319807b00be018c03083731af20b2c7ba827f0d1d095602f806300ba22e40219387077e1efa09fc8cd0706489c31994ef2636017c0318061113222e406380430f1e0d6a079ccb501e604fa11cd1fb2aae13ea0f6c89903bf1b6c46641d983060e0c3608297212a09d20d0c05d00c207b43f393b504e5057e9d8876882b309d4a774145894a12842518015004904ee5f981298d5e1b14089c6af170a005c04181f10d5e0cf408986df2b7e04a44ce86270d620e1c063924d05c21dec6b0878717221bcc1ab4129912a226400b808304ca0b445c980c70b0a00dc11c411384ca167c357816312c2179c36f959d002e020c2ca82071dce054c41980fd09fa00e45108113172604f42c2834101ca03b466c80428227005c0418961133a1ac414e8387018e49145c340fd8bce25843598f970d22518a07dc0eb12d903c61928082807744547858df5217e3f3487b8fff221600ec0d082ab2ac1036e8838a38816749c41514015804618b42cd801480af18b410181d9002b09541bb4007a89e00d424f815f191a513c003931b1709001e00a80070a2a056424f805709a60f14059944f06924c3c0af8159025a127ca4c836705dd015e00a80070a2a4c3c1a4812d093e1aec2a884d101e20b3c27992b30839001e28a930f02be05641a4812d093e4e4c1c08e3729325a7c35d80071c320bba00ad44f06ce057ca27812d002a258424f80572fae4eec46080db02a6427c62497f11f8a3f342d08fa080af015c0ac8015093e03ec26593f3025103ee09686c0815326c48054057825a3c740af944f1592057c0ac83492932440400a812d093e13643ba86bb00ad005600a80fb0152513c3198bae81f702a431c815f093e05649f983d9055900560af80150132016418884cf082d00561a4815f0152513c31c8633002a258402c834f1e2e0e7a00ac015002e03e402c866702a6190468e8bce815302a40ac9499025a3974a8e40b3893e52646d28ddb028902a6096815f289e056424f84dd022602a4267805729324a346d283d9004a50ac0ef8e85032a4d042ec8449082e28c44a189792e4204e46a38d411a7602ccc1440a9b01e0d24096849f01523c74078c89704c102a6c078113025a02a499680fa81530564a4c815f0692127c191832101e2533c09d855127a603f4a1594ab2b6a388c0d585d3116602a4a0742f1917a2f44204905e82bf0bc431b830b0226057c2dd430b825a0564a4c951d0616132ca85430ba9be0bc60fe830b02b252642c8849f2c32168a177c59d1452225a0acc2ef02b21a84bce42ef82b20bc4172831d05de38dc95580fa863b056417882e5093e145ca6293ba85df0ca4177805906920c74172834e85df0bbc172820305e20564172849f2b5e258417282ed069205640a98bcf069a0bbc09686bb107a527c1c5432982b20d3417882ef05ca1a84460802501f65c8c51784330e410c7698d89611e2e02644b083a1073d056609683290c6643d41948633025a5f8c1a6812d0e4205642ac819682b30ca431982ef05e2056401283c5293e0f240af812d093e01fc65e896109e613dc959831d08020262194c397170905660ac849f05de0bc401284f7063a0ca417283c5074625841d292ed00b223142008a30874b056424f82ef05e2009427b831d06520b941e283a312c24bb48c28401043628c21d1c2f102bd056609684cb0a2a145c1a684cf033a0bbc17882ed069205641d186c105de0b94a2c43a3907a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c712405180ea57b43618065002e1adc18f94f700a21b0c032801717760cec01e8a4f03de02ccc0d809881671b0c01e83ef10061e1492680ee80eb1b0c0328007025a610c2ae86c300ca04b42ba86c300ca18cc00b859f28e6027c631807300ea1c248fa92ed01660a7c90c859d029902968058b2704c50266b2f809907762fc204cd40d2cbe30fa046c0591a75021e286964480cb257c032804518750196527803d186e2584024803d0bda08245c3403d811a30dc61d962b007a026461c91eb0d6e0cdc960801700a2010c4af80871776031a01ecbc1303605c461c801700ca257c8f5803d0d6e0cdc9608087014a031a05cc62f28d502a632b80c8814b0e4431780010da658a42bb409786f62a1c1768391002e2ef4a1680cc811b1b845c34087a9d6306a03dc26904da405a038c951061a4b7a031c3ef2415012e09580a502d6069497c804a80c315cc643405f8736073202ec5dd2b51015e57d8adb133e2bd45628f1514ed006600c86df1131008618d96308033226400c802110e90066370805f00c6006444481eb14b50066031805f03ce232c02b80210032018402e885f2c4a5c0cb1186b5038a1644b0891ff04ba085c173885b11f6332c0738e4a80bb018c02f805d03e207ac4334063acf2232a02ec85b00ba018c461947f1109018e46586552cf22bec42d88850586068202fc05700be0174030806304de1dbc39f807b02dd018e16188648043006442b802111722264038800700be018c02e88b5092e14cc03dc1b7109901c60f680170106008402b80431172017c031805d0e55011600b80828043008446680450032031c1bd91c7150e0e4417688792b4a016c0ab8541040a02a47109179129e172c116405ba38e14e4ad240578032215a022c01910ae00844668017010601144b0815e808b005c04180e71099008636d88988033232c00c802105a201ec022805705da52ac05c404580f60064022836b00e209d402d889900420b441be806300ba021c0028df9011a20fc6d5408d80c601741cc8de505ae025c05f811110be322c18a8dba810f0064022807104ea0df45c1404580b601ec00c82ed12c201c4043808d00be018c46480f31c7e01147c3831f064249b43ab8f671d8e3d7c8198cc281e7015c00c82ed29560084168807b01730964012405780e209d402d801905da015c010837d02a220448e3857902a2017c03196010ab603cc536809f1c7e01147c980b7017252cc661812b1e9903ce0a8809b253a52dc0c9405b80420064168807b04b20bb402d8bd511c1016e010801905a201ec12c807112c203cc0ff837d04ea016c022817f0d81016e072805f00c605ec07f92690eae3df46618f5f2d6608bc2c6805a81e7008400c82d100f6096417694ab0c363b4203dc0190042015c03882d100f647cc10386290b1a4bdc1bb407b80320df4176836f0042015c038807b063e0dd40a882d10cc22d9401294ab04ea188a03dc2ed06fa0dd41a3896100c6017403090a31b9e484c0c1817b214e25840308e7d119a020c45c8563116a59f4426807781d6010a038c899002e077a02bc02100320b441be80f300ad016e02e806110b2216c13b886680af006413a9398803307b401080572712016c03886d30d9e006404f896100be01849fc8f6d18c202dc05d8321063e2082038c05b00ae008402f806100f64fe403b86d1025e605c3ab8cbf00e23d0405c875280e3018402f8f6f27f24e2400b813f24d23dac1cc868f0c5e47c4be2885d10d201c4801413f80be018416b8f6b073221bc44e82c510b904be030805f1ede4fe4307899d031657fc7a08f6b0732226203bc05b0042015c03d93f9271204bc09f857100ee581209fc05b0042015c03d93f9025e1b349c485770aaa04fcbbf807780ee027a09fc3b100be0184352896106323db2097c0570042016c03d86cd00c2017c7bd8017025e09d430f412f80be01842c9859b11863dcc2e382171ec501ee9c4805f00ba45d412f861b0c325ebc04f804100ee226a02dc0570042016c12f86190d9e1b4463c97ae80b7015c03d93890042058c043805d00c2016c0978543117647ec0b093f50e9e29b426e8d7501a6156c964800502ee368cbab811724561d1c6b9412fa712005c02e80610da61b3c31e955712c2373c19083191aea1a942c086150e9e53bc0be8177000a368c08b8843018e213c48c971711f5016e00b827480af005c010805700b6008400b805f00c601847ba825f025e09d4310412f80c6017c0308f75004245d47b38e071186017c0318f8d0b863e5203dc01700b706040c1823a80af018c02e80611baa011412f80570da61b4439b86110cee1e4a02bc05d00c601846ea825f008a096cbd7801f18f22584aaa83651c1637bc32b83211c020b5c6be84e51bca29a4430402180c60174030807b00b6015c010812f1baa011409f86d30d9e058455e801f01c2635c131413f80b6015c03d812f008a47ec010813f09f612ac0b0413f80f60174031812f00ae01141c98df900b647ec6be80211c1604fc2728e00825f015c02d81592712120c1c9812f02f10566010805700b601ec0ac93f903b245ec3698abd14d9076602e806107263744030805d27f247ec6ba8dd904722bac272813e82f3008402b86cf072601ec01086cf04a623320acc02100ae016ca5c86cf072604be09793f52aae) (q (ReplayFast.packedGroup 6 0x25840a784fd083e0edc07980cb0b02044447d89671232031c53082e11212242c41589108223005c00880010126575c35a80fd083e0edc0a784fd12c2042e0218083018e03ac30040f38002024c00895d7002e1ad407e841f076e4f2c15c814f09fa2d444b08f2f2e4e079c07980832c8e010a079c9671232031c19f890c802303cc317962900226214347401180220d7a035cbf31561004600b80fd02ca2d44008801700510046000896116a2005c2f3813d00e60044419877d13d207340f3806a81fb18bc38a9751042d03ce04980010a4101ae035869505f22bba049c001279618bc04983d32cad024e04992bd0a4a4212049c0f316a218bc8f598150d6a5ccc07e855904a2024cb8185bb0b22133caea81370cbe4f2c64391850d6e0cdc00b92692bda064c1c383210286042c47d8919018e48f40f5890c821704245188b1f01062a3c5ad82af1795042606d86e90a7610541fd8123193d024e2ac94690d6e024cae280dc8127156431785b30b22024ca99868e81fb1ad431791eb01e62d44c0a80fd0d82132c26685bb010a016400b92d5022a1dd408e40fd8d6a18bca398017070a03f4ae2820081fb18bc2d985bb0d3e0372079cb510c5e005c57380b5057e0e1206ec017274501ae03591e52bdd004600882650dde0bdc4de887e8023004437782f7137a2a22008c0110d5e037402d86c481bb162c00882ed01e606c406e40f383f20fb206ec6af17762eba008c0110d5e037427f80fd0c6a162c377896100e620cc3be95ef249a079c2dc83b705ee03cc8bd89bd01ba1f4c08486dd15422a62084c1eb0f2d03f606e86ef00e620cc3e9877d12c207340f3924d01fa2c8459191bf076e07340f3924d195206e207ec6ef12c201cc419877d039a079c17c86ef12c201cc419877d039a079c92680dd00221f4c16f80fd0dba2cc459c91c1179903f699d8ca881e7037400886ef00e620cc3e9877d0bce258407981cd03ce49341c780fd05f21a6c02182fb09720ee44d240fd96420bec4d340f381ba004435784ff0d5e03cc0f3962501fa03748ca40fd8c6a162c07981e70b720edc5a5807310661f4c2c584b90922364a079c0fd01e607e42c580dd00221bbc4b0807310661df4926838f05ee1f4c2f386af05f20c0434d82df03621b744d597511952252c28e8579076e457c25c8b2c81e70374377896100e620cc3be924d05ee589407940fd81ba1bbc17b896100e620cc3be924d137a03ce18086dd13550376377858b035a01cc419877d03ce258404bd24d018d0046377801105ee498a039c5e712c21b5c36f887f1732005c0418097000215d45c781131502001c02180dd01fa0bec0f380732b7d037636f8001171e044c54080070a1d025e04b95ef0bce258436b86df1732005c04182e110fe2df435486b3125e04f48b3862702ce51cc5c78a21081a2e4204bc6af170a56741c886df0bce1abc4b086b123e2037400087bd0252025c54040dd827a1422033ca17142604a44f640378c6a407200cc019006d017e00c806680af006491f401180ae536c2c5801080af1adc1e3805f19c6162c14385e700ae277c08596190b623b2c06e83d30a41015e00c805f2c4e547c1e3858b1b26338c35e95892ff221041bc86b70bce4fa44b082870ba2324c0d8955901c25acc14288e72bb2021402b80f310fa2a4c55c898d14c62aa40338a7c81e70edc4b089231cce07ac171405fa7d2162c4b0805f050e174407981090d6e589ca8f837910825fe41e386bd2ab2324c6718d9301c25acc14284af2bb23a4c04288e700ae5c6446e41098b16174404a80f312c243fc14395750212107a079c0f32b11037606e96b3023625aa02fd5750b16017c4b082870ba243fc07980110213258404a8d210b6204248818483127d04261f785bd2f521eac8d1850b0b1658646498961018a037407096b31e163e2474981a702320422079c9610b16174404a8d21050e4fa41f78629263e53040d1850b1b26324c0d880dd01c217ccb59843f06ee3c2c7c491b706263a4c7a5926d023209947088df481df005c5d540b38a4a001c293409983fa16ea03cc66b0b9900d6b3c803480eb0efc0f7896105fa1a6434d85a929c612f202dc37b28d2016c5dd4065890a15f2028c4a72c3100f62cf86c3002e019402882073006206404c8a5100a202644fa80790d860194949803d00ea02cc15c83ef0b3e4f7440189610ee21e14c428271249a091450786b101560bc481f80c9894a28aa04cc0790d86014401e807501660fbc04c82bc816701e415c86c3007a005c57985db27ba200c3b08a0312c2090c024891880f30144361803d002e167c06485db00f22b345388207103203bc50140798d6e0cdc3618065303600f406485db0166014400b881900f2200c3c2924d01e62c341688301136a039c49840f3802e014440c86b7066e1b0c01e80c90bb602cc032981b00f2200c3c2924d0b3e081c81782f906021a6c82483e101e6291c1618a9c81e71ad427e86c300ca606c028803d002e513c61a80c70a4647a416889c6819302cc00b8af30192014400b859f17162a940f8820714a203be161902e81931b0c01e807501671adc361806523e2196cbff4099a0a246141fe8cee80f3516c61f8aa7287a294a03ac5db18650146361806500a218cc2cf9629002e318c3848c630c66027c34580790532) (ReplayFast.packedGroup 6 0x2d443624129890e03ca091c3bd01e500f6b25962d003a30c4b16803d256d024e0328092823b4c7c22b8f4a8237005c00186b107221b4c17686d123e2197c08d8153023a15dc7898817000e19dc055411d8aa245e4717411b8d620e4436986d10cbe47c4176863101824b5cb349383079215dc1768f13102e02ac0f18024822717842fb8c5081fb010c840808281e74af453a801d2c91015e0d784e500ad038e02195b101c61adc35a81c52a62005c48f810318aa13f419b8afb0b3e03cc1808e470f06081c97691af0fb22ef425d8a5923ea12442ee93f1022503ce0f78a5881c7005c57d89e101da54c408181c51cbd000e35780032b62038c03988330ff6179c357801728b6563c36f963481c71ef400180b58d5e2e1400b80110c5e048cb1480f28007038c3de80b5002e3b4c071800300e620cc3be80fd008657bc04b974f03de260207ec6af002e21e4358803881c71abc5a88b84816b1abc37540a985e61f32001c6af002e01cc4198789000621fc4ce86b1070e02a48bd80e30dca091405a958e81c7189c32b92e5023902d697980c6815321fc00186b1015202d202dc633070630646a1400381c601cc41987fb0bce1abc36f95b100061ef4a4a83b710e63f42001c6af170a01cc419877d12c2005c02d91770562000a071c6af170a004405acbf302521ef204cc2ed24f613d203fca3b1461017e75a801b8266351a009c0130035014e2ca80968063149420b401dacf2017c0298099003a18bc760801100fe2eb40608385016a2804aeb97110b2200c202fc099003a18bc7608011279601fc94981312c32017a04cc01d0022014c31792c1025501fe029862f1d55017e1448053803a00449e5862f0d6e59e4760805f0132536c029858d2e0a1a1a029d3cb003a18bc35a805f0a320164b3c80530d6e3b0404c8011174a145c4a985b301fe0f5cb668335072652d405c807f0db624cc0848f8e817323ec0848a3081330c8c38a95290719017eb3c801d0c5e017c4de92e680bf59e400e89bd0d6a13f400e862f2cf23b049e589610022017c0f392d523e6045419a82d507261a1cb61858d263e268c87983b70c26010cadc8d59271d01febca88f12895017e9e5801d25260044317885f2e89014e8f997331e125bea00ec63700a6010c00e80c700be16d4bce81e703fa0edc041893b249a1e0c35a87d909fa46fc63a94e518fa256c472895f025a53ba02fc053003a18dc2c6858b0172017c04c801706fe07f4197807f28e9026635b8053003a16340288083066e1ad427e858b0b02031c0218099174a046c07183b72c46079c926877b025e1ab426440e3818e020c1708043021620ac4ad40998b1e278a02fc053003a163405c97e100be0144aeb8ba503c9017e31b837f01321fcc22e9474803b45e402f858d2cf2007202fc6370b6a5e740fe801d01fa115c16640538c6e344cb99805306f60074bf18ae70b1a1412029c6b70d6a014c2c58ca929b6130c18d86a480a747ac02c944f0236014c5248b7d177e256c02485e9114e07144eb81b719b5014e68986b512c2031c041863702b216344538051029e014c07180e5027e2e4c5c38b69136e225402f40e38c6e16346898051029e014c35b88a70d421a7c8f5944f279204dc369815d0642038c6c841598c6e1ad4b9985b513465e7209bc15d00b2162c10b811b00fe071409b83e119c256e2029d39d00a660541c9414f8c6e2b9c1ea97d90aae0a54234413fa4a21e0440384fd027a47ac09f89c113022784adc949b0d9e046c31e8587049504fe92887830e7e1bc48f5813f036e05040b6974b02862c1c9c682d8827f259c424894500be257c36d939d302a25b209ec04309264204a1c9250825f2df436d81711851048e00e8ed300e6073441981e7024501960b886c480a304bc31b80510255004e00985c10b7e4222028c12f00ca04f42c58abb00a215ea09ec12f003a01949e4813d00631ad410b84ef006104f6362812f803a02e40978637027a386c14d413d8c6e04f4147868e827b18dc00e80b9025e386c14f412f8c6e04b40958e1b2f1903ce63188a480cb05c403286c50c6e4b0435b8ce306365e0c079868e803b016c00e812f04fa0c0c24295d4825f016c00e8637025757d45ee406580ca575200ec01d27920bb41c68ba51b21007600e979d02560eb4adb412b85da18dc2da8545025646b40708d92825718dc60a85b4803b016c095813d13b245dc2c58043003a04bc04d81c906f61a842c086371b2205441ba8c150b765bec1db86870d1e18f413f8e55032613f407284bf0fae205409f86db16fa2e4c5c3835d16d104fe61d8c5918a6515c5fb413d803a016c095812f013607248bc89610b161a8434f837b279218dcbe2813d069e06fc9d683752316305410d8ccb1f9608d47e6413d827a47acbf0855c827b026c8c586b50b161a7cbe281c92bae132c3ba813794622b544a18a351f6504be1bd86a10b161a7c9e486372fc6153c0ab979912b2575c0df412b8b16016c33786370239048e3be8002812f025c041411d98c61a2a03fd6d100fd046e5c8811b02e2093a08dc011049d039e073814082272474081944a8223281c9268a1481fb18dc2c6983d04ae4c044d793c481e702c4144405b8002016a065c5e918a100463178e95279602fc00880010126575c35a80fd002e4f2c15c975116a2))) (q (ReplayFast.packedGroup 6 0x37fa001d5cf293651cc31386332ea203cc2af80170aea600c01e95b12ca237fc1dd808300d603bc0f8887680031b145c280172b1e00040f880a700d500063628b85303656c45c286c50002005cac7800701e60cf40fa85f528ee0b7c4f780cd23e2076c10b40018d8a2e14000981b2b6100060638037007a1b1400b958f170a014409591f1070e00043c5877f0005000636280172b1e031c17088ff2e125704035917b0001014636280172b1e0b8400380f30bb60cf4a3b40378d8a005cac78b85000e03cca9298350ae23884ad8863d0cb601441c3812b018e597c2ed87f91fde1e1c213924f028638e2003c0a5170a1b1400b958f031604ac2c18037007a5494c1a85711c4256c431e838700a2031c1708d51048e01ac3198007025a4b3c23594ef2ca2426cae04051ab621b1400b958f11560304a9081452b8100de0c5812b0d8a005cac7803710261ff4028403781222e1436298570c7a025cad8818b0256005cac780a52d52109c01b80c7067a016a01bc091170a1b14c2b88a5012e56c401b92cf002e563c05291bb2b82570c1db8461017635fa04bc0910d8a3c145c24091806e4b3c0c5812b0b061b1400b958f014a046c2d481532b7900de0c5812b0d8a005cac78b850aea02942cf813b000e127c01b92d100d659440c78b790d9e0244ad8863d0852515c409877f0ffa0cf404b904b16522764042911e831f1b1400380370a522e1443686c50abe00dcb288017031604acac780a52b6210a40c793dd0ff2200c8e98785067a5524296418f831604ac2ee81f483171b145c280a50caa196ca4d91f12b9e56c431d98350ba6157cb28803d03164b3c09d832b09ed062ea1796590929054e0759804814b1b1400b958f03de07d202dd24d0f021ffc028c05d03e9000e19e924c8003058c3628017170a18cc98d8003303256c40c58dff00020144052815300b5062e3628017067a4b3cac780c705c259444e881f483070bd43b541818cba1a1a0b7c9530101054e9998c62828f005c1a741458236570c96740ef81de5f74b2840f988a600f2001c00301f104ee00181468053000c014400f8006003a095c00318a1046e001910c821b000c2ff40ef8006309a05ac003141501ce250803c8007000c03986af025621fa059c0b3156e0b2454240b385860b145d140738d5e1b1405a800380061ef200ad0130079000e263813b0166000c08685e700e620cc3fd811b02a6079c2d583b701de00545ea40ef8bce01cc41987fb0166046c0a981e70b4a1a643be81450bce01cc41987fb0166046c0a981e728b61abc077414585f20b0208dc16f021a1a8c00181e707d204ec05984a1028a239c2f3803d02361abc0c08429069e440a0c0c10d000604ec0c086330166051483341818276603c001416f821a000c09d80b3028a0602086c10d000604ec003818b0d5e0d3c0c18829030205bc0414183830603940c5818100e620cc3be86af2b1e07bc92886df1419060e0c58181000602cc0c1815300e620cc3fd85e72fae0edca4a8afb03de1b7c513418b800602cc0c181530ab200b409d41838b3e32320c0c5e700e620cc3fd945b2521005600f801503ee237a08dc6dd023505ee9f9851082f326ec01e41718cb21a9208dc0b30dbe2dc436f8003016604ec00b8acb16da4c6c08d81711611046e09d859f2636046a0b8c0b302a62c74039416d863e31bc90f40b38dde0bdc357834f02da03cc09d8059016610020b7c1ef1ca105b601b800282cf151c01e4165a71a00f20afc1311d9105767b48f830446331a0acc6d306420c7cad283ef003a005c361815912a6461418883b7099e042448c80c71266258c1ac8fce82b300741f780170d1e18cc103813f80b233d209bcc43003a313a089d503007903e60da863329dd03de2aa8317032503a61ed91f70b1a5aca03cc0e911e900ee0e08918807347ac1a74037806e18e409f403781ee00ec1e78037253626ec0ee8037253601e401c80f7807601e41e7803723864a6c25089bb002e0b9469480f71b4a21fc4b8403b80f200dc1e791c3253612844dd8961261e044c00b82e501f20c3407b88db1b4a199c09b95650bbe107c8c78757236a51c401d4137920a2f5a089c9ad006d01e601b8079022627a41034113879e26ec060930f002e06cc18688db256a0e4c1994079806e030463483cf13764c3c03c8017294a215203cc3cf2c4600dc4dd8c6923864a6c2ab86c50c624c24a39818f0be100de01b83cf083d00de0ac815d026e4c3c0af918b2bf21b3c98783cf0eae11848c595f90aae549c01b8c3d18d201e42ef81132159057e04d918a82b304dc1e791ef094605643ab918b2b2611820aed1eb026e0f3c20f85570eae462c6348037037a5d020acc3cf029f146c212413f987a0f3c58d4137879e18ac58d8c3c822718c443f4111854e0f8a065c69f0fc5021e2a9803c8007000cace400da63e0edc07980cb003a044c006811112c217ec5a68b0505c204dc609801d160a021c4b941378c524c7c09f9588801b18a42c69589002e07f40fd800c8223258407984fd01960074089958903ce18a498f81110f061f6409b813fae66268a09bca07263e0edc3148a4118ea31f44c1803d0aaa3c44a7789eb291d044e2f085e914b5032e0798113025617940658a5a826740ac1ef97a3099e305a098c3cd19c504be2f080f28257) (q (ReplayFast.packedGroup 6 0x69620180f283430ffc0794049809203ca0c7c5e901e5062e2fa80f28307101c079416d87ea03ca0b0c40f01e5056e28680f282b3141c079415787c203ca0aac5fb01e5054e2f680f2828f14a42ae41458a5212c209bc52902c100f62a4803c8267153401e412b886200f208dc4350079042e21d803c821314fc01e40f7887a00f2077c4370079038e2b9803c819b14d401e40c98a8200f2060c157007902fe0aa803c817b12bc01e40bb8aaa00f205bc551007902d6253803c80af11ec02b40ab861a0c9a004c22f0011029e18d816c812f04dc095409392c2556a045c001061101ee000985880f32584274406b92c20902034c37d0305019e0c8837080cb00045a9405b800208b2028c961042101064b081c6807300740ad40118b1656da007c6c500022e12003c007001e374c1338de2801f01ec135400980565eb413381cf047d000e1dd80f28003000c01c981b001e007400080a7002e2bec03c8c448003003c00e8001002e0024040820680130044007801d0012016c52b40098022003c00e8a57008200e400786b70d6a0074000981b0012000c00b8cf52f8a50b418f8323014e1b4c275897d23d6130c26280f319a2348c03286e9193601442f483991625019604b891880a301242ca8cde8083003c00e8001002e4634347978d0d76010402889dd05d2295a028c75700b247acb95404180060192008c039001e0074000981b12c2000c00b80a704be081c020805b002201443ab806705d2019603297c480cf0b6c4b285dd0115019600786b70d6a002418f86d3231613acafc405180021a3c318800f003a000c0288cf480b7003c0018001003a463467a88a500a3085c0348310802300e4007801d014e1ad4000800912c21a3cbc68631002204ec079813300b21dd2022c4eb0da5010600b805b0105004635a84fd007a005c0338082801f606c01c89612b62003c6ff80a70dd6031c028806a801f01940084001800218bc70d80108003606c004803d007225840018001001e010435a84fd008a024c0218c45012e03ac57480c6812f031c47d890f055e24d2049c06700f329640638b93189a2d74556406780b607bc063804305c2014417f890c80b7284402889f68083003c6ff8039303656c400b896100b500a63ba80f280030004007c6331c3500060078dff00021f0c0078029006304ec2114029806203ca007c00900061ad435b981b23d6145c8e8929311d603cc8c285770622056426780b8801300e44b08003002e4b9402084a10aa2606c0608079001e002415c8c87310a0b4c6b680bb1c5e5f141c28067028e1ad48f5851711d603cc18884cf01ee02e40848159007e22ec11485f50bd225ba007c01d0125002601c80413036000c06488a50aa21284972801700124c6ca8285f11141002601c804101822294c0d8551002e1a3cbc6800903860c4405b80bd03320fca004c0390082128400197c5114a00a436980171c5e606c80592e512c2050c007834f0d6a47ac02c80f300121dd447d89f730da133c5378c610171003e35b8221001d00a601c8017008201e4c0d92e50d9a4e7422094ab063200a203cc68d0072010434386310c5e18cc35e86d10182606c2a884a125ca258400180170572621405d97c500ce0c6435283112efe0ebc1ec956f1d1a29e202dc0c700d60144ac74041808202ac31986270169010601c80ab002e18bc313863304be18c435e86bb12c2000c35a86b709fa081c0208321063e01e405f80af178a016a03cc0390d6e010419086b509fa02ac3198627002e18bc97289610d9a1a34c4280be808302ac319862f002e00e410380c10c4e097c31886bd0d76000c3688e210da61a1447580cd2f8a085c25780410e6e3e1407f83110e2602dc03c808b012d033600b8961066a0b7c066804315ee038c1ca8b7c81c7165460f81e112c5033600b82070106038c0668cf51062463405785dd12ca0ba2066c0cd00a22842071c0e3015e33d452589012916290a057c017231a02ba066c8f313e50306972809e817f0c44bf683b70106031c2ca8043021646ac48689670032258a014c6b7005102ae34792e5310a02ac0088311303200e400b896100220edc06084fd0106031c2ca810b05c2259cb3f8962816b00e400b802880cf081c35b821b00ce56c42ca80b5067e27da055c68f25ca318a01cc0a7007101a601192a725d500e6c0d82d1000600441c882ed2b4a1b4403486bd0d7e5e34066801f0072556463797c50a8202aa01cc3912cde606c04f80bb002e008c0d58465017e1f9418892eb00720f72066c3912cde606cad286d105a201a4bc6809f017e0bb4001821704ba0cd4a36986d0183108c052c41701e5025e4c380608123325c1158e6080f3081c03080790686214a030c9071d3a2a4202dd56f0a9101460f8924d0f021dec40a878705c207ca01bc5710079000e001865b0d19001e80b8db904d24092001d1f10cb660045db95b12b9e5d445de865b2936005c00185cd2c7a165c12e82070b2a0cf401b4003802e000c5de8bb72ea2526c2b998850b2a5a9419e95b11bfe0144003958e80a30edc20f4037869e4052003d67f05c2031a001c2b9293603ccba8800300c215cc6319803176e573c00b8dff067a1654ad896510776503440187710f0a563c0358b49249a09e407280c72a065702001d7512936000c2bb98030002) (ReplayFast.packedGroup 6 0x3ef40818189030a05cc6ad81630d824de46f38f7f1192013484e824d20525f9431b9264809b48a4053400b808e00140fb8035063601340058ed9251a586493d84231d1a5844c2b917b05ad02b6775811f1f450136026800e807f003c0238005006a00fc026d7c5042e3b640a7966a807f07dc0028063009a0c7c18d8035008e085401f80ad00020206040841e807f003c0fb86bd2a66547c8f5810307060df40be9343007e031c7b0903b06aa406a056c00f000a00d40239227003a47ac04e81032cf63a32040cdfd05ae085401a8ed9251a00940bd9619235e16b4746976d10790136871804703ee23ec11b9029009a107a033d0df024e3bf200bc9210dc2005c4ff406380ce018c11c80670446011c00281f7006a027404080ab20a2107c15c83dd114a19fa040c00f006a02741118047003a296c04090511ac619d4829841f1db2338c352904713962b8c23a904a810307dc02389512d6616bc20f4063844602b4015806316e5019e11c8005006a59ac0338081000a002c0338035015a02c4806802b29ce1bdc38188fb020603fc0b180d1257e3bc46e5811f030a3eba058c217000a0ae40fb8ed906360c7c044d27b16b1020611e822f20a1019e005800f000a019c0fb830d0572013484782a10102007433f4081861a4df410391af07ba0754a41810080cf07dc11e800b211e01360e997e50b5e5acc649400b808e107a002c00f1d6a02c4002800b0002007452f804d194208ac11b8e77256a39aa026ceb50162002c0008a5f03da46d4743400b800a3ad416b800a800b3ad40408005001702247434005821a03c4040800b04ca074426e8eb500ce321cab98dfd05ba3964650800501422f9c0b481630706384c0368c710e0a036c37c804c82d305a466540f18102002c05881d109ba3ad452f81ed043a3a1c033857d1d6606840788191817606061c1917b033a0a4c360408983da19fa005c0b103a23ad40fb928f1d0e07b40448a5f090a1b4c190800a8103003c0e884dd003a18cc40581810f8223ac04040f1838a5e5472c40b1801e074426e81a303ee0cdc10c804305ee124c4aa801d0d6a13f425d87db0f0a03c411f863306f61a3c16980b10322060404f40b1801e255410c82f7003a07dc11f86330d1e0b4c190809f0103074404080b1001508fe10385951cd50746007810d25822a2c007810d25823ad40e881ed1d0e019c60f8c290bde000461241d1801e0744086421d83da460c74341ed844a08f41188e771942025473541d9a582003a0e8d2c11491068e00791eb021906862b18a5f189617bc62e410d821a3ad2033c00f003a019a086cea503b206840b68eb123fe3a7a044c2b90d1a0cc475b406780ce55cc0ec4067801e019c2c585bd0b3e3ad40fb91eb27d20b5c96086372ff20aa40d1828d043a2b946508e7f17ce022473b831f1b263a5c6c080bd03da0cb4720408984560744044810c80cf003c8da8ca1047e47ac75a81f7066e0b5c9608d870c6e108c97384fd1cee460c1158e5911f653a48838383083e3a94bcc832100ce0edc2e18e411d2e28545208af906a6511211fd18503b108860ac821f860e4144112900c843b003c13d8107003a559210cc035010505660ac908f046e08c467f815ba36a0c1a0acc21f043a08646a391b521c504ce099900d04564142099c21d046e423a07cccff1a2a08946a340e782b6010a054c00f0a36000a049c0a905a101462ac81cf00e602fc07c802dac1604ca001c00f244e007462580030316297a001c00f12da489c00e8c4b01ce000c5fb82210aae073c614803501062e6452f8059009201445599179018e024c62c8655005a314cbca81c502ae334a073c00f0442073c01a80831292489c00e8c4b12da056452f82b5047e012439480c713b2279cbca80e68443003c01a8083244e0074625804314be03ec110423f801e00746258b9906b2024c629865518b105664b68159185108ee0e78a8a847347ac0074235825a5ac2116c4e520ad08864b08123056d08466c78ce102da561c581403d817600f206cc1370956036427d41c3838608840d98210844334e4699852b198108367f98d47023e3cc203bc07701050226404880d24361bfc106808929cd02465ed83510121086e2b189d6837f06fc00741fba09233bc0d7905082c305840fd41b1a28a06c46a34211836e3312104c1ef0d4d0816b5a896c8403088c47d41fd9e4e06bc79841fb82da34d20fcd08b035e423a0fbc6b7001d07d665c8b6a8237046c0b3c07302cd01060aa804083e7046c23241ed81c205120f2c6bd033502f631b869f017a26bc9dc41e3aa9e59bc53241e19842158c62941df801e0bb41bd80170116245c54383910da61b44102858b0b961ad48d78a22807b02fc01e41dd8b1a0e320eccca11d6a069475241cfa89e003a0dbcd3f0a56351207bc1b7188d02a61be8559017e01cc09980a901ee35da0e6ceaf1d7614ac72241c982aa25ca0e3c34520a206bc82441c39a96413c66341c183823f747f981a519a907060e081af0366336a0e0ccd3035a3f8a092c0db0dd206b40d98124837f57140989618800f320c0d28006837b571400741b98d6a003a0a9c9dd02a625a20b3c0b702cd06de0008b14836b04bc0c78a5a809b0fbc026410d87de0432079c3f101e506ce1fd80f283630fdc07941af87fa03ca0d6c41501e5)))) (q (q (ReplayFast.packedGroup 6 0x130c76c86830a3e05340198961006a13f448c80c7249a1e0c3ec84b900f100ce01a802b23fe000416b801d00ee3262015c01d000200d4056813b01320b5c020802b040e00cc35d86bd0c6a02bc20f4033806a081c2d9869f274500ae0fb801d015a04ec04c800105ae0104709841f231a034406a85bb00563bfc04a821f00020b5c2dd80950eae058c0268a1d006641241168eec809b408c6db90251dd240b48c5845109ca410c5f7402b815a04ec00e809900020b5c020841f231a03542dd8e1301a20ba43ab803502c602c434f85810d42025403080e5009a56448c580ff066a026c06280d3156a553c01580b3033e052c39987a90066408c8128d2f206100ce1128681201236cc019900681673d641128f5c80c318140c9814330da22ec19a83872f5e02cc03040d58eae00d435d86bd2e5502ce174822901aa02ca058c01d015a000404c82d7083e463409d80411c261d5c058819311761cdc1da8d9281ab045c77482251dc902c601a80b081a307dc8c68757006a02ac18f869f0da61cdc0c980b1acd60274a654095806a1652020c035038a040c02082db130e397c72680950462391a04cc0b101160e44ad2837b299e1b4403880c9013102c64b080ad027613f401a80b101a2028c63b813d018d034606a80ad0162595401a80ad0276040c0e2801d01a2025672f957f1c9a02541128e4881ab02b409d80350162040c0e2801d29be107c06880d501ae393472382311cbd035e000803518ee05a499489dc81ab0004ab940d1806a03f2058c0ad027602c420f40b392c200d41b040b18706000401a8757231a5cac35d8b57236a221c9bb931f2431002e01a80832c9a010c00594432b9502b602c8028815707dc18f8b770da101e609d804280e3078c36940418156010407e810300f2000400780ad04ca165403840ad858650da03cc0ad058601e2056c26505ae071472686e1169d02ae02080fd04ca040c47d891903d60b0c0e28071001e0b5c1418e4c80e3071413282071cca391c16b80010db65e52020c93312c2010c07e8083144207ac18087830de21f64a268b7d03b2012407381412032572c091869b13ba003c0208b4e803f021c0388465003e4e2403d40a7826e4bdcbd840a396fa26644ad408f838606bc0d6913d229614ac7c8408981764a62040c0b313f2289403cc2c714b5008e07080df0d49007e011801f028a0334084846480e3021c0f9406980f2031a031c077018e020c5af804280a7026c76b9334801724ec02940098ac6000a003c1b90016001c0028059099e0022003c00703ee002c00281b900d2018c1868305251a0482034c00b00b20022033c6d306321a92004c06900cd001e0dc8005001607dc02c806900ce133c0138007075e0f2c79f809c800f07dc02c806900ce133c013800f0a3e0f5c00481b5006a58448fb8ed901d2075c97b917b13121a7416b8b33000e27e40aa8ab6801300d40fb80591a8e133c1eb8027001e167cb08808f1db203a40eb92f722f62624828869d030e0b5c85b820d0012438a034c1610361019e6969131034a448a031c09d23f2075c09040279aba0c14982401d8002005e52d86e11441002e00596d903b2002c47d800b047200d40fb80050206384c0008a5b066e005c50882e11492522c021400b84720074002800b00c6009c0fb80ab02b233aa031c01d000a002c013804d83ee46d405582208057165404180c718da03da00ec00503ee00748da8239006a03fcb3580d701aa0c7c0448216803b00140058239004e00ac01a81f7003a5f94675831b020602742ca804d24f63b6420f404d83ee0c7c368804d0d7605fc05d855b0d0e07646628a65036e4a3c471404d870607dc18f831b2532020200ec217006a59aa007c01d001d00e601c800e808f028c007403f8a32003a015c02703ee5f946758d150462351a013c00f23d6009c01a80ff2cd6035c06a8e52804f009c0ac900d20a233ac112815a804f003c8f581f7061a009c96a80fe804f003c31b801d004e0e0c0fb830d258247ac01580f90672462c07f88870176142c04d80d70d4a0aa4aa7830f0b1a01ec00981e121c2456c112908c805746d40264027801e07dc18680628017003c00281f7008e002c013802b007e04cc186804d00c747ac081404d801e0a3c13d81f7061a0e0c02680ab2f7e146c76c8424809b003c00e91eb25824a3c186959123065cac4a880bb01ae0354b5980692a9e586419a858d00f60e4a01fc00f0056009c005800505ae000400e92c10372564453f800f03ee146c4a9807102b202b2015c00f004e002c0238005006a23ec0dc851b013a040c20f91f7011e034c06a96b3066a254c01582d724d2000400e97e7072652d41ee402b801e011c20f816304ca45ec1ee801d29b616bc2c6928f05ba37f40568669014200ac00994e70dea1bdc90d8703041e01b46e5402780c6002c83490e3045600140fb8337006a23ec0268163004e0e1c1908efd023e3ef40ca8173007e3dfc37a81a7019e1cbc90d814923fa2ec4041404d91f60714a748fbc804f41a486182b303ee23ec0b1804d26f2379c01f80270dea1bdc90d87032ad2082c0369029039648ca026c00f030a01347de851b0272437a026c035013a03fc6718a66807f4de46f3802729cd002e0078063000a07dc01f800b006a0c6c191831f1dfa019c861811f0a36) (q (ReplayFast.packedGroup 6 0x2400f80590006031c0e781b9099e0104004820516fa29241c48037031600fc0df8c1e8083016401dca65002b00ec00a9143035a34e201fc18b031e055404b403ba2b6352c0d7914a803f007c8ad912f02da450a00fc01f030606cc893401fa26e03cc8a5401b838a156400981cf253a0154039816502ce5f14bcc817302ee05d419a817914f21b0403286a102622e2422c8cf5003e23ec52d822700fe006a00ec125003a036a01cc6db125600fc021803b031e00d432185bd00722b4449c80eb009202342e380591a06329cb358216807300ec0208049031e023401f8035001e010c01d86490d8618f42e38b150092063c091803915f607bcba9875d00d50106324863d007224da01fc9330076063c0e78b7d02ae0124046403b806a190c31e8b950472615c0dc84fd001e010c5c7808312662da42c185dd046500e631386868033258400c4021804207da01bc1e903ed00ce4b082ba805f0c840fb402b92c23562011c9612031005e4b083008027004c01191d10d761a3c005401380464744003801703ee4634009978306364a34013c41f0051004e0098023001a00d410391d1231a33d4012c0072db1004e10a81c500464744012800b0d1a4c242e58012804705bc005401f800a007600e81b3035a327a00ecca7035e3aa200bd78d244d00560d981a51a89004eb59802303350036007800ba44e001e0dc81f700160034003831f008a02aa006c1f7001613bc77f400783ee002c0e7800d007e001c00984fb006a2aac01391ff002a071401d80b8802b07dc00581cf001a00fc00383df207e00dc05380351556009c8ff800100ee33d400b4013801a002c01f800705490036005803f0159001e009800b0b5e001cb5f82ed072205340ed8d96800f07dc00580130b5e00ac0068015006a5afc8fb82130b62007401f8059000204dc00381b5003e0374352900b1b2604b418d97832a160a7c0c680b9124a072200fc03f036a016425484eb019615140e1808f050e069404090d0800f07dc00580130b5e5afc0158137001a005401a91f70426007401f8059000e13ac00f86d3039a070c047831f023207e410090e2800f07dc00580130b5e5afc0158137006a47dc10985b1001a007401f8059039e0004361919d01ba1a94805812d06320c6ca85829f026a06340038147124a2dec64c815d02c6346c93790b6805707dc01b80b500cd00569c483ab009e02d46c9400d83ee0074005803f002601640e784dd006a180c98f87310b1a18a47668039042605348fb800d0056072c9e496db284a587cb78801501b206a4224811d278e028496484d502c6007c0178be700663e0c6cd8f1b1ef100ce06794b10e3e1c0c0378deb1b86381402b8e1c805f329c6a38d19191e340c69d8cc708de00bc088402b83ee1cc4005803f007216340a6800d263e00d476691f70426004c859801d00b2073c26e81ff03ba35c409a8265046a34dc980803724da027c09b81470142058c0038c8519320574017806d0e0a48aca58801f83fa32ea003c00b007e000447d807f0036001a00ec013001600fc0e7800105ae041c14893c9019602ac00f801d263e163431181352789007ebc1858b1b2500760fb800105ae4f24009800b007e01640e7805b063200a409a933a8027002c000958900260b5c6fe812d069618dc9e4808b1079004e005803f0002004c36984eb015604fc00b401383ee002c01f831f027e0072005c1f7003a00ac8ff801f0016004cac4804d00020b5c947834b0065004e00e802b23fe007c00580530082004c00080350076011c04e8ed907ba02ac3cc8fec80a707dc0009183009b33d418f8070808f007401591ff003e004c00580410076384c03881f7076e000418f804719ea1afc2ad8dfd2576043a01dc035038a040c01d404183ee0c84038400b8056004c28f801f23fe00740008035009a002c8c18dfd00a602ac4bc810500c2040c020896902d61b840dd4061801600046fe918305ae007401591ff003e004c28f804d006a45ec1c180bb257647dc0ce40538002460c16b80350d3e3b6454181910077000401a80410eb6214c2f786e90075010606b8e5f192a08dc723400b83ee007401591ff003e004c28f804d006a33d418f831b015659bc369928d1db2032406681090016027c02081c501860f72020c3830e25002e0fb801d003e00ac8ff8cf5063e00d400980ab1db21a7c24884fd0082384c38991750d7a188c005805a809b07dc01a8d63009a33d418f803901561b4c1a5951f1db2032406681e500810136ac4800105ae460c16e834b0c6e4f2405e80ab12fe022c131897900a60baa009c01f005647fc00e8001006a04ec26184cf099602ac67a809105720b5c8c1928f1bfa06044bc810512d231dc0b58155038e07bc4ee83d52b12536c4e1866900262592023c1f7000200d41c8831f19ea0b5c8c1818112f225a463b806913b900ceaa7807a803f00ac01a801f0986057c646401f806600ac01a851f00c21a7c1d680470e4a18e48d78203028a0a1c0438297003d011e4b080330056147c0308035075a01340f383b709fa011c05e80631232031c92687830fb231f403c40778002460c6fe819280c72584015851f00c200cc02683b7006a0eb402380630179018601a919d040616bc1e38d92809b384c0ef403383ce00ac1db803501ba50fc96a84910d46) (ReplayFast.packedGroup 5 0x1407b8043002e0efc5b44017803a06e432a84fd002d00760088b90803703dc00580050086048c008808317222da40dc865509fa2e4c00b80190c6626dc3438a21011218f40c583628033001402180ed00ea288200bc005172600445c88013112a010c0418a8103e2008c015968b01ca00644db8113018d00460088015801a03da008c009000e005404180fb00210056041801101d62932008c083004a0174041802503de200c007c785002d002602180058472016400f8011000a3c6400d855724ee4ba40078009047200a40e089dd0432054c16d81f103f5004600a8005003e004400d4015803e00b400e84d904725e8c002801f002a329200ec1b90472132c056401585da006a007c1b90472003c0178031002a1aec124868f230a009a00ac02f000a08e4014801b22f2005400e868d0cba0e7404f401d8d7a001432a801b0d0a00842e94015839e001401780310472003c00f802d09b25e8c08a8655000200a43478687230a19742be95c7003a349400a4031800a195400480350036155c474863103561192017c009003600bc2ab92770c624a1403e402f801206e400d802f099645e4042402f8472527c013402d847206e426780ac801300a400d855906fa00240cb80f50059002600d8151001100b600d800985da001400f8ca502e1001611c8059037208e400280290036073c01381c1099e001c5328015040a002400e80a3005e0a04bcc88c8800b08e401b81cf0062059c00d8165018200b40148027002a070405284cf2f32028c4b2801d02ae00ec0028039000201ec08d8d1a800b001469a91451c06063c025403b8756007c00d845b03ea571a01cc1cf014a00c401481c1005a5e540b29799004e133c01d4037839e00d4018816702ca00b4014801b025603bc0858027038202940d584cf12d25e640518965003a00da018c02d0052073c01e80e3090a00c40e080a32f2a25940ab8039229a451c0d68d3c807b073c003857c806f055c0978d1b228900b605b8029003e006c1be803d012602fc028819901c63b5a014c01b005a07142ac837d037204ec01484cf006e02fc3894037800e071400d81b9027600b400981cf253a553c00a837d0ab200a42678dfb25ee2764b198205001207846128129025e017a016c23900a9007e0de801f231a009a00fc01f037a009a00fc1b90276527c2628e290f7206f40e78073000e2994108801f043602a200dc0070472073c01b80b700e6016400d8003037200a4267803f007661b4016403f8372016401484cf039e0594bcc803b803a293200dc037039e0e4c205801a806f073c01b80550076000c004823a806f073c53280030476))) (q (ReplayFast.packedGroup 2 0x3c091818b006656e2007c005008607645be892d092612ec00787da800f001400e80f7000e002c3188013114a1e6416a8017076e410a003c00b000e03dc0418b69003226da003c01b000e004400f808900422e4400281d916fa010c0dc865509fa46fc3e891d316d22e649788b92804300147e880f6803f) (q (ReplayFast.packedGroup 1 0xd40028083002a002c00081d912da0024614820914bd000e01a800d000a002c00086db000500160028083008603dc01281ef001606e400084fd000e) (ReplayFast.packedGroup 0 0xd006a001436d800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38819 : (runProg 6 (evenMask 217) (s38819,get4 s38819 0) p38819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h48 h64 h66 h69 h76 h79 h84 h87 h91 h96 h99 h104 h112 h116 h122 h123 h125
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3782,(R Z7488 u116 116),(R u1 Z3 1)⟩,⟨(R (R Z913 u66 66) u84 84),(R Z5078 u84 84),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1827,(R (R Z5754 u48 48) u112 112),Z1827,Z1827⟩,⟨Z2691,(R Z7016 u99 99),Z2691,Z2691⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4286 u48 48) u112 112),Z7599,(R (R Z296 u66 66) u69 69)⟩,⟨Z1106,(R (R (R Z5240 u48 48) u96 96) u112 112),Z1106,Z1106⟩,⟨(R u71 Z2018 71),Z6718,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,(R Z7116 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R Z491 u66 66),(R (R Z4764 u76 76) u84 84),(R Z7753 u99 99),(R Z491 u66 66)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5402 u48 48) u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2245,Z6814,Z2245,Z2245⟩,⟨Z3372,Z7245,Z3372,Z3372⟩⟩,⟨⟨Z686,(R (R (R Z4914 u48 48) u84 84) u112 112),Z686,Z686⟩,⟨(R u126 Z1545 126),(R Z5622 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2507,Z6913,Z2507,Z2507⟩,⟨Z3568,Z7349,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,Z7512,(R u65 Z32 65)⟩,⟨Z975,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z975,Z975⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5797 u48 48) u112 112),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R Z2769 u125 125),Z7037,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z334,(R (R Z4487 u48 48) u112 112),(R Z7641 u116 116),Z334⟩,⟨Z1127,Z5282,Z1127,Z1127⟩,⟨(R u121 Z2115 121),(R Z6743 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),Z7149,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z552,(R Z4796 u76 76),(R (R Z7789 u104 104) u116 116),Z552⟩,⟨(R u91 Z1373 91),Z5532,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6846 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3425,(R Z7270 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),Z4951,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u64 Z1626 64),(R Z5643 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2576,Z6933,Z2576,Z2576⟩,⟨Z3635,Z7401,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3978 u76 76) u84 84),(R Z7541 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z994,(R Z5152 u84 84),Z994,Z994⟩,⟨(R Z1920 u69 69),Z5833,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2827,(R Z7063 u104 104),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4654 u48 48) u112 112),(R Z7698 u99 99),(R u71 Z368 71)⟩,⟨Z1191,(R (R Z5333 u48 48) u112 112),Z1191,Z1191⟩,⟨Z2163,(R Z6772 u99 99),Z2163,Z2163⟩,⟨(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),Z7176,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z572,(R Z4841 u76 76),(R (R Z7823 u99 99) u104 104),Z572⟩,⟨Z1409,(R (R Z5567 u48 48) u112 112),Z1409,Z1409⟩,⟨Z2334,(R Z6872 u116 116),Z2334,Z2334⟩,⟨Z3458,Z7295,Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z4995 u48 48) u112 112),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1734,(R (R Z5680 u48 48) u112 112),Z1734,Z1734⟩,⟨Z2620,Z6958,Z2620,Z2620⟩,⟨Z3677,(R Z7442 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4155 u84 84),Z7578,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u69 69),(R Z5178 u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1972 u104 104),Z5854,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2862,Z7082,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z431 65),(R Z4739 u76 76),(R Z7724 u104 104),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z5376,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z6795,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7200 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4881 u76 76),(R Z7851 u116 116),(R (R Z651 u69 69) u79 79)⟩,⟨Z1476,(R Z5594 u96 96),Z1476,Z1476⟩,⟨Z2412,Z6893,Z2412,Z2412⟩,⟨Z3515,(R Z7315 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5038 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,Z5702,Z1773,Z1773⟩,⟨Z2672,Z6983,Z2672,Z2672⟩,⟨Z3733,(R Z7471 u99 99),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3793,(R Z7494 u99 99),(R u1 Z7 1)⟩,⟨Z917,(R Z5085 u84 84),Z917,Z917⟩,⟨Z1831,(R (R Z5770 u48 48) u112 112),Z1831,Z1831⟩,⟨(R (R Z2741 u54 54) u61 61),Z7023,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4303,(R (R Z7613 u99 99) u104 104),(R u7 Z305 7)⟩,⟨Z1110,(R Z5244 u96 96),Z1110,Z1110⟩,⟨(R Z2052 u48 48),(R Z6724 u99 99),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7124,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4774 u76 76),(R Z7760 u104 104),(R Z514 u27 27)⟩,⟨Z1325,(R Z5510 u96 96),Z1325,Z1325⟩,⟨Z2252,Z6823,Z2252,Z2252⟩,⟨Z3378,Z7253,Z3378,Z3378⟩⟩,⟨⟨Z691,Z4927,Z691,Z691⟩,⟨Z1557,(R Z5626 u96 96),Z1557,Z1557⟩,⟨(R u57 Z2522 57),Z6920,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3591,(R Z7360 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3837,(R Z7517 u104 104),(R u1 Z37 1)⟩,⟨Z979,(R (R Z5124 u84 84) u96 96),Z979,Z979⟩,⟨Z1879,(R (R Z5801 u48 48) u112 112),Z1879,Z1879⟩,⟨(R u126 Z2803 126),Z7043,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4543,(R Z7650 u116 116),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5290,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z6749,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),(R (R Z7156 u99 99) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z556,(R Z4824 u76 76),(R (R Z7801 u99 99) u116 116),Z556⟩,⟨(R u91 Z1381 91),Z5540,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2295,(R Z6856 u99 99),Z2295,Z2295⟩,⟨Z3433,(R Z7278 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4972 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5648 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6939 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,Z7412,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4021 u48 48) u76 76) u112 112),(R (R Z7550 u99 99) u116 116),Z161⟩,⟨Z1038,(R (R (R Z5158 u48 48) u84 84) u112 112),Z1038,Z1038⟩,⟨Z1924,(R (R Z5841 u48 48) u112 112),Z1924,Z1924⟩,⟨Z2836,Z7069,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4666 u48 48) u112 112),(R Z7705 u99 99),(R u1 Z392 1)⟩,⟨Z1200,(R Z5340 u96 96),Z1200,Z1200⟩,⟨Z2171,Z6779,Z2171,Z2171⟩,⟨(R u64 Z3221 64),(R Z7183 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z620,(R Z4857 u76 76),(R (R Z7828 u99 99) u116 116),Z620⟩,⟨Z1413,(R (R Z5571 u48 48) u112 112),Z1413,Z1413⟩,⟨(R Z2344 u125 125),(R Z6879 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3472,Z7299,Z3472,Z3472⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R Z5014 u48 48) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1743,(R (R Z5688 u48 48) u112 112),Z1743,Z1743⟩,⟨Z2634,Z6965,Z2634,Z2634⟩,⟨Z3691,Z7449,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z265,(R Z4170 u84 84),(R Z7583 u104 104),Z265⟩,⟨Z1079,(R Z5185 u84 84),Z1079,Z1079⟩,⟨(R Z1976 u104 104),Z5861,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2874 u87 87),Z7086,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z453,(R Z4746 u76 76),(R Z7728 u116 116),Z453⟩,⟨(R u121 Z1270 121),Z5380,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,Z6800,Z2212,Z2212⟩,⟨Z3321,Z7204,Z3321,Z3321⟩⟩,⟨⟨Z657,(R (R (R Z4886 u48 48) u76 76) u112 112),Z657,Z657⟩,⟨Z1485,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1485,Z1485⟩,⟨(R Z2423 u48 48),Z6897,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3527,(R Z7330 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z873,Z5045,Z873,Z873⟩,⟨Z1789,(R (R Z5710 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2676,Z6988,Z2676,Z2676⟩,⟨Z3741,Z7475,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R Z7499 u116 116),(R u1 Z15 1)⟩,⟨(R Z942 u27 27),(R (R (R Z5108 u48 48) u84 84) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1835,Z5777,Z1835,Z1835⟩,⟨Z2749,(R Z7027 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z314 7),(R Z4427 u96 96),(R Z7626 u104 104),(R u7 Z314 7)⟩,⟨Z1115,(R (R Z5261 u48 48) u112 112),Z1115,Z1115⟩,⟨Z2083,Z6731,Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z7133,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4779 u76 76),Z7765,(R Z519 u27 27)⟩,⟨(R Z1336 u122 122),(R Z5515 u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2262,(R Z6832 u99 99),Z2262,Z2262⟩,⟨Z3385,(R Z7260 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z696,Z4940,Z696,Z696⟩,⟨(R u91 Z1592 91),(R (R (R Z5633 u48 48) u96 96) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2542 121),(R Z6925 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,(R (R Z7381 u99 99) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,Z7521,(R u1 Z41 1)⟩,⟨Z983,(R (R (R Z5131 u48 48) u84 84) u112 112),Z983,Z983⟩,⟨Z1899,(R (R Z5817 u48 48) u112 112),Z1899,Z1899⟩,⟨(R u126 Z2812 126),Z7050,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4575,(R (R Z7671 u99 99) u116 116),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R (R Z5296 u48 48) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,Z6754,Z2131,Z2131⟩,⟨Z3091,(R Z7163 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z560,(R (R Z4830 u76 76) u96 96),(R (R Z7810 u104 104) u116 116),Z560⟩,⟨(R (R u91 Z1391 91) u123 123),Z5548,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6861 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,(R (R Z7285 u104 104) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R Z4979 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5652 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,(R Z6944 u116 116),Z2605,Z2605⟩,⟨Z3661,Z7419,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z166,Z4058,(R (R Z7559 u104 104) u116 116),Z166⟩,⟨Z1049,(R Z5167 u84 84),Z1049,Z1049⟩,⟨Z1937,(R (R Z5845 u48 48) u112 112),Z1937,Z1937⟩,⟨Z2848,Z7073,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z415 65),Z4683,(R (R Z7713 u99 99) u104 104),(R u65 Z415 65)⟩,⟨Z1207,(R Z5349 u96 96),Z1207,Z1207⟩,⟨Z2180,Z6785,Z2180,Z2180⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7191,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z631,(R Z4863 u76 76),(R (R Z7835 u104 104) u116 116),Z631⟩,⟨Z1447,Z5582,Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z6885,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,Z7303,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),Z5018,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,(R (R Z5692 u48 48) u112 112),Z1750,Z1750⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),Z6973,(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,⟨Z3707,Z7457,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z270,Z4206,Z7589,Z270⟩,⟨(R (R Z1098 u30 30) u54 54),Z5200,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5868,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,Z7096,Z2878,Z2878⟩⟩,⟨⟨Z462,(R Z4750 u76 76),(R Z7732 u116 116),Z462⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5390 u48 48) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2228,Z6805,Z2228,Z2228⟩,⟨Z3337,(R Z7222 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4892 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1496 u125 125),(R Z5607 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2439,Z6902,Z2439,Z2439⟩,⟨Z3534,Z7335,Z3534,Z3534⟩⟩,⟨⟨Z882,(R Z5063 u84 84),Z882,Z882⟩,⟨Z1819,Z5727,Z1819,Z1819⟩,⟨Z2680,(R Z6996 u104 104),Z2680,Z2680⟩,⟨Z3754,(R Z7480 u104 104),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3809,Z7506,(R u65 Z25 65)⟩,⟨Z971,(R (R Z5115 u84 84) u96 96),Z971,Z971⟩,⟨Z1859,Z5786,Z1859,Z1859⟩,⟨Z2761,(R Z7032 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4443 u48 48) u96 96) u112 112),(R Z7636 u99 99),(R u71 Z319 71)⟩,⟨Z1123,Z5274,Z1123,Z1123⟩,⟨(R u57 Z2099 57),Z6735,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2946 57),Z7141,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z548,(R (R (R Z4792 u48 48) u76 76) u112 112),(R Z7774 u116 116),Z548⟩,⟨(R u91 Z1368 91),(R Z5520 u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2276,(R Z6837 u116 116),Z2276,Z2276⟩,⟨Z3413,Z7264,Z3413,Z3413⟩⟩,⟨⟨Z702,Z4947,Z702,Z702⟩,⟨Z1614,(R (R (R Z5637 u48 48) u96 96) u112 112),Z1614,Z1614⟩,⟨(R u121 Z2550 121),Z6929,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,(R (R Z7390 u104 104) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,Z7530,(R u7 (R u1 Z89 1) 7)⟩,⟨Z987,(R Z5136 u84 84),Z987,Z987⟩,⟨Z1909,(R (R Z5821 u48 48) u112 112),Z1909,Z1909⟩,⟨(R u126 Z2818 126),Z7059,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4623 u48 48) u112 112),(R Z7683 u116 116),(R u71 Z362 71)⟩,⟨Z1182,Z5308,Z1182,Z1182⟩,⟨(R (R Z2157 u46 46) u58 58),Z6761,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3120 u122 122) u123 123) u128 128),(R Z7168 u116 116),(R (R (R Z3120 u122 122) u123 123) u128 128),(R (R (R Z3120 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z564,(R (R Z4835 u76 76) u96 96),(R (R Z7818 u99 99) u104 104),Z564⟩,⟨Z1405,Z5556,Z1405,Z1405⟩,⟨Z2325,(R Z6866 u99 99),Z2325,Z2325⟩,⟨Z3449,(R Z7290 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z779,(R Z4985 u96 96),Z779,Z779⟩,⟨Z1723,(R (R Z5665 u48 48) u112 112),Z1723,Z1723⟩,⟨(R Z2611 u122 122),(R Z6952 u99 99),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3670,Z7430,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R Z4123 u84 84),(R Z7566 u116 116),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z1067,(R (R (R Z5174 u48 48) u84 84) u112 112),Z1067,Z1067⟩,⟨Z1956,(R (R Z5849 u48 48) u112 112),Z1956,Z1956⟩,⟨Z2854,(R Z7077 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4733 u76 76) u84 84),(R Z7717 u99 99),(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5366 u48 48) u112 112),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2187 u122 122),Z6790,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7196,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4867 u76 76),(R Z7845 u104 104),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5590 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z6889,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,Z7307,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),Z5026,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u66 66),Z5698,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2668,Z6979,Z2668,Z2668⟩,⟨Z3713,Z7465,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z289,Z4239,Z7593,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5222 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6713,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z2887 64),(R Z7105 u116 116),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z485,(R (R Z4760 u76 76) u84 84),(R (R Z7749 u99 99) u104 104),Z485⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5398 u48 48) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2240 u99 99) u123 123),Z6809,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3353,Z7239,Z3353,Z3353⟩⟩,⟨⟨Z682,(R Z4901 u76 76),Z682,Z682⟩,⟨(R u126 Z1533 126),(R Z5614 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6908,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3551,(R Z7341 u116 116),Z3551,Z3551⟩⟩,⟨⟨Z897,(R Z5068 u84 84),Z897,Z897⟩,⟨Z1823,Z5741,Z1823,Z1823⟩,⟨Z2684,Z7003,Z2684,Z2684⟩,⟨Z3775,(R Z7484 u116 116),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,Z7490,(R u1 Z4 1)⟩,⟨(R (R Z914 u66 66) u84 84),(R Z5080 u84 84),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1828,(R (R Z5761 u48 48) u112 112),Z1828,Z1828⟩,⟨Z2719,(R (R Z7017 u99 99) u104 104),Z2719,Z2719⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4287 u48 48) u112 112),(R Z7603 u116 116),(R Z297 u69 69)⟩,⟨Z1107,(R Z5241 u96 96),Z1107,Z1107⟩,⟨(R u71 Z2019 71),Z6719,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z2898 64),Z7119,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R (R Z4766 u76 76) u84 84),(R Z7757 u116 116),(R (R Z492 u66 66) u76 76)⟩,⟨Z1316,Z5406,Z1316,Z1316⟩,⟨Z2246,(R Z6816 u116 116),Z2246,Z2246⟩,⟨Z3373,(R Z7246 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z687,(R Z4916 u84 84),Z687,Z687⟩,⟨(R u126 Z1546 126),(R Z5623 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),(R Z6915 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,(R Z7351 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,Z7514,(R u65 Z33 65)⟩,⟨Z976,(R (R Z5121 u84 84) u96 96),Z976,Z976⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R Z5798 u48 48) u112 112),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R Z2770 u125 125),Z7038,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4494,Z7646,(R u7 Z335 7)⟩,⟨Z1128,Z5283,Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z6744,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),(R Z7152 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z553,(R Z4797 u76 76),(R (R Z7798 u99 99) u104 104),Z553⟩,⟨(R u91 Z1375 91),Z5533,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2292 u76 76),Z6848,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3427,(R (R Z7273 u99 99) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),(R Z4966 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5644 u96 96),Z1659,Z1659⟩,⟨(R (R Z2581 u54 54) u58 58),Z6934,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3641,(R Z7406 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3983 u76 76),(R Z7544 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z996,(R Z5153 u84 84),Z996,Z996⟩,⟨(R Z1921 u69 69),(R (R Z5838 u48 48) u112 112),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2830,Z7064,Z2830,Z2830⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4655 u48 48) u112 112),(R Z7700 u104 104),(R Z386 u104 104)⟩,⟨Z1193,Z5337,Z1193,Z1193⟩,⟨Z2164,Z6773,Z2164,Z2164⟩,⟨Z3211,Z7177,Z3211,Z3211⟩⟩,⟨⟨Z599,(R (R (R Z4842 u48 48) u76 76) u112 112),(R (R Z7824 u99 99) u104 104),Z599⟩,⟨Z1410,(R (R Z5568 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2336,(R Z6874 u104 104),Z2336,Z2336⟩,⟨Z3469,Z7296,Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R (R Z5005 u48 48) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1735,Z5682,Z1735,Z1735⟩,⟨Z2623,Z6959,Z2623,Z2623⟩,⟨Z3679,Z7443,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4162 u48 48) u84 84) u112 112),Z7579,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5180 u84 84),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R Z1973 u104 104),Z5855,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2863,Z7083,Z2863,Z2863⟩⟩,⟨⟨Z436,(R Z4742 u76 76),(R (R Z7725 u104 104) u116 116),Z436⟩,⟨(R u57 Z1244 57),Z5377,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,Z6796,Z2198,Z2198⟩,⟨Z3317,Z7201,Z3317,Z3317⟩⟩,⟨⟨Z652,(R (R (R Z4883 u48 48) u76 76) u112 112),(R Z7852 u116 116),Z652⟩,⟨Z1478,(R Z5595 u96 96),Z1478,Z1478⟩,⟨Z2413,(R Z6894 u99 99),Z2413,Z2413⟩,⟨Z3517,Z7320,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5039 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1779,Z5704,Z1779,Z1779⟩,⟨Z2673,(R Z6985 u99 99),Z2673,Z2673⟩,⟨Z3737,(R (R Z7472 u99 99) u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,Z7495,(R u1 Z12 1)⟩,⟨(R Z938 u27 27),(R Z5086 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1832,(R (R Z5771 u48 48) u112 112),Z1832,Z1832⟩,⟨(R (R Z2743 u54 54) u61 61),Z7024,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4387,(R (R Z7616 u99 99) u116 116),(R u7 Z308 7)⟩,⟨Z1112,(R Z5245 u96 96),Z1112,Z1112⟩,⟨Z2053,Z6725,Z2053,Z2053⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7126 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z515,(R Z4775 u76 76),(R (R Z7761 u104 104) u116 116),Z515⟩,⟨Z1326,(R Z5511 u96 96),Z1326,Z1326⟩,⟨Z2256,(R Z6827 u116 116),Z2256,Z2256⟩,⟨Z3380,(R Z7255 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z692,(R (R Z4930 u48 48) u112 112),Z692,Z692⟩,⟨(R Z1574 u27 27),(R Z5627 u96 96),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2535 121),Z6922,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z7366,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3839,Z7518,(R u1 Z38 1)⟩,⟨Z980,(R (R Z5125 u84 84) u96 96),Z980,Z980⟩,⟨Z1893,Z5805,Z1893,Z1893⟩,⟨(R u126 Z2806 126),Z7044,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4562 u48 48) u112 112),(R Z7653 u99 99),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R (R Z5292 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z6750,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3030 57),(R Z7157 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z557,(R (R Z4826 u76 76) u96 96),Z7807,Z557⟩,⟨(R u91 Z1384 91),Z5542,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2310,Z6857,Z2310,Z2310⟩,⟨Z3437,Z7279,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),Z4976,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z5649 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6940,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3647,Z7413,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4022 u48 48) u76 76) u112 112),(R Z7552 u104 104),Z162⟩,⟨Z1041,(R Z5161 u84 84),Z1041,Z1041⟩,⟨Z1925,(R (R Z5842 u48 48) u112 112),Z1925,Z1925⟩,⟨Z2838,Z7070,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4667 u48 48) u112 112),Z7708,(R u1 Z395 1)⟩,⟨Z1203,(R Z5341 u96 96),Z1203,Z1203⟩,⟨Z2173,Z6780,Z2173,Z2173⟩,⟨Z3231,Z7184,Z3231,Z3231⟩⟩,⟨⟨Z621,(R Z4860 u76 76),(R (R Z7830 u99 99) u116 116),Z621⟩,⟨Z1414,Z5575,Z1414,Z1414⟩,⟨(R Z2345 u125 125),(R Z6881 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3475,(R Z7300 u99 99),Z3475,Z3475⟩⟩,⟨⟨Z811,Z5015,Z811,Z811⟩,⟨Z1744,(R (R Z5689 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2652,(R Z6966 u104 104),Z2652,Z2652⟩,⟨Z3692,Z7450,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z267,(R Z4179 u84 84),Z7584,Z267⟩,⟨Z1082,(R Z5188 u84 84),Z1082,Z1082⟩,⟨Z1977,Z5864,Z1977,Z1977⟩,⟨(R Z2875 u87 87),(R Z7090 u104 104),(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨Z456,(R Z4747 u76 76),Z7729,Z456⟩,⟨(R u121 Z1271 121),Z5381,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R Z6801 u104 104),Z2216,Z2216⟩,⟨Z3322,(R Z7210 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z663,(R (R (R Z4887 u48 48) u76 76) u112 112),Z663,Z663⟩,⟨Z1487,(R Z5602 u96 96),Z1487,Z1487⟩,⟨(R Z2425 u48 48),Z6898,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3530,Z7332,Z3530,Z3530⟩⟩,⟨⟨Z875,Z5052,Z875,Z875⟩,⟨Z1790,Z5715,Z1790,Z1790⟩,⟨Z2677,(R Z6990 u116 116),Z2677,Z2677⟩,⟨Z3750,(R Z7477 u116 116),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,Z7500,(R u1 Z16 1)⟩,⟨(R Z943 u27 27),(R Z5109 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1836,Z5780,Z1836,Z1836⟩,⟨Z2755,(R (R Z7029 u104 104) u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z315 7),(R Z4435 u96 96),(R Z7628 u116 116),(R u7 Z315 7)⟩,⟨Z1118,Z5266,Z1118,Z1118⟩,⟨(R u57 Z2086 57),Z6732,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),(R Z7135 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4782 u76 76),Z7767,(R u91 Z535 91)⟩,⟨(R Z1337 u122 122),(R Z5516 u96 96),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2267 u48 48),Z6833,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3386,Z7261,Z3386,Z3386⟩⟩,⟨⟨Z699,Z4944,Z699,Z699⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z5634 u48 48) u96 96) u112 112),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u121 Z2544 121),Z6926,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3608,Z7385,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,Z7525,(R u1 Z42 1)⟩,⟨Z984,(R Z5132 u84 84),Z984,Z984⟩,⟨Z1902,(R (R Z5818 u48 48) u112 112),Z1902,Z1902⟩,⟨(R u126 Z2813 126),(R Z7051 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4594 u48 48) u112 112),(R Z7672 u99 99),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R (R Z5297 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z6757 u99 99),Z2136,Z2136⟩,⟨(R Z3095 u58 58),(R Z7164 u104 104),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z561,(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112),(R Z7811 u104 104),Z561⟩,⟨(R (R u91 Z1392 91) u123 123),Z5549,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6863 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,(R Z7286 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z758,(R Z4981 u96 96),Z758,Z758⟩,⟨(R u65 Z1704 65),(R (R Z5656 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6946,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3663,Z7420,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4082,(R Z7560 u104 104),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1054,(R Z5168 u84 84),Z1054,Z1054⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5846 u48 48) u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2850,Z7074,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z418 65),Z4711,(R Z7714 u99 99),(R u65 Z418 65)⟩,⟨Z1224,Z5353,Z1224,Z1224⟩,⟨(R Z2183 u122 122),(R Z6786 u99 99),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7192,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z632,(R Z4864 u76 76),(R Z7838 u116 116),Z632⟩,⟨Z1459,Z5585,Z1459,Z1459⟩,⟨(R u126 Z2382 126),Z6886,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3500,Z7304,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),Z5019,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,Z5693,Z1752,Z1752⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),(R Z6975 u99 99),(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,⟨Z3708,(R Z7459 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z271,Z4211,(R Z7590 u99 99),Z271⟩,⟨(R Z1099 u54 54),(R (R Z5201 u48 48) u112 112),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1987 7),Z5869,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2884,Z7097,Z2884,Z2884⟩⟩,⟨⟨Z472,(R (R Z4751 u76 76) u84 84),(R Z7741 u99 99),Z472⟩,⟨(R u121 Z1279 121),Z5392,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2236 u99 99) u123 123),Z6806,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3341,Z7223,Z3341,Z3341⟩⟩,⟨⟨Z679,(R Z4895 u76 76),Z679,Z679⟩,⟨(R Z1497 u125 125),(R Z5608 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2441,Z6903,Z2441,Z2441⟩,⟨Z3545,(R Z7336 u99 99),Z3545,Z3545⟩⟩,⟨⟨Z887,(R Z5064 u84 84),Z887,Z887⟩,⟨Z1820,(R (R Z5734 u48 48) u112 112),Z1820,Z1820⟩,⟨Z2681,Z6997,Z2681,Z2681⟩,⟨Z3756,(R (R Z7481 u104 104) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R Z7507 u104 104),(R u65 Z26 65)⟩,⟨Z972,(R (R Z5116 u84 84) u96 96),Z972,Z972⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R Z5789 u48 48) u112 112),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2764,Z7033,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z322 71),(R Z4455 u96 96),Z7637,(R u71 Z322 71)⟩,⟨Z1124,Z5275,Z1124,Z1124⟩,⟨(R u57 Z2100 57),Z6737,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2947 57),(R Z7143 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z549,(R Z4793 u76 76),(R (R Z7777 u99 99) u104 104),Z549⟩,⟨(R u91 Z1369 91),Z5522,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2282,(R Z6841 u99 99),Z2282,Z2282⟩,⟨Z3415,(R Z7265 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z703,Z4948,Z703,Z703⟩,⟨(R u64 Z1616 64),(R Z5640 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2551 121),(R Z6930 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,(R Z7393 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R Z7534 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z988,(R (R (R Z5141 u48 48) u84 84) u112 112),Z988,Z988⟩,⟨Z1911,(R (R Z5822 u48 48) u112 112),Z1911,Z1911⟩,⟨Z2821,Z7060,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z363 71),Z4635,(R Z7690 u99 99),(R u71 Z363 71)⟩,⟨Z1183,Z5309,Z1183,Z1183⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6762 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R Z7170 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z565,(R (R Z4836 u76 76) u96 96),(R Z7819 u99 99),Z565⟩,⟨Z1406,(R (R Z5559 u48 48) u112 112),Z1406,Z1406⟩,⟨Z2326,(R (R Z6867 u99 99) u116 116),Z2326,Z2326⟩,⟨Z3451,(R Z7292 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R Z780 u48 48),(R Z4988 u96 96),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1724,Z5669,Z1724,Z1724⟩,⟨(R (R Z2612 u116 116) u122 122),Z6953,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3671,(R Z7437 u99 99),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R Z4127 u84 84),Z7568,(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5175 u48 48) u84 84) u112 112),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1957,(R (R Z5850 u48 48) u112 112),Z1957,Z1957⟩,⟨Z2856,Z7078,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z427 65),(R Z4734 u76 76),Z7719,(R u65 Z427 65)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5371,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R Z2188 u122 122),(R Z6791 u116 116),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7197 u104 104),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z4869 u48 48) u76 76) u112 112),(R (R Z7846 u104 104) u116 116),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5591 u48 48) u96 96) u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6890,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,Z7308,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5029 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u66 66),Z5699,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2669,(R Z6980 u116 116),Z2669,Z2669⟩,⟨Z3715,(R Z7468 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z293,Z4243,Z7594,Z293⟩,⟨Z1103,(R (R Z5228 u48 48) u112 112),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6715,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,Z7107,Z2888,Z2888⟩⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),(R Z7750 u99 99),(R (R Z487 u66 66) u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5399 u48 48) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z6811 u99 99),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3355,Z7242,Z3355,Z3355⟩⟩,⟨⟨Z683,(R Z4905 u84 84),Z683,Z683⟩,⟨(R u126 Z1535 126),(R Z5615 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6909,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3563,Z7342,Z3563,Z3563⟩⟩,⟨⟨Z899,(R Z5070 u84 84),Z899,Z899⟩,⟨Z1824,Z5745,Z1824,Z1824⟩,⟨Z2685,(R Z7004 u104 104),Z2685,Z2685⟩,⟨Z3776,Z7485,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,Z7491,(R u1 Z5 1)⟩,⟨(R Z915 u66 66),(R (R (R Z5081 u48 48) u84 84) u112 112),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1829,(R (R Z5768 u48 48) u112 112),Z1829,Z1829⟩,⟨Z2735,(R (R Z7020 u99 99) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4291,(R Z7605 u99 99),(R (R Z298 u66 66) u69 69)⟩,⟨Z1108,(R Z5242 u96 96),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z6720,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2908,(R Z7121 u99 99),Z2908,Z2908⟩⟩,⟨⟨Z493,(R (R Z4767 u76 76) u84 84),Z7758,Z493⟩,⟨Z1317,Z5409,Z1317,Z1317⟩,⟨Z2250,Z6817,Z2250,Z2250⟩,⟨Z3375,Z7247,Z3375,Z3375⟩⟩,⟨⟨Z689,(R Z4918 u84 84),Z689,Z689⟩,⟨(R Z1547 u96 96),(R Z5624 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u57 Z2512 57),Z6918,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,(R Z7355 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3830,(R Z7515 u99 99),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z977,(R (R Z5122 u84 84) u96 96),Z977,Z977⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5799 u48 48) u112 112),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2771 u125 125),Z7040,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4499,Z7648,(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z5287,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6745,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z7153 u99 99) u104 104),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z554,(R Z4798 u76 76),(R Z7799 u99 99),Z554⟩,⟨(R u91 Z1378 91),(R (R Z5535 u48 48) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6849 u99 99),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3428,(R Z7275 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),Z4967,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5646 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6937,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3642,Z7407,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4007 u76 76),Z7545,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z5155 u84 84),Z1023,Z1023⟩,⟨(R Z1922 u69 69),(R (R Z5839 u48 48) u112 112),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2832,(R Z7066 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z387,(R (R Z4659 u48 48) u112 112),Z7701,Z387⟩,⟨Z1195,Z5338,Z1195,Z1195⟩,⟨Z2166,(R Z6774 u104 104),Z2166,Z2166⟩,⟨(R u64 Z3219 64),Z7179,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z609,(R (R (R Z4852 u48 48) u76 76) u112 112),(R (R (R Z7825 u99 99) u104 104) u116 116),Z609⟩,⟨Z1411,(R (R Z5569 u48 48) u112 112),Z1411,Z1411⟩,⟨Z2339,(R Z6875 u104 104),Z2339,Z2339⟩,⟨Z3470,Z7297,Z3470,Z3470⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),Z5006,(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1740,Z5684,Z1740,Z1740⟩,⟨Z2625,Z6960,Z2625,Z2625⟩,⟨Z3689,Z7445,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4163 u48 48) u84 84) u112 112),(R Z7581 u99 99),Z247⟩,⟨Z1076,(R Z5181 u84 84),Z1076,Z1076⟩,⟨(R Z1974 u104 104),Z5858,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2865,Z7084,Z2865,Z2865⟩⟩,⟨⟨Z440,(R (R (R Z4744 u48 48) u76 76) u112 112),(R Z7726 u104 104),Z440⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5378,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2207,Z6798,Z2207,Z2207⟩,⟨Z3318,Z7202,Z3318,Z3318⟩⟩,⟨⟨Z653,(R (R (R Z4884 u48 48) u76 76) u112 112),Z653,Z653⟩,⟨Z1479,(R Z5596 u96 96),Z1479,Z1479⟩,⟨Z2418,Z6895,Z2418,Z2418⟩,⟨Z3519,Z7322,Z3519,Z3519⟩⟩,⟨⟨Z859,(R (R Z5040 u48 48) u112 112),Z859,Z859⟩,⟨Z1787,Z5705,Z1787,Z1787⟩,⟨Z2674,Z6986,Z2674,Z2674⟩,⟨Z3738,(R Z7473 u99 99),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,(R Z7496 u104 104),(R u1 Z13 1)⟩,⟨Z940,(R (R Z5102 u84 84) u96 96),Z940,Z940⟩,⟨Z1833,(R (R Z5772 u48 48) u112 112),Z1833,Z1833⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7025 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4399,(R Z7624 u104 104),(R u7 Z309 7)⟩,⟨Z1113,(R Z5246 u96 96),Z1113,Z1113⟩,⟨(R Z2054 u48 48),(R Z6726 u104 104),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7127,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4777 u48 48) u76 76) u112 112),(R Z7762 u104 104),(R Z517 u27 27)⟩,⟨Z1328,(R Z5513 u96 96),Z1328,Z1328⟩,⟨Z2257,Z6829,Z2257,Z2257⟩,⟨Z3382,(R Z7258 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z693,Z4935,Z693,Z693⟩,⟨(R Z1578 u27 27),(R Z5629 u96 96),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2538 121),Z6923,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3594,(R Z7377 u99 99),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3840,Z7519,(R u1 Z39 1)⟩,⟨Z981,(R (R Z5126 u84 84) u96 96),Z981,Z981⟩,⟨Z1894,Z5814,Z1894,Z1894⟩,⟨(R u126 Z2807 126),(R Z7048 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4563 u48 48) u112 112),Z7656,(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R (R Z5294 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6751,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R Z7158 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z558,(R (R Z4828 u76 76) u96 96),(R Z7808 u104 104),Z558⟩,⟨(R (R u91 Z1389 91) u123 123),Z5543,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6858 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3439,(R Z7281 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z722 7),Z4977,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z5650 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2593,(R Z6941 u104 104),Z2593,Z2593⟩,⟨Z3649,Z7417,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4023 u48 48) u76 76) u112 112),Z7554,Z163⟩,⟨Z1044,(R Z5162 u84 84),Z1044,Z1044⟩,⟨Z1928,(R (R Z5843 u48 48) u112 112),Z1928,Z1928⟩,⟨Z2843,Z7071,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4671 u48 48) u112 112),Z7709,(R u1 Z396 1)⟩,⟨Z1205,(R Z5344 u96 96),Z1205,Z1205⟩,⟨Z2175,Z6782,Z2175,Z2175⟩,⟨Z3257,(R Z7186 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z623,(R (R (R Z4861 u48 48) u76 76) u112 112),(R (R Z7832 u99 99) u116 116),Z623⟩,⟨(R u91 Z1424 91),Z5578,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2346 u125 125),(R Z6883 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3489,Z7301,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),Z5016,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,(R (R Z5690 u48 48) u112 112),Z1746,Z1746⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),(R Z6969 u116 116),(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,⟨Z3694,(R Z7451 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z268,Z4199,(R Z7586 u116 116),Z268⟩,⟨Z1088,(R Z5190 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5866,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2876 u87 87),Z7092,(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨Z459,(R Z4748 u76 76),(R Z7730 u116 116),Z459⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5383 u48 48) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2219,Z6802,Z2219,Z2219⟩,⟨Z3326,(R Z7213 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4888 u48 48) u76 76) u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1490,(R Z5605 u96 96),Z1490,Z1490⟩,⟨(R Z2426 u48 48),(R Z6899 u116 116),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3531,Z7333,Z3531,Z3531⟩⟩,⟨⟨Z877,(R Z5059 u84 84),Z877,Z877⟩,⟨Z1791,Z5717,Z1791,Z1791⟩,⟨Z2678,Z6991,Z2678,Z2678⟩,⟨Z3752,Z7478,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,Z7502,(R u1 Z17 1)⟩,⟨(R u91 Z958 91),(R Z5110 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1837,Z5781,Z1837,Z1837⟩,⟨Z2757,(R Z7030 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4441 u48 48) u96 96) u112 112),(R Z7632 u116 116),(R u7 Z316 7)⟩,⟨Z1119,Z5268,Z1119,Z1119⟩,⟨(R u57 Z2089 57),Z6733,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),Z7137,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4787 u76 76),(R Z7768 u116 116),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1338 u122 122),(R Z5518 u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2270,(R Z6834 u104 104),Z2270,Z2270⟩,⟨Z3388,Z7262,Z3388,Z3388⟩⟩,⟨⟨Z700,(R (R Z4945 u48 48) u112 112),Z700,Z700⟩,⟨Z1611,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1611,Z1611⟩,⟨(R u121 Z2547 121),(R Z6927 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z7386 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,Z7527,(R u1 Z43 1)⟩,⟨Z985,(R Z5133 u84 84),Z985,Z985⟩,⟨Z1905,(R (R Z5819 u48 48) u112 112),Z1905,Z1905⟩,⟨(R u126 Z2815 126),Z7054,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4595 u48 48) u112 112),(R Z7676 u116 116),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z5301,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,(R Z6759 u104 104),Z2145,Z2145⟩,⟨(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R (R Z7165 u104 104) u116 116),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z562,(R (R Z4832 u76 76) u96 96),(R Z7813 u116 116),Z562⟩,⟨(R (R u91 Z1393 91) u123 123),Z5550,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2322,(R (R Z6864 u99 99) u104 104),Z2322,Z2322⟩,⟨Z3446,Z7287,Z3446,Z3446⟩⟩,⟨⟨Z761,(R Z4983 u96 96),Z761,Z761⟩,⟨(R Z1706 u99 99),Z5660,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6947,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3665,(R Z7421 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z4094 u48 48) u112 112),(R Z7562 u116 116),(R (R Z189 u66 66) u76 76)⟩,⟨Z1056,(R Z5170 u84 84),Z1056,Z1056⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5847 u48 48) u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2852,(R Z7075 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z421 65),Z4715,(R Z7715 u99 99),(R u65 Z421 65)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5355,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R Z2185 u122 122),(R Z6788 u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7193,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z635,(R Z4865 u76 76),(R Z7843 u104 104),Z635⟩,⟨Z1461,(R Z5587 u96 96),Z1461,Z1461⟩,⟨(R u126 Z2384 126),Z6887,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,(R Z7305 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),Z5020,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z5695,Z1755,Z1755⟩,⟨(R (R Z2665 u99 99) u123 123),Z6976,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3710,(R Z7461 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4227 u48 48) u112 112),Z7591,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),Z5205,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5871,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2885,Z7101,Z2885,Z2885⟩⟩,⟨⟨Z473,(R (R Z4752 u76 76) u84 84),Z7745,Z473⟩,⟨(R u121 Z1280 121),Z5395,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2238 u123 123),Z6807,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3351,Z7227,Z3351,Z3351⟩⟩,⟨⟨Z680,(R Z4896 u76 76),Z680,Z680⟩,⟨(R Z1498 u125 125),(R (R (R Z5610 u48 48) u96 96) u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2444,Z6905,Z2444,Z2444⟩,⟨Z3548,Z7337,Z3548,Z3548⟩⟩,⟨⟨Z888,(R Z5065 u84 84),Z888,Z888⟩,⟨Z1821,(R (R Z5736 u48 48) u112 112),Z1821,Z1821⟩,⟨Z2682,(R Z6999 u116 116),Z2682,Z2682⟩,⟨Z3757,(R Z7482 u104 104),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3821,Z7508,(R u65 Z27 65)⟩,⟨Z973,(R (R Z5118 u84 84) u96 96),Z973,Z973⟩,⟨(R (R Z1866 u99 99) u104 104),Z5792,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2766 u125 125),(R Z7034 u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4459 u96 96),(R Z7638 u104 104),(R u71 Z329 71)⟩,⟨Z1125,Z5277,Z1125,Z1125⟩,⟨(R u57 Z2102 57),Z6738,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7146,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z550,(R Z4794 u76 76),(R (R Z7780 u99 99) u116 116),Z550⟩,⟨(R u91 Z1370 91),Z5523,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2289 u112 112),(R Z6843 u104 104),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3422,Z7266,Z3422,Z3422⟩⟩,⟨⟨Z704,Z4949,Z704,Z704⟩,⟨Z1623,(R Z5641 u96 96),Z1623,Z1623⟩,⟨Z2556,Z6931,Z2556,Z2556⟩,⟨Z3632,Z7398,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R Z7539 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,(R Z5146 u84 84),Z989,Z989⟩,⟨Z1914,Z5826,Z1914,Z1914⟩,⟨Z2825,(R Z7061 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4650 u48 48) u112 112),Z7693,(R u71 Z365 71)⟩,⟨Z1184,Z5310,Z1184,Z1184⟩,⟨(R (R Z2161 u46 46) u58 58),Z6764,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3208 126),(R Z7172 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z566,(R (R Z4837 u76 76) u96 96),(R (R Z7821 u99 99) u116 116),Z566⟩,⟨Z1407,Z5564,Z1407,Z1407⟩,⟨Z2330,(R Z6868 u99 99),Z2330,Z2330⟩,⟨Z3454,Z7293,Z3454,Z3454⟩⟩,⟨⟨(R Z782 u48 48),(R Z4989 u96 96),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1726,Z5670,Z1726,Z1726⟩,⟨Z2613,Z6955,Z2613,Z2613⟩,⟨Z3674,(R Z7439 u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4139 u84 84) u96 96),Z7574,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R (R Z5176 u48 48) u84 84) u112 112),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1968,(R (R Z5851 u48 48) u112 112),Z1968,Z1968⟩,⟨Z2857,Z7079,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z428 65),(R Z4737 u76 76),Z7722,(R u65 Z428 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z5374,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2189,Z6793,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7198,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4871 u76 76),(R (R Z7848 u104 104) u116 116),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5592 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2396 u112 112),Z6891,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3509,Z7309,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5036 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u66 66),Z5700,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2670,Z6981,Z2670,Z2670⟩,⟨Z3722,(R (R Z7469 u99 99) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4245,(R Z7595 u116 116),(R (R Z294 u66 66) u69 69)⟩,⟨Z1104,Z5233,Z1104,Z1104⟩,⟨(R u7 Z1996 7),Z6716,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 Z2895 64),Z7108,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R (R Z4762 u76 76) u84 84),(R Z7751 u99 99),(R (R Z488 u66 66) u76 76)⟩,⟨(R Z1312 u58 58),(R (R Z5400 u48 48) u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2242,Z6812,Z2242,Z2242⟩,⟨Z3357,(R Z7243 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z684,(R (R Z4908 u84 84) u96 96),Z684,Z684⟩,⟨(R u126 Z1536 126),(R (R (R Z5618 u48 48) u96 96) u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6911,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3564,Z7347,Z3564,Z3564⟩⟩,⟨⟨Z908,(R Z5071 u84 84),Z908,Z908⟩,⟨Z1825,Z5748,Z1825,Z1825⟩,⟨Z2686,Z7005,Z2686,Z2686⟩,⟨Z3778,(R Z7486 u116 116),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,Z7493,(R u1 Z6 1)⟩,⟨(R (R Z916 u66 66) u84 84),(R Z5083 u84 84),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨Z1830,(R (R Z5769 u48 48) u112 112),Z1830,Z1830⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7021 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4294,Z7606,(R u7 Z302 7)⟩,⟨Z1109,(R Z5243 u96 96),Z1109,Z1109⟩,⟨Z2042,Z6723,Z2042,Z2042⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7123 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z500,(R Z4768 u76 76),(R Z7759 u104 104),Z500⟩,⟨Z1322,(R Z5509 u96 96),Z1322,Z1322⟩,⟨Z2251,Z6818,Z2251,Z2251⟩,⟨Z3376,(R Z7252 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z690,Z4921,Z690,Z690⟩,⟨Z1553,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6919,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z7356,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,Z7516,(R u1 Z36 1)⟩,⟨Z978,(R (R Z5123 u84 84) u96 96),Z978,Z978⟩,⟨Z1871,(R (R Z5800 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u126 Z2800 126),Z7042,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4539,Z7649,(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5288,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),(R Z6746 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3020 57),(R Z7155 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z555,(R (R (R Z4819 u48 48) u76 76) u112 112),(R Z7800 u99 99),Z555⟩,⟨(R u91 Z1379 91),Z5539,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6854 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3430,(R (R Z7276 u99 99) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),Z4968,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5647 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2584 u58 58),Z6938,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3644,(R Z7409 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,(R Z4019 u76 76),(R (R Z7547 u99 99) u104 104),Z141⟩,⟨Z1032,(R Z5157 u84 84),Z1032,Z1032⟩,⟨(R Z1923 u69 69),(R (R Z5840 u48 48) u112 112),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2834,Z7068,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4663 u48 48) u112 112),(R Z7703 u116 116),(R u1 Z389 1)⟩,⟨Z1197,Z5339,Z1197,Z1197⟩,⟨Z2169,(R Z6777 u116 116),Z2169,Z2169⟩,⟨(R u64 Z3220 64),Z7182,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z615,(R Z4853 u76 76),(R (R Z7826 u99 99) u104 104),Z615⟩,⟨Z1412,(R (R Z5570 u48 48) u112 112),Z1412,Z1412⟩,⟨(R Z2342 u125 125),(R (R Z6876 u104 104) u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3471,Z7298,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z5013,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1741,(R (R Z5687 u48 48) u112 112),Z1741,Z1741⟩,⟨Z2632,Z6961,Z2632,Z2632⟩,⟨Z3690,(R Z7446 u99 99),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z262,(R Z4167 u84 84),Z7582,Z262⟩,⟨Z1077,(R Z5184 u84 84),Z1077,Z1077⟩,⟨Z1975,Z5860,Z1975,Z1975⟩,⟨(R Z2873 u87 87),Z7085,(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨Z452,(R Z4745 u76 76),Z7727,Z452⟩,⟨(R u121 Z1268 121),Z5379,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,(R Z6799 u99 99),Z2210,Z2210⟩,⟨Z3319,Z7203,Z3319,Z3319⟩⟩,⟨⟨Z654,(R (R (R Z4885 u48 48) u76 76) u112 112),Z654,Z654⟩,⟨Z1484,(R Z5597 u96 96),Z1484,Z1484⟩,⟨(R Z2422 u48 48),(R Z6896 u104 104),(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3524,Z7326,Z3524,Z3524⟩⟩,⟨⟨Z864,(R (R Z5041 u48 48) u112 112),Z864,Z864⟩,⟨Z1788,Z5706,Z1788,Z1788⟩,⟨Z2675,(R Z6987 u104 104),Z2675,Z2675⟩,⟨Z3739,(R Z7474 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,Z7497,(R u1 Z14 1)⟩,⟨(R Z941 u27 27),(R Z5107 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1834,(R (R Z5773 u48 48) u112 112),Z1834,Z1834⟩,⟨Z2748,Z7026,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z312 7),Z4411,(R (R Z7625 u104 104) u116 116),(R u7 Z312 7)⟩,⟨Z1114,(R (R Z5251 u48 48) u112 112),Z1114,Z1114⟩,⟨(R Z2055 u48 48),(R Z6729 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7132 u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4778 u76 76),(R Z7764 u116 116),(R Z518 u27 27)⟩,⟨Z1331,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1331,Z1331⟩,⟨Z2258,Z6830,Z2258,Z2258⟩,⟨Z3384,Z7259,Z3384,Z3384⟩⟩,⟨⟨Z695,(R Z4939 u96 96),Z695,Z695⟩,⟨(R Z1579 u27 27),(R (R (R Z5632 u48 48) u96 96) u112 112),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2541 121),Z6924,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,(R (R Z7378 u99 99) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,(R Z7520 u116 116),(R u1 Z40 1)⟩,⟨Z982,(R Z5130 u84 84),Z982,Z982⟩,⟨Z1897,Z5815,Z1897,Z1897⟩,⟨(R u126 Z2809 126),Z7049,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4570,Z7666,(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R (R Z5295 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6753,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,(R Z7161 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z559,(R (R Z4829 u76 76) u96 96),(R Z7809 u104 104),Z559⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5544 u48 48) u112 112),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6859,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R Z7283 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),Z4978,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z5651 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,Z6942,Z2596,Z2596⟩,⟨Z3651,(R Z7418 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z164,(R Z4035 u76 76),(R Z7555 u116 116),Z164⟩,⟨Z1046,(R (R (R Z5165 u48 48) u84 84) u112 112),Z1046,Z1046⟩,⟨Z1931,(R (R Z5844 u48 48) u112 112),Z1931,Z1931⟩,⟨Z2846,Z7072,Z2846,Z2846⟩⟩,⟨⟨(R u1 Z398 1),Z4679,(R Z7712 u99 99),(R u1 Z398 1)⟩,⟨Z1206,(R (R (R Z5345 u48 48) u96 96) u112 112),Z1206,Z1206⟩,⟨Z2177,Z6783,Z2177,Z2177⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7189,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z625,(R Z4862 u76 76),(R Z7833 u104 104),Z625⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5579,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R Z2347 u125 125),Z6884,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3495,(R Z7302 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z817 1),Z5017,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,(R (R Z5691 u48 48) u112 112),Z1749,Z1749⟩,⟨(R (R Z2661 u116 116) u123 123),Z6972,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3696,(R Z7456 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z269,(R Z4203 u96 96),Z7588,Z269⟩,⟨(R Z1097 u30 30),Z5198,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1984 7),Z5867,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2877 u87 87),(R Z7093 u116 116),(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨Z461,(R Z4749 u76 76),Z7731,Z461⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5385,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2222,(R Z6804 u116 116),Z2222,Z2222⟩,⟨Z3328,Z7217,Z3328,Z3328⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4889 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1495 u125 125),(R Z5606 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2438,Z6900,Z2438,Z2438⟩,⟨Z3533,Z7334,Z3533,Z3533⟩⟩,⟨⟨Z879,(R (R Z5060 u84 84) u96 96),Z879,Z879⟩,⟨Z1818,(R (R Z5718 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2679,Z6995,Z2679,Z2679⟩,⟨Z3753,(R Z7479 u104 104),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,(R Z7505 u99 99),(R u1 Z18 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5113 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1838,Z5784,Z1838,Z1838⟩,⟨Z2758,Z7031,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4442 u48 48) u96 96) u112 112),Z7633,(R u7 Z317 7)⟩,⟨Z1121,(R (R Z5270 u48 48) u112 112),Z1121,Z1121⟩,⟨(R u57 Z2095 57),Z6734,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),(R Z7140 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z547,(R Z4791 u76 76),(R Z7769 u99 99),Z547⟩,⟨(R Z1339 u122 122),(R Z5519 u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2271,Z6835,Z2271,Z2271⟩,⟨Z3390,(R Z7263 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z701,Z4946,Z701,Z701⟩,⟨Z1612,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1612,Z1612⟩,⟨(R u121 Z2548 121),Z6928,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,(R Z7388 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7529 u116 116),(R u1 Z44 1)⟩,⟨Z986,(R Z5135 u84 84),Z986,Z986⟩,⟨Z1908,(R (R Z5820 u48 48) u112 112),Z1908,Z1908⟩,⟨(R u126 Z2816 126),Z7055,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4619,(R (R Z7680 u104 104) u116 116),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5304,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,Z6760,Z2151,Z2151⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R Z7166 u104 104),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z563,(R (R Z4834 u76 76) u96 96),(R Z7815 u116 116),Z563⟩,⟨Z1394,(R (R Z5552 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2323,(R Z6865 u99 99),Z2323,Z2323⟩,⟨Z3447,(R Z7288 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z770,(R (R (R Z4984 u48 48) u96 96) u112 112),Z770,Z770⟩,⟨Z1712,Z5661,Z1712,Z1712⟩,⟨(R (R Z2610 u116 116) u122 122),Z6948,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3666,(R Z7429 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z4095 u48 48) u112 112),(R Z7564 u116 116),(R (R Z190 u66 66) u84 84)⟩,⟨Z1058,(R (R (R Z5172 u48 48) u84 84) u112 112),Z1058,Z1058⟩,⟨Z1955,(R (R Z5848 u48 48) u112 112),Z1955,Z1955⟩,⟨Z2853,Z7076,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z422 65),Z4727,(R (R Z7716 u99 99) u116 116),(R u65 Z422 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R Z5356 u48 48) u112 112),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R Z2186 u122 122),Z6789,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7195 u99 99),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z644,(R Z4866 u76 76),(R (R Z7844 u104 104) u116 116),Z644⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5588 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6888,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,Z7306,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5022 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u66 66),Z5696,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2667,Z6978,Z2667,Z2667⟩,⟨Z3712,(R Z7463 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z288,Z4231,(R Z7592 u104 104),Z288⟩,⟨(R (R Z1101 u30 30) u54 54),Z5206,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5872,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2886 64),(R Z7102 u104 104),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z476,(R (R Z4758 u76 76) u84 84),(R Z7746 u116 116),Z476⟩,⟨Z1288,(R (R Z5397 u48 48) u112 112),Z1288,Z1288⟩,⟨(R (R Z2239 u99 99) u123 123),Z6808,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3352,(R Z7236 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z681,(R Z4899 u76 76),Z681,Z681⟩,⟨(R Z1499 u125 125),(R Z5611 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6906,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3550,(R Z7338 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z895,(R (R (R Z5066 u48 48) u84 84) u112 112),Z895,Z895⟩,⟨Z1822,(R (R Z5737 u48 48) u112 112),Z1822,Z1822⟩,⟨Z2683,(R Z7002 u99 99),Z2683,Z2683⟩,⟨Z3763,Z7483,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R Z7510 u116 116),(R u65 Z31 65)⟩,⟨Z974,(R (R Z5119 u84 84) u96 96),Z974,Z974⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R Z5796 u48 48) u112 112),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R Z2767 u125 125),(R Z7036 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R Z4486 u48 48) u112 112),Z7639,(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨Z1126,(R (R Z5278 u48 48) u112 112),Z1126,Z1126⟩,⟨(R u121 Z2112 121),(R Z6741 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2961 121),(R Z7147 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z551,(R Z4795 u76 76),(R Z7787 u104 104),Z551⟩,⟨(R u91 Z1372 91),(R (R Z5525 u48 48) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6844,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3424,(R Z7267 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),Z4950,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u64 Z1624 64),(R Z5642 u96 96),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2560,Z6932,Z2560,Z2560⟩,⟨Z3633,Z7400,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,Z7540,(R u7 (R u1 Z101 1) 7)⟩,⟨Z990,(R (R (R Z5150 u48 48) u84 84) u112 112),Z990,Z990⟩,⟨(R Z1919 u69 69),Z5828,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2826,Z7062,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4651 u48 48) u112 112),(R Z7695 u116 116),(R u71 Z366 71)⟩,⟨Z1187,(R Z5327 u96 96),Z1187,Z1187⟩,⟨(R (R Z2162 u46 46) u58 58),Z6767,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3209 126),Z7173,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z567,(R Z4839 u76 76),(R Z7822 u99 99),Z567⟩,⟨Z1408,(R (R Z5566 u48 48) u112 112),Z1408,Z1408⟩,⟨Z2332,(R Z6869 u104 104),Z2332,Z2332⟩,⟨Z3456,Z7294,Z3456,Z3456⟩⟩,⟨⟨(R Z783 u48 48),Z4992,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1729,(R (R Z5673 u48 48) u112 112),Z1729,Z1729⟩,⟨Z2619,(R Z6957 u116 116),Z2619,Z2619⟩,⟨Z3675,Z7440,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4147 u84 84),(R Z7576 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R (R Z5177 u48 48) u84 84) u112 112),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R Z1971 u104 104),(R (R Z5852 u48 48) u112 112),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2859,(R Z7080 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4738 u76 76) u96 96),(R Z7723 u104 104),(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5375 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2194,Z6794,Z2194,Z2194⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7199,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z650 u69 69),(R (R (R Z4876 u48 48) u76 76) u112 112),(R Z7849 u116 116),(R Z650 u69 69)⟩,⟨Z1475,(R Z5593 u96 96),Z1475,Z1475⟩,⟨Z2401,Z6892,Z2401,Z2401⟩,⟨Z3512,Z7314,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5037 u48 48) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1764 u66 66),Z5701,(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨Z2671,Z6982,Z2671,Z2671⟩,⟨Z3727,(R Z7470 u99 99),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4274,Z7596,(R (R Z295 u66 66) u69 69)⟩,⟨Z1105,(R Z5238 u96 96),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z6717,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 Z2896 64),(R Z7113 u104 104),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R (R Z4763 u76 76) u84 84),(R (R Z7752 u99 99) u116 116),(R (R Z490 u66 66) u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5401 u48 48) u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2244,(R Z6813 u104 104),Z2244,Z2244⟩,⟨Z3359,Z7244,Z3359,Z3359⟩⟩,⟨⟨Z685,(R Z4911 u84 84),Z685,Z685⟩,⟨(R u126 Z1544 126),(R Z5620 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2453 u79 79),(R Z6912 u104 104),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3566,(R Z7348 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R Z5075 u84 84) u96 96),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨Z1826,Z5750,Z1826,Z1826⟩,⟨Z2690,Z7015,Z2690,Z2690⟩,⟨Z3780,Z7487,Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38819 ok38819)
