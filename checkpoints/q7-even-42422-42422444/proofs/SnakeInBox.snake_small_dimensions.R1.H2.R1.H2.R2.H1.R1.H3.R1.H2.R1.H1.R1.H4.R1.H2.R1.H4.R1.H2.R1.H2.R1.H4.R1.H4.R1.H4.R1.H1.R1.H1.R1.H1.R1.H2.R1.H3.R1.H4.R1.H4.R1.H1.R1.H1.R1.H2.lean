import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s42283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 8191264189316566958122) (lf 57349)) (node (lf 11208532131) (lf 981868287690604568) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 8634085142770878251080) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 7305793433487435923464) (lf 16040911047) (lf 16040911047))) (node (node (lf 900799099506311300) (lf 3457387) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 112155286749224) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 1103469878763061256) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485287) (lf 909809598033641494) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10805715081) (lf 109955994943499) (lf 10805715081) (lf 10805715081)) (node (lf 2523186) (lf 9150449846254446313516) (lf 2523186) (lf 2523186)) (node (lf 53332287332377) (lf 1103490771094913056) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007709) (lf 999906879348654148) (lf 1007709) (lf 1007709))) (node (node (lf 7969822190145161560200) (lf 1008916276754251848) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115557171361) (lf 1008926169741606966) (lf 106115557171361) (lf 106115557171361)) (node (lf 12913288357382577569822) (lf 1103512765488545886) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162391) (lf 7305703374689027883040) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597573) (lf 3440973) (lf 882809985938522174) (lf 1597573)) (node (lf 303109) (lf 918817891968008216) (lf 303109) (lf 303109)) (node (lf 1663051) (lf 8486484170782192386124) (lf 1663051) (lf 1663051)) (node (lf 16644882632) (lf 855765302456598540) (lf 16644882632) (lf 16644882632))) (node (node (lf 112709673787525) (lf 3424633) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488437388) (lf 1144019866924613672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750363153) (lf 1103472078054785036) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007735) (lf 101165808386080) (lf 1007735) (lf 1007735))) (node (node (lf 7748434236364146507923) (lf 94567060373548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 1008900880974118956) (lf 136352328261784) (lf 136352328261784)) (node (lf 123709622395033) (lf 1103512761596231716) (lf 123709622395033) (lf 123709622395033)) (node (lf 14093884496544902529118) (lf 828753600967917590) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302559) (lf 1117004865827602439) (lf 1302559) (lf 1302559)) (node (lf 5570617411) (lf 8043681241621995257920) (lf 5570617411) (lf 5570617411)) (node (lf 17114587295) (lf 909808497716707336) (lf 17114587295) (lf 17114587295)) (node (lf 3473693) (lf 7453250307880231714852) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3227993) (lf 4630618117) (lf 4630618117)) (node (lf 95668720124038) (lf 8486403077401597247512) (lf 95668720124038) (lf 95668720124038)) (node (lf 8634058123378647646346) (lf 1144034160575987796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071985919098699946) (lf 8781343810401557757964) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647199) (lf 3408255) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 123151745450024) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 134701315686438) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023635) (lf 972867689398337572) (lf 2023635) (lf 2023635))) (node (node (lf 10671562903) (lf 123154362794038) (lf 10671562903) (lf 10671562903)) (node (lf 1581245) (lf 9150638997438796218412) (lf 1581245) (lf 1581245)) (node (lf 122610245066955) (lf 134702523875376) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018049) (lf 6272640667264605274138) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819095707) (lf 1008926172627337306) (lf 12819095707) (lf 12819095707)) (node (lf 5704851525) (lf 1144019866924777536) (lf 5704851525) (lf 5704851525)) (node (lf 1013431976714764448) (lf 7305649318299359805448) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162411) (lf 882795692287361060) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 10994736874783047434250) (lf 9150620972045170425880) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 112713566560397) (lf 9150639022727563657306) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076833839) (lf 7453277316283856453644) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695919) (lf 981868287690473483) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681310224) (lf 1144050653250650152) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14967005383) (lf 134702523662358) (lf 14967005383) (lf 14967005383)) (node (lf 17114783975) (lf 891809493175287856) (lf 17114783975) (lf 17114783975))) (node (node (lf 119309428007063) (lf 1035933476472012864) (lf 119309428007063) (lf 119309428007063)) (node (lf 17114325167) (lf 1053952271081603126) (lf 17114325167) (lf 17114325167)) (node (lf 794717) (lf 1103490773510832196) (lf 794717) (lf 794717)) (node (lf 3178761) (lf 882806692369694746) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454623) (lf 1053968763756265483) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 8486421118188385828936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315431461) (lf 8781415865796572561416) (lf 7315431461) (lf 7315431461)) (node (lf 3391797) (lf 891813892429758502) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548869) (lf 3162439) (lf 972874282441506864) (lf 548869)) (node (lf 11476983971) (lf 1116976278524985368) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 9150620998433449492552) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 7969885227341442498568) (lf 15503777959) (lf 15503777959))) (node (node (lf 106507) (lf 3244399) (lf 106507) (lf 106507)) (node (lf 103915460059277) (lf 126450682740776) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731143) (lf 1103475376321282056) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 1071939184619274262) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1204243) (lf 5637472267) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 8265042159511796252716) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 1103478676735262756) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105581) (lf 972888580119265354) (lf 2105581) (lf 2105581))) (node (node (lf 10671579283) (lf 1035937872303685643) (lf 10671579283) (lf 10671579283)) (node (lf 141300197630113) (lf 1035951066443415606) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025195679) (lf 8781280757807751200776) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293463) (lf 101165807829024) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3178833) (lf 972881979022901310) (lf 1204363)) (node (lf 11074289796) (lf 1053925882802389016) (lf 11074289796) (lf 11074289796)) (node (lf 99740291233317385788735498) (lf 8486511192379956658252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609002) (lf 81373256351756) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 918813498284261508) (lf 3539321) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259887) (lf 1008916274136809512) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 1103489670241091596) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007715) (lf 87970862989344) (lf 1007715) (lf 1007715))) (node (node (lf 83572884127876) (lf 1053936877918584843) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819341467) (lf 1144008871808499756) (lf 12819341467) (lf 12819341467)) (node (lf 52233044189259) (lf 1103489671985922086) (lf 52233044189259) (lf 52233044189259)) (node (lf 140204310388927) (lf 882787995705966614) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375612447) (lf 119852807913483) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 9150485886046581620800) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 1071938084302340104) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 792723699739787300) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 918817892505059352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 1144037459110920276) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742765) (lf 6493992581253686394892) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187975) (lf 9060024331) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 139646433132584) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522516036) (lf 12349243515) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1728691) (lf 882796796362391590) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233367) (lf 128652189450294) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823350956087) (lf 918839882200645686) (lf 69823350956087) (lf 69823350956087)) (node (lf 999920078253867210) (lf 134701986218032) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162371) (lf 7969741122048971030554) (lf 3162371) (lf 3162371))) (node (node (lf 14966841503) (lf 1117012562409111563) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 9150566950839874437184) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214430691488) (lf 8191093033839028895752) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3309867) (lf 7969885242734605287460) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 15771984035) (lf 864785690750451752) (lf 15771984035) (lf 15771984035)) (node (lf 130305886822541) (lf 9150639026026098540640) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584176538449985582) (lf 101164465651724) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2214731789) (lf 1035911484024225803) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 94563637575724) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966907031) (lf 134700241387542) (lf 14966907031) (lf 14966907031)) (node (lf 206716307161176) (lf 107764488765508) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 101715094446217) (lf 1116998269764829248) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356162593) (lf 981896874993221686) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305051) (lf 1103503967650562116) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 1071941381092147226) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454609) (lf 1144040757645852683) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893181639) (lf 981894675970031688) (lf 13893181639) (lf 13893181639)) (node (lf 1603340847549022244) (lf 7453277314084833198088) (lf 1603340847549022244) (lf 1603340847549022244)) (node (lf 3522869) (lf 999900283486847014) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 909834889216999492) (lf 286739)) (node (lf 15235113123) (lf 7527046284777389129752) (lf 15235113123) (lf 15235113123)) (node (lf 14564270279) (lf 9372062992111659581512) (lf 14564270279) (lf 14564270279)) (node (lf 135805726941351) (lf 675621317361451020) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155211) (lf 3342703) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 900825483422728232) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 1103490769484300296) (lf 16040714443) (lf 16040714443)) (node (lf 1958125) (lf 792718206745051162) (lf 1958125) (lf 1958125))) (node (node (lf 10403094675) (lf 126453166161960) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 9371846803936382615596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987383320) (lf 1103489671851704356) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2007261) (lf 122055723565136) (lf 2007261) (lf 2007261))) (node (node (lf 2214813709) (lf 1144024265575612488) (lf 2214813709) (lf 2214813709)) (node (lf 9445602264933595480224) (lf 1053968763756265526) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140202833862863) (lf 738671711876317192) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490073) (lf 891800692518862880) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3293521) (lf 972885277557784644) (lf 1597587)) (node (lf 30239724216359) (lf 864774696976515096) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410282221763) (lf 9150621000632472748108) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962059) (lf 6493929530858903093260) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 139275) (lf 3391869) (lf 139275) (lf 139275)) (node (lf 7449468971) (lf 1144024264971190312) (lf 7449468971) (lf 7449468971)) (node (lf 5704933395) (lf 1103503963892465676) (lf 5704933395) (lf 5704933395)) (node (lf 811059) (lf 747687708029403172) (lf 811059) (lf 811059))) (node (node (lf 30238650343447) (lf 109955995058183) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819259547) (lf 9150566939844758159404) (lf 12819259547) (lf 12819259547)) (node (lf 104576584825608357357961290) (lf 1103500667102363686) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153061708849987774) (lf 7453205266386399789082) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 4228112407) (lf 126450682986507) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 8486421113790339317824) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600452128) (lf 828750301493461000) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211559) (lf 891813892295540772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3162463) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 1008889885857841176) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 1117021358502264916) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941739) (lf 7453223273088327909388) (lf 1941739) (lf 1941739))) (node (node (lf 1302667) (lf 83571943850008) (lf 1302667) (lf 1302667)) (node (lf 35737416622121) (lf 1144034160575987752) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564352199) (lf 134703463170118) (lf 14564352199) (lf 14564352199)) (node (lf 8523817079) (lf 972868788909965350) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520954929301) (lf 900825487919087680) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732417495893667069982) (lf 1035933474257109046) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999919527894007962) (lf 134703463465030) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3252619) (lf 7305676349792728727578) (lf 3252619) (lf 3252619))) (node (node (lf 4362346521) (lf 1035951066443415563) (lf 4362346521) (lf 4362346521)) (node (lf 918844288368394372) (lf 8634112159970596012096) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7181492323) (lf 7231871349203642138632) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 999889283538616356) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926082057) (lf 3539301) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131661) (lf 981879282806915112) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464460) (lf 9371999958209550696550) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718443) (lf 738672812193251350) (lf 17114718443) (lf 17114718443))) (node (node (lf 3288473609) (lf 94560953106443) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 1053936877918666796) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999917878626533526) (lf 134702523695130) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 16712130745) (lf 118759605043288) (lf 16712130745) (lf 16712130745))) (node (node (lf 119307817394313) (lf 918844284475113544) (lf 119307817394313) (lf 119307817394313)) (node (lf 1441187619047604256) (lf 1117004865827602486) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1826911) (lf 1103500669249847366) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 7453223284083444187168) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453079184) (lf 1144050653854679160) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503843527) (lf 1117002666804412488) (lf 15503843527) (lf 15503843527)) (node (lf 61029808136231) (lf 882806691161735176) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473719) (lf 7969876236634862157862) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 108863999836230) (lf 1106053)) (node (lf 3020234789) (lf 8633850929201975492632) (lf 3020234789) (lf 3020234789)) (node (lf 119310502109321) (lf 1053954470104957004) (lf 119310502109321) (lf 119310502109321)) (node (lf 2040039) (lf 747678911399510028) (lf 2040039) (lf 2040039))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 1008911876090232872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978770998051014) (lf 1103512759717183496) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248936113) (lf 972862191840198682) (lf 17248936113) (lf 17248936113))) (node (node (lf 12013723795) (lf 864785690750451723) (lf 12013723795) (lf 12013723795)) (node (lf 12886417560) (lf 8633995055385167888428) (lf 12886417560) (lf 12886417560)) (node (lf 16711885001) (lf 134701180911652) (lf 16711885001) (lf 16711885001)) (node (lf 1810621) (lf 7305631311597431685142) (lf 1810621) (lf 1810621))) (node (node (lf 156136825421850) (lf 981896874993221643) (lf 156136825421850) (lf 156136825421850)) (node (lf 4765294659) (lf 1144042956669141046) (lf 4765294659) (lf 4765294659)) (node (lf 14967070879) (lf 101165002981384) (lf 14967070879) (lf 14967070879)) (node (lf 3326235) (lf 7231871364596804927524) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3473749) (lf 999910174259544138) (lf 872488965)) (node (lf 56628540203047) (lf 7527172385566955733016) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768067) (lf 1008926169741606996) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071986469458690250) (lf 7231817308207136849932) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 385035) (lf 3506557) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 1053954470104891432) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 134700913033248) (lf 1728659) (lf 1728659)) (node (lf 2007267) (lf 882795696850763812) (lf 2007267) (lf 2007267))) (node (node (lf 10256632915856673923078) (lf 5637586951) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 104466222563482) (lf 9150593961442522431532) (lf 104466222563482) (lf 104466222563482)) (node (lf 122610379350219) (lf 1103490771766001706) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249067233) (lf 828752501724708890) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805829783) (lf 136347495596043) (lf 10805829783) (lf 10805829783)) (node (lf 5167947843) (lf 1008911876090396736) (lf 5167947843) (lf 5167947843)) (node (lf 123710025179297) (lf 7969714090555602108424) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326247) (lf 999900283352629284) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7231862348606289805445) (lf 3342687) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 8486484142194890063896) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 9150593986731289870426) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941677) (lf 8781388846397831544844) (lf 1941677) (lf 1941677))) (node (node (lf 1433735) (lf 918817891967762443) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 1144037459110920232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14967054487) (lf 1103469879702585366) (lf 14967054487) (lf 14967054487)) (node (lf 8523800631) (lf 93468421128234) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715631349911) (lf 105558753935371) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953575583) (lf 109956800512054) (lf 12953575583) (lf 12953575583)) (node (lf 6241869901) (lf 134705074077790) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 8781415875692177211418) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293657) (lf 1117015860944044043) (lf 53330676293657) (lf 53330676293657)) (node (lf 112163609419908) (lf 9372062987713613070400) (lf 112163609419908) (lf 112163609419908)) (node (lf 15772442819) (lf 7969741112153366380552) (lf 15772442819) (lf 15772442819)) (node (lf 3211569) (lf 7453277330577507614758) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605869320014209030) (lf 3539303) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926672416781) (lf 1116987273641295912) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465227) (lf 134703328747588) (lf 5436465227) (lf 5436465227)) (node (lf 16040911055) (lf 101165137297430) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 105557411561483) (lf 5436219409) (lf 5436219409)) (node (lf 417811) (lf 7527136367765052981292) (lf 417811) (lf 417811)) (node (lf 1108007568218308758) (lf 1103472079396962336) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1040507) (lf 891820488291565636) (lf 1040507) (lf 1040507))) (node (node (lf 7969714099905612644488) (lf 109960491597896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691389089) (lf 126450682986550) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825364451407) (lf 1103512764146368586) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 7305658338692754096160) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 864774695634141208) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 8634058121173113978952) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911075) (lf 7231979435594699227144) (lf 16040911075) (lf 16040911075)) (node (lf 3350935) (lf 7453277332776530870314) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 882802289357127728) (lf 90117)) (node (lf 11476967587) (lf 1008889885857480728) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 9150593976835685220424) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 882780299124572168) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803497552822404) (lf 3506539) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511147) (lf 5637586984) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989323) (lf 1103472077786349576) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 82473304850454) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879456905) (lf 109960491499560) (lf 11879456905) (lf 11879456905)) (node (lf 20669939748) (lf 7527172396562072010796) (lf 20669939748) (lf 20669939748)) (node (lf 66526426865737) (lf 134700912476192) (lf 66526426865737) (lf 66526426865737)) (node (lf 893021) (lf 108861583917126) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 1008916274136809483) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 1035947767908483126) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321435) (lf 666609719791681544) (lf 15101321435) (lf 15101321435)) (node (lf 3211543) (lf 792721500716531744) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3457357) (lf 7969876249829001691198) (lf 1204359)) (node (lf 94569074278532) (lf 83568521297944) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 8634058123372137234508) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 882786900220870668) (lf 1925227) (lf 1925227))) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 918844280247222312) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1103473177566429196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 855771900063236128) (lf 974947) (lf 974947))) (node (node (lf 83572884127876) (lf 94563637493771) (lf 83572884127876) (lf 83572884127876)) (node (lf 136352328261784) (lf 1035922479140995116) (lf 136352328261784) (lf 136352328261784)) (node (lf 136904298930329) (lf 1103475378334548006) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902529086) (lf 7231916392896497319958) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214846491) (lf 1117004865827602443) (lf 2214846491) (lf 2214846491)) (node (lf 6644359235) (lf 8265042170506912530496) (lf 6644359235) (lf 6644359235)) (node (lf 9371954918371161129118) (lf 81372987916296) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490077) (lf 828759099465662500) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 8633977029991542095896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 1035951066443415636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 6493974566855176880140) (lf 1941613) (lf 1941613))) (node (node (lf 647215) (lf 3441023) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 126450682986536) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076869) (lf 134701584121898) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023603) (lf 999889287162609700) (lf 2023603) (lf 2023603))) (node (node (lf 711652314142883974) (lf 123151745204235) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548461) (lf 9371999926323713490988) (lf 1548461) (lf 1548461)) (node (lf 122610245066907) (lf 1103489672657010736) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105569) (lf 828753601236353050) (lf 2105569) (lf 2105569))) (node (node (lf 14966579355) (lf 1035947767908483083) (lf 14966579355) (lf 14966579355)) (node (lf 4899512325) (lf 8265123235300205346880) (lf 4899512325) (lf 4899512325)) (node (lf 9445746397716005191840) (lf 7453223270889304653832) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195179) (lf 7969876235535350530084) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 9150638986443679940632) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 9371999951612480929882) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438291535) (lf 792710505600253964) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7600842271574581133446) (lf 1008889888475185176) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 864785690750533676) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967005335) (lf 1103489670912180246) (lf 14967005335) (lf 14967005335)) (node (lf 2089207) (lf 96766956011568) (lf 2089207) (lf 2089207))) (node (node (lf 88520954912905) (lf 1035933474257109003) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325151) (lf 1117002666804314166) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 1103492972534120516) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 909811792493494298) (lf 3211529) (lf 3211529))) (node (node (lf 106113677861009) (lf 1117019160485757030) (lf 106113677861009) (lf 106113677861009)) (node (lf 12027736546106405347334) (lf 8633995070778330677320) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 195720318304324) (lf 828759097586614280) (lf 195720318304324) (lf 195720318304324)) (node (lf 3424565) (lf 909828290939273254) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 1071953475720052784) (lf 155659)) (node (lf 12013854883) (lf 1143997876691861528) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125765) (lf 9371981927318366765128) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143526599) (lf 972852292208951304) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 3260783) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 128649974431784) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 1103478674856214536) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452495) (lf 738675011216506906) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812127763) (lf 123154362794024) (lf 1812127763) (lf 1812127763)) (node (lf 65425170161703) (lf 8486403088396713525292) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287234073) (lf 134702523777060) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105565) (lf 999910177883537482) (lf 2105565) (lf 2105565))) (node (node (lf 14698143899) (lf 1053952273296474184) (lf 14698143899) (lf 14698143899)) (node (lf 7121298999747529801888) (lf 1053965465221333046) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101321423) (lf 675621317093015560) (lf 15101321423) (lf 15101321423)) (node (lf 3326231) (lf 7305793446681575456800) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3211601) (lf 891820483728162884) (lf 1335435)) (node (lf 94569074278532) (lf 1116976278525100056) (lf 94569074278532) (lf 94569074278532)) (node (lf 113813212455107) (lf 8634085144969901506636) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261412394) (lf 972858892768444428) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 1035937872303685672) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632368042000) (lf 1103490769752735756) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1007699) (lf 972865490375082016) (lf 1007699) (lf 1007699))) (node (node (lf 10000416900) (lf 1116987273641295883) (lf 10000416900) (lf 10000416900)) (node (lf 12685041819) (lf 8265123224305089069100) (lf 12685041819) (lf 12685041819)) (node (lf 51133398212635) (lf 1103490771497566246) (lf 51133398212635) (lf 51133398212635)) (node (lf 140203773386943) (lf 972859988790345750) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080595991) (lf 123154362794068) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 9371846814931498893376) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 6051207670890045292552) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 7969786163542802956324) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 8486421091800106762264) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 1053968763756265556) (lf 42336231399437) (lf 42336231399437)) (node (lf 893005) (lf 828752500785184780) (lf 893005) (lf 893005))) (node (node (lf 1302673) (lf 126452897726475) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1008926169741606952) (lf 16040583343) (lf 16040583343)) (node (lf 1531274456545771588) (lf 134702926299198) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1108019663920054450) (lf 891803995617148966) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48929945346057) (lf 136348502523958) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956063) (lf 105558753935414) (lf 69823350956063) (lf 69823350956063)) (node (lf 999920078253867162) (lf 1103500667773452336) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3187075) (lf 8781397861293667696666) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843104918) (lf 1117012563684425818) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342723) (lf 8486511185782886891584) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 8781388844198808289288) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 8191246171619522560036) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 900814488306286632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097464516) (lf 9371999954911015813216) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503584176538181550126) (lf 7969876222341210996748) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288473613) (lf 1053925884748972056) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 981879282806997036) (lf 12953460909) (lf 12953460909)) (node (lf 16577716375) (lf 1103503964563554326) (lf 16577716375) (lf 16577716375)) (node (lf 25233924214) (lf 108864000393286) (lf 25233924214) (lf 25233924214))) (node (node (lf 119307280490633) (lf 1116998268757737483) (lf 119307280490633) (lf 119307280490633)) (node (lf 175926223028272) (lf 1008918473160097846) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832853197) (lf 1103512763743715396) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 828752502127362080) (lf 3326217) (lf 3326217))) (node (node (lf 864779649745617040) (lf 1117021358502264843) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15503794375) (lf 1008916274136907848) (lf 15503794375) (lf 15503794375)) (node (lf 195720318058532) (lf 792708306576998408) (lf 195720318058532) (lf 195720318058532)) (node (lf 3359031) (lf 1071957877524906022) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 107764488208452) (lf 548883)) (node (lf 8338730055520019054755) (lf 774702704428941336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125705) (lf 981896874993287244) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143297191) (lf 693635715870965772) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 103915460010125) (lf 918839882200645672) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1103492968507588616) (lf 14966972615) (lf 14966972615)) (node (lf 16040960177) (lf 882790199292624922) (lf 16040960177) (lf 16040960177))) (node (node (lf 12013707411) (lf 128652189450280) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 918828887621337132) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272265) (lf 1103490771363348516) (lf 15101272265) (lf 15101272265)) (node (lf 2007229) (lf 130851816718416) (lf 2007229) (lf 2007229))) (node (node (lf 6241394701) (lf 1144024264971190283) (lf 6241394701) (lf 6241394701)) (node (lf 9445602264933327044768) (lf 1117019159478976566) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140202833862815) (lf 747678911131074568) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195163) (lf 7969885240535582031904) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3342673) (lf 909835981749305414) (lf 1597603)) (node (lf 56628003282983) (lf 8043645190834743672856) (lf 56628003282983) (lf 56628003282983)) (node (lf 129206375243971) (lf 9150639015030982262860) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962027) (lf 6051225687487578062860) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 112155823800360) (lf 4228243495) (lf 4228243495)) (node (lf 6107586579) (lf 1103512759985618956) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 792723704303190052) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 109960223064118) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819194011) (lf 9371927868729675431980) (lf 12819194011) (lf 12819194011)) (node (lf 104576584825608357357961242) (lf 1103503965637296166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153061708313116862) (lf 6125057707475405668378) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6375596055) (lf 128651921014868) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 8633995066380284166208) (lf 14161633475) (lf 14161633475)) (node (lf 12986944727638820388896) (lf 7231844327605877866504) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227943) (lf 909828290805055524) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3244383) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732508196) (lf 1035911484024717336) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 100344827939109294114947140) (lf 1144042956669141076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726093) (lf 738667310071709708) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433739) (lf 864774695634010119) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 1035951066443415592) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564352151) (lf 16442884176) (lf 14564352151) (lf 14564352151)) (node (lf 8121147495) (lf 999890386674237478) (lf 8121147495) (lf 8121147495))) (node (node (lf 84122774184073) (lf 918839882200645643) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732696719620923834398) (lf 1053947873035026486) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1810525) (lf 134703731900490) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 7453250302382673575962) (lf 3293443) (lf 3293443))) (node (node (lf 6509830169) (lf 1053965467167572064) (lf 6509830169) (lf 6509830169)) (node (lf 918844288368394372) (lf 9150620994035402981440) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15772475619) (lf 7305658325498614562824) (lf 15772475619) (lf 15772475619)) (node (lf 3506477) (lf 828755801064947750) (lf 3506477) (lf 3506477)))) (node (node (node (lf 79790579942186610048679940) (lf 3359079) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 24741897609229) (lf 1008900880973791272) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 9372063008604333998182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943823) (lf 747680011448008726) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957257) (lf 9060139048) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 1116987273641377836) (lf 1466419) (lf 1466419)) (node (lf 1108007568621060246) (lf 1103490770692259866) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 17249018041) (lf 122058139926622) (lf 17249018041) (lf 17249018041))) (node (node (lf 119309428072601) (lf 109956800512007) (lf 119309428072601) (lf 119309428072601)) (node (lf 175926222913568) (lf 1144026463994478646) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701915) (lf 1103503967784779846) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326221) (lf 7969732118148251156512) (lf 3326221) (lf 3326221))) (node (node (lf 8265006124671624741008) (lf 1144050653250650123) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8486430125394151096454) (lf 1144024264971288648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208400242012121219142) (lf 891813890416492552) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522871) (lf 891803991053746214) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 111063023091786) (lf 1138821)) (node (lf 3020234789) (lf 9150359763266782461976) (lf 3020234789) (lf 3020234789)) (node (lf 13490495625) (lf 1117004865827668044) (lf 13490495625) (lf 13490495625)) (node (lf 1892553) (lf 765693309909024780) (lf 1892553) (lf 1892553))) (node (node (lf 5167751181) (lf 3252619) (lf 5167751181) (lf 5167751181)) (node (lf 8707655931444491223180) (lf 1035933474257109032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523156041) (lf 134700107661324) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941681) (lf 738678309751390240) (lf 1941681) (lf 1941681))) (node (node (lf 14161207443) (lf 900814488306286599) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 9150503889449974857772) (lf 16644571321) (lf 16644571321)) (node (lf 14564270233) (lf 90168208523300) (lf 14564270233) (lf 14564270233)) (node (lf 1153055660864929980) (lf 828752501456273430) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1279072873855795212) (lf 1008918473160097803) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 5033730115) (lf 1144050653250650166) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612367) (lf 855765302188163080) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375389) (lf 7305658340891777351716) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 1071975465952673872) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 900803493995544600) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043708269824413548682) (lf 1035947767908483156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071986469458690218) (lf 7305604284502109274124) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647179) (lf 3539325) (lf 647179) (lf 647179)) (node (lf 11879702695) (lf 1117004865827602472) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 87970863341600) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 891802896105521188) (lf 2007251) (lf 2007251))) (node (node (lf 10256632915856606773254) (lf 9060384822) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466222497946) (lf 9371954890327439704108) (lf 104466222497946) (lf 104466222497946)) (node (lf 122610379350171) (lf 1103492970789290026) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067201) (lf 738675006653104154) (lf 17249067201) (lf 17249067201))) (node (node (lf 12819112095) (lf 139647037456468) (lf 12819112095) (lf 12819112095)) (node (lf 5704818755) (lf 1035933474257272896) (lf 5704818755) (lf 5704818755)) (node (lf 141302345490593) (lf 6125057697579801018376) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408169) (lf 1071957877390688292) (lf 3408169) (lf 3408169)))) (node (node (node (lf 73735) (lf 3375457) (lf 73735) (lf 73735)) (node (lf 10994466657705893576714) (lf 9150566928849641881624) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939109294114897932) (lf 8634112174264247173210) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 828753600296828940) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695879) (lf 83571944095768) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681343016) (lf 1117019159478976552) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16577667271) (lf 1103472078725873686) (lf 16577667271) (lf 16577667271)) (node (lf 7986798647) (lf 972870987933220906) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307817394327) (lf 981890277923356683) (lf 119307817394327) (lf 119307817394327)) (node (lf 17114341567) (lf 981894675969933366) (lf 17114341567) (lf 17114341567)) (node (lf 761947) (lf 1103490773108179006) (lf 761947) (lf 761947)) (node (lf 3514795) (lf 7453277323980437848090) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919787536) (lf 1117015862219309152) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 918844280784126024) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 6494019600652427411464) (lf 15772442787) (lf 15772442787)) (node (lf 3244337) (lf 7969786164642314584102) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110511187435657) (lf 3359083) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 1144008871808172072) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 1103458883646619656) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 855766402505097238) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 105562444922920) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 864785692092792876) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 1103475377931894816) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 909834886801080388) (lf 1007723) (lf 1007723))) (node (node (lf 7969822190145161576596) (lf 981894678989979720) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691323553) (lf 128649974677558) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825364451359) (lf 134704670638160) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260687) (lf 747685504442744864) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 900803493189976088) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 9150566955237920948296) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007367) (lf 7305766411889671651336) (lf 15504007367) (lf 15504007367)) (node (lf 3375425) (lf 7453367404769078444074) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 7969876242132420296752) (lf 155653)) (node (lf 12013838499) (lf 1035911484024356888) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 9371954905720602493000) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 7969876220142187741192) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803498022609030) (lf 3539307) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292621) (lf 119852807667752) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 738665113934135304) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 972859992816943126) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879587985) (lf 5637472263) (lf 11879587985) (lf 11879587985)) (node (lf 2523172) (lf 900814489111822380) (lf 2523172) (lf 2523172)) (node (lf 48933972287513) (lf 1103473179177041956) (lf 48933972287513) (lf 48933972287513)) (node (lf 208915397443676) (lf 972886381096009798) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 6107160603) (lf 1035937872303685639) (lf 6107160603) (lf 6107160603)) (node (lf 141300197695665) (lf 1053962166686400566) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025195727) (lf 6051162634893771505672) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 882806692772347936) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3490125) (lf 891817185193279550) (lf 1335431)) (node (lf 11544076450) (lf 981868287690719256) (lf 11544076450) (lf 11544076450)) (node (lf 99739700883462732043010058) (lf 9150566957436944203852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 891794099475628044) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 3473785) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 109956800512040) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 1103475376589717516) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974931) (lf 882793497827508256) (lf 974931) (lf 974931))) (node (node (lf 83572884127876) (lf 1008900883591462956) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819341491) (lf 1053936877918912556) (lf 12819341491) (lf 12819341491)) (node (lf 1117015867454455960) (lf 1103478676869480486) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 14093884496544902398014) (lf 7305703369191469744150) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214846487) (lf 1117004867103031372) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 8486403099391829803072) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 972858892500008968) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 7305703376888051138596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 126455045701766) (lf 9150485864056349065240) (lf 126455045701766) (lf 126455045701766)) (node (lf 1679437) (lf 1053965465221333076) (lf 1679437) (lf 1679437)) (node (lf 893035) (lf 6125057699778824273932) (lf 893035) (lf 893035))) (node (node (lf 81605370723245044590002182) (lf 3506559) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 128649974677544) (lf 16040452267) (lf 16040452267)) (node (lf 12544200349672429731908) (lf 134701986775088) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1859795) (lf 792724803814817830) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 126450682740747) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 9372062976718496792620) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 1103490772168654896) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105537) (lf 7453232287984164061210) (lf 2105537) (lf 2105537))) (node (node (lf 12819095703) (lf 1053962166686400523) (lf 12819095703) (lf 12819095703)) (node (lf 5704884293) (lf 8486484164185122619456) (lf 5704884293) (lf 5704884293)) (node (lf 1153045214564941984) (lf 738665111048454152) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244331) (lf 8191237164420267802660) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1237127) (lf 3539297) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 9372062965723380514840) (lf 11611234467) (lf 11611234467)) (node (lf 130305886871693) (lf 9372063002007264231514) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438291503) (lf 882806691430170636) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187857) (lf 1008889885857349643) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 900814488306368556) (lf 11879702701) (lf 11879702701)) (node (lf 14161600663) (lf 1103490770423824406) (lf 14161600663) (lf 14161600663)) (node (lf 2023655) (lf 972874286468104240) (lf 2023655) (lf 2023655))) (node (node (lf 101715631349909) (lf 1053947874981527616) (lf 101715631349909) (lf 101715631349909)) (node (lf 1144019871287591070) (lf 1144024264971190326) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 761941) (lf 134703328395332) (lf 761941) (lf 761941)) (node (lf 3227913) (lf 7969903251635556663322) (lf 3227913) (lf 3227913))) (node (node (lf 123705863905425) (lf 1117019159478976523) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027736546106338197510) (lf 9150503904843137646664) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 195720318304292) (lf 7231916385199915925512) (lf 195720318304292) (lf 195720318304292)) (node (lf 3473717) (lf 101166210482214) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3227975) (lf 972881985465417790) (lf 286731)) (node (lf 15235080355) (lf 774702702415675416) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 9150639012831959007304) (lf 13490512069) (lf 13490512069)) (node (lf 127008828350631) (lf 999873890375827464) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 3285391) (lf 352267) (lf 352267)) (node (lf 103915728511141) (lf 136347495350312) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 134702523547656) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452463) (lf 747682210471264282) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570256915) (lf 126452897726504) (lf 5570256915) (lf 5570256915)) (node (lf 11437260579116744491030) (lf 8633977040986658373676) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769369) (lf 101166076616740) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105533) (lf 1071967771921596490) (lf 2105533) (lf 2105533))) (node (node (lf 14698111123) (lf 1117002667811340360) (lf 14698111123) (lf 14698111123)) (node (lf 9445602264933595545776) (lf 1117015860944044086) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114603743) (lf 693635715602530312) (lf 17114603743) (lf 17114603743)) (node (lf 3408153) (lf 882793493264105504) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597579) (lf 3244369) (lf 7969885260326791331908) (lf 1597579)) (node (lf 11544076420) (lf 1143997876691976216) (lf 11544076420) (lf 11544076420)) (node (lf 120410416455883) (lf 9150593979034708475980) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288167125515646877738) (lf 999880490532716556) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 918828891648401546) (lf 3219847) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3154468903) (lf 1053952271081603112) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1103492968776024076) (lf 1728595) (lf 1728595)) (node (lf 1007667) (lf 999887088139354144) (lf 1007667) (lf 1007667))) (node (node (lf 10201768068) (lf 105562176487478) (lf 10201768068) (lf 10201768068)) (node (lf 12684976283) (lf 8486484153190006341676) (lf 12684976283) (lf 12684976283)) (node (lf 52232909840411) (lf 1103492970520854566) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061708850118878) (lf 6051252716781923729434) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 4228112411) (lf 123151745449995) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 918839882737614912) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 6051225685288554807304) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326241) (lf 855785095276511268) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 9150503878454858579992) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 1117019159478976596) (lf 44535388872717) (lf 44535388872717)) (node (lf 892973) (lf 7010501415318493364236) (lf 892973) (lf 892973))) (node (node (lf 1433745) (lf 83571943735320) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1035947767908483112) (lf 1450033) (lf 1450033)) (node (lf 1531274456747122756) (lf 134703328952388) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 2040053) (lf 909818394126663718) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233353) (lf 900825483422728199) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216672815) (lf 981890277923356726) (lf 69823216672815) (lf 69823216672815)) (node (lf 999920078253801626) (lf 134702926594110) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195139) (lf 6494019610548032061466) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1144034160575987723) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 8634085138372831739968) (lf 112713432342661) (lf 112713432342661)) (node (lf 843875) (lf 6494001586253917896712) (lf 843875) (lf 843875)) (node (lf 3375405) (lf 8191264186018032074788) (lf 3375405) (lf 3375405)))) (node (node (node (lf 22541129293829) (lf 3457381) (lf 22541129293829) (lf 22541129293829)) (node (lf 1417261) (lf 918828887084204072) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 9372063005305799114848) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110621361574202983892762670) (lf 693636815919464470) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5435957261) (lf 1116976279532273688) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 1008900880973873196) (lf 11879686289) (lf 11879686289)) (node (lf 16577519767) (lf 1103512760656707606) (lf 16577519767) (lf 16577519767)) (node (lf 206716307161176) (lf 111063023648842) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119309428007061) (lf 1144019866924613643) (lf 119309428007061) (lf 119309428007061)) (node (lf 175926223028256) (lf 1035940071326974006) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305037) (lf 1103492972668338246) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 7231862355198526914592) (lf 3178765) (lf 3178765))) (node (node (lf 1008894837821472912) (lf 1144042957273284714) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893165251) (lf 1035937872303784008) (lf 13893165251) (lf 13893165251)) (node (lf 1892455) (lf 7969786148149640167432) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 7305793449980110340134) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3162443) (lf 972885284000301124) (lf 548899)) (node (lf 1351717) (lf 8043555118842196099096) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 1008918473160163404) (lf 13490512009) (lf 13490512009)) (node (lf 135805189808295) (lf 720657313635237900) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 3359091) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 105558753935400) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 134699301863432) (lf 16040714439) (lf 16040714439)) (node (lf 2105583) (lf 891797398547382298) (lf 2105583) (lf 2105583))) (node (node (lf 14161191059) (lf 136348502523944) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 8265060173910305767468) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711950553) (lf 891802894427799588) (lf 16711950553) (lf 16711950553)) (node (lf 1941725) (lf 1071975468502990936) (lf 1941725) (lf 1941725))) (node (node (lf 156132798840844) (lf 1144024265844047944) (lf 156132798840844) (lf 156132798840844)) (node (lf 9445602263833815416992) (lf 1144040757645852726) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 14967070927) (lf 765693309640589320) (lf 14967070927) (lf 14967070927)) (node (lf 3244315) (lf 972865486348484640) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 8191264204709729747014) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 8486367048604578218008) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314784459) (lf 9371999943915899535436) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411765419) (lf 6125012663782550487052) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647185) (lf 3441021) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 981896874993221672) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 134700241944598) (lf 1794259) (lf 1794259)) (node (lf 13651140118577370775602) (lf 101166076821540) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10256524826167014998022) (lf 109955995058187) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12013887643) (lf 8486511174787770613804) (lf 12013887643) (lf 12013887643)) (node (lf 104576584825608357357895706) (lf 134702523826218) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249067257) (lf 6272631660065350516762) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375858207) (lf 128649974677515) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 9150503900445091135552) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212121) (lf 7305631303900850290696) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260711) (lf 101166076264484) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3277151) (lf 13221666949) (lf 13221666949)) (node (lf 1333088032240467976) (lf 1053925882802634776) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 100344237589254090412032012) (lf 1144050653250650196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726061) (lf 7969732107153134878732) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695883) (lf 864774700399067160) (lf 1695883) (lf 1695883)) (node (lf 26941055115281) (lf 1053965465221333032) (lf 26941055115281) (lf 26941055115281)) (node (lf 14967054535) (lf 134704671129688) (lf 14967054535) (lf 14967054535)) (node (lf 8121147447) (lf 792727002838073386) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094462613) (lf 105558753935367) (lf 101715094462613) (lf 101715094462613)) (node (lf 11732696719070564040734) (lf 1116998268757737526) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6510321755) (lf 16443179088) (lf 6510321755) (lf 6510321755)) (node (lf 3318163) (lf 765696604417376282) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 1053965465221333003) (lf 4362346513) (lf 4362346513)) (node (lf 109964384813188) (lf 9150639008433912496192) (lf 109964384813188) (lf 109964384813188)) (node (lf 15504007363) (lf 7453232278088559411208) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 828759099599880230) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79791760533807327459983364) (lf 3408231) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 1035922479140667432) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097415308) (lf 9372063010803357253738) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943791) (lf 765694409957523478) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288604689) (lf 3624206347) (lf 3288604689) (lf 3288604689)) (node (lf 450611) (lf 1144008871808253996) (lf 450611) (lf 450611)) (node (lf 1108004269683425430) (lf 1103492969715548186) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16711884985) (lf 104463537406014) (lf 16711884985) (lf 16711884985))) (node (node (lf 119309428007049) (lf 109960223162440) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691421873) (lf 119852807913526) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701903) (lf 134703731048522) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 8191093047033168429088) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880453030032) (lf 774702701744554008) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1646665) (lf 8265123239698251857992) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219110) (lf 101164197216264) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244351) (lf 7969885243834116915238) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 118759604551760) (lf 1204357)) (node (lf 335909) (lf 9371720692151699734552) (lf 335909) (lf 335909)) (node (lf 14564270217) (lf 1144026463994544204) (lf 14564270217) (lf 14564270217)) (node (lf 16711999689) (lf 792714907673296908) (lf 16711999689) (lf 16711999689))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1053947873035026472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 81373256704012) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105521) (lf 747685509006147616) (lf 2105521) (lf 2105521))) (node (node (lf 12013756563) (lf 900814488306286603) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261784) (lf 9371864818334892130348) (lf 136352328261784) (lf 136352328261784)) (node (lf 16711884953) (lf 1103500666968145956) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 7453223278585886048278) (lf 2089087) (lf 2089087))) (node (node (lf 156136825372684) (lf 1035940071326973963) (lf 156136825372684) (lf 156136825372684)) (node (lf 5570601027) (lf 7527172407557188288576) (lf 5570601027) (lf 5570601027)) (node (lf 140202699612319) (lf 882786899952435208) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391773) (lf 747687703466000420) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 8043681219631762702360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634004080183119200394) (lf 1053962166686400596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071986469458493610) (lf 7453178237092054122508) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 385031) (lf 3359103) (lf 385031) (lf 385031)) (node (lf 12819243183) (lf 1144026463994478632) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 134701181468708) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 909817294615035940) (lf 2007219) (lf 2007219))) (node (node (lf 87421443301523) (lf 5637586955) (lf 87421443301523) (lf 87421443301523)) (node (lf 103366039781530) (lf 8634112148975479734316) (lf 103366039781530) (lf 103366039781530)) (node (lf 121510733439179) (lf 134701583564842) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 7969732114849716273178) (lf 2105593) (lf 2105593))) (node (node (lf 14966595743) (lf 139646433132555) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 1053947873035190336) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961569) (lf 828752500516749320) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457321) (lf 7305793448880598712356) (lf 3457321) (lf 3457321)))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 8486511163792654336024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849541) (lf 9150621008329054142554) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 7453232280287582666764) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 83568521052171) (lf 1433759) (lf 1433759)) (node (lf 11215841098488869093392) (lf 1117021358502264872) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564253847) (lf 1103473178237517846) (lf 14564253847) (lf 14564253847)) (node (lf 17114800375) (lf 1071950179735552042) (lf 17114800375) (lf 17114800375))) (node (node (lf 101715094462601) (lf 1008911876090232839) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117039) (lf 1008916274136809526) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321749) (lf 1103492972131467326) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 792718202181648410) (lf 3547567) (lf 3547567))) (node (node (lf 106113677910169) (lf 1144037459715145824) (lf 106113677910169) (lf 106113677910169)) (node (lf 56630151028807) (lf 8043699260418551283784) (lf 56630151028807) (lf 56630151028807)) (node (lf 1053968771877191842) (lf 7453250292487068925960) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3309873) (lf 855785095410728998) (lf 3309873) (lf 3309873)))) (node (node (node (lf 684626317392527492) (lf 3391851) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532857727317475340) (lf 105557411676200) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6376005711) (lf 134700107628552) (lf 6376005711) (lf 6376005711)) (node (lf 17114718415) (lf 882788000269369366) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 109955994943495) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 8043645201829859950636) (lf 1466515) (lf 1466515)) (node (lf 53332287332425) (lf 134702523744288) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007707) (lf 107762072289348) (lf 1007707) (lf 1007707))) (node (node (lf 7969822186296669536392) (lf 981894679258415176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197744801) (lf 136347495596086) (lf 141300197744801) (lf 141300197744801)) (node (lf 12913153249393756454942) (lf 134705073340496) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 7453250305681208459296) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 918817891967893528) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 9371927884122838220872) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007335) (lf 855758701360300040) (lf 15504007335) (lf 15504007335)) (node (lf 3408193) (lf 7969876238833885413418) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 909823887121399856) (lf 286725)) (node (lf 15235063971) (lf 1053925882802274328) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 8634112164368642523208) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 891787498379329544) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3162479) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 123151745204264) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1103473177297993736) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485263) (lf 999881590581215254) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 792721505079361672) (lf 9060384808) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 34638307680295) (lf 8043681230626878980140) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865689) (lf 1103475378200330276) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105589) (lf 111060607172682) (lf 2105589) (lf 2105589))) (node (node (lf 10404368998033136959498) (lf 1035937874518523976) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197695649) (lf 1117012562409111606) (lf 141300197695649) (lf 141300197695649)) (node (lf 140202833862875) (lf 630578719991365640) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277079) (lf 891813892027105312) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3539277) (lf 7969885257028256448574) (lf 1597575)) (node (lf 94569074278532) (lf 1008889885857595416) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 9371927886321861476428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609034) (lf 909808497985142796) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 774698310208405636) (lf 3506553) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 981894675969933352) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 134702523580428) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974899) (lf 891800697082265632) (lf 974899) (lf 974899))) (node (node (lf 10201768082) (lf 1035922479140667403) (lf 10201768082) (lf 10201768082)) (node (lf 12819341483) (lf 1116987273641623596) (lf 12819341483) (lf 12819341483)) (node (lf 1794139) (lf 134702523793446) (lf 1794139) (lf 1794139)) (node (lf 140204310388959) (lf 792716003158392854) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228128799) (lf 1144026463994478603) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 8633977051981774651456) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 999880490264281096) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178785) (lf 7453277329477995986980) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 126455515504774) (lf 9371846792941266337816) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535388921925) (lf 1117015860944044116) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 6272631652368769122316) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187979) (lf 3539327) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 136347495596072) (lf 12819226791) (lf 12819226791)) (node (lf 1531274456747122770) (lf 16443179156) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1859763) (lf 101166211039270) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768329) (lf 128651921014838) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 900825483422728246) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 1103492971191943216) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248821441) (lf 747682205907861530) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579351) (lf 1053962168901124186) (lf 14966579351) (lf 14966579351)) (node (lf 5704818693) (lf 8634058116775067467840) (lf 5704818693) (lf 5704818693)) (node (lf 1153045214564909216) (lf 7969732104954111623176) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260715) (lf 891802891542118436) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 15772000427) (lf 94561624227880) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 9150621011627589025888) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 909828289194442764) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140957193) (lf 1035911486239457304) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 918828887084285996) (lf 12953460911) (lf 12953460911)) (node (lf 16577716423) (lf 1103492969447112726) (lf 16577716423) (lf 16577716423)) (node (lf 2039929) (lf 1071953478270435376) (lf 2039929) (lf 2039929))) (node (node (lf 119307817394325) (lf 1053947873035026443) (lf 119307817394325) (lf 119307817394325)) (node (lf 1581121) (lf 112155823800374) (lf 1581121) (lf 1581121)) (node (lf 761933) (lf 1103500669115629636) (lf 761933) (lf 761933)) (node (lf 3260681) (lf 8781559990880253329434) (lf 3260681) (lf 3260681))) (node (node (lf 123708011454617) (lf 1117019160754192486) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490512067) (lf 9371864833728054919240) (lf 13490512067) (lf 13490512067)) (node (lf 195719646969892) (lf 7305703361494888349704) (lf 195719646969892) (lf 195719646969892)) (node (lf 3506485) (lf 972878685722574886) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 891820490707484740) (lf 548875)) (node (lf 12013887651) (lf 7379472332187444281368) (lf 12013887651) (lf 12013887651)) (node (lf 110514274869385) (lf 9371999941716876279880) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805726941383) (lf 1071931485487497224) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 3309935) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 139646432886824) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1103489669972656136) (lf 14966972619) (lf 14966972619)) (node (lf 9372022478413690945710) (lf 765696608980779034) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10134659219) (lf 126450682626059) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 9150485875051465343020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426767385) (lf 1103486373316771876) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007277) (lf 118757188632656) (lf 2007277) (lf 2007277))) (node (node (lf 981871590588432522) (lf 1117002668079775816) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9445602264933595545760) (lf 1144037459110920246) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101321375) (lf 720657313366802440) (lf 15101321375) (lf 15101321375)) (node (lf 3424537) (lf 7969876233336327274528) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3260753) (lf 909834882237677636) (lf 1335443)) (node (lf 1368103) (lf 7379562404179991855128) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 8634112166567665778764) (lf 129206509478091) (lf 129206509478091)) (node (lf 109412288176132714901618730) (lf 1071938084570775564) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 918828891447050372) (lf 3375485) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228243499) (lf 1117002666804314152) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 134699570298892) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 1071944682177413152) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 105557411676171) (lf 1237015) (lf 1237015)) (node (lf 12819259563) (lf 8634058105779951190060) (lf 12819259563) (lf 12819259563)) (node (lf 50033349713947) (lf 134701315129382) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153061708850118846) (lf 7231844337501482516506) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 6375596059) (lf 126452897726548) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 8043699256020504772672) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517664) (lf 6272586614173472079880) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162407) (lf 882806693040783396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 981868287690965016) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132727140365) (lf 1144040757645852756) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 7305649320498383061004) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695889) (lf 83572212170776) (lf 1695889) (lf 1695889)) (node (lf 26941189365801) (lf 1117012562409111592) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967054547) (lf 107762072641604) (lf 14967054547) (lf 14967054547)) (node (lf 2023543) (lf 91269397872678) (lf 2023543) (lf 2023543))) (node (node (lf 1261056276323049480) (lf 900825487650652224) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 69823216672799) (lf 1008911876090232886) (lf 69823216672799) (lf 69823216672799)) (node (lf 990912328639266970) (lf 134703329247300) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227907) (lf 7231889373497756303386) (lf 3227907) (lf 3227907))) (node (node (lf 4362346527) (lf 1035951068658057312) (lf 4362346527) (lf 4362346527)) (node (lf 112163609419970) (lf 9150593972437638709312) (lf 112163609419970) (lf 112163609419970)) (node (lf 876643) (lf 828753600028393480) (lf 876643) (lf 876643)) (node (lf 3440941) (lf 972867685371740196) (lf 3440941) (lf 3440941)))) (node (node (node (lf 40134926016521) (lf 3506533) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131685) (lf 94563637493800) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 9150639029324633423974) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943847) (lf 720658413683736598) (lf 16040943847) (lf 16040943847))) (node (node (lf 2214731785) (lf 1143997877296545816) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 1035922479140749356) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568621060294) (lf 1103472078994309146) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 25233924184) (lf 12349243472) (lf 25233924184) (lf 25233924184))) (node (node (lf 101715631349897) (lf 918844280247222279) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441187619047604256) (lf 1053954470104891446) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123160135155916) (lf 134703462613062) (lf 123160135155916) (lf 123160135155916)) (node (lf 3195149) (lf 7305649331493499338784) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453079192) (lf 1144042956669141003) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15503777987) (lf 1053952271081701448) (lf 15503777987) (lf 15503777987)) (node (lf 61029808365607) (lf 8781442887394336833544) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424567) (lf 882796791798988838) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 999906881764573252) (lf 77978150488493595035746308)) (node (lf 303139) (lf 8486276976612030644248) (lf 303139) (lf 303139)) (node (lf 14564270277) (lf 1035940071327039564) (lf 14564270277) (lf 14564270277)) (node (lf 9076870067985174806694) (lf 738671712144752652) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 3391859) (lf 1663115) (lf 1663115)) (node (lf 6936768500368374268044) (lf 981890277923356712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 1103500665089097736) (lf 16040845519) (lf 16040845519)) (node (lf 1958065) (lf 84672328106010) (lf 1958065) (lf 1958065))) (node (node (lf 10403111059) (lf 94561624227851) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184537) (lf 8486421102795223040044) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101272217) (lf 1103492970386636836) (lf 15101272217) (lf 15101272217)) (node (lf 1941693) (lf 828750302432985110) (lf 1941693) (lf 1941693))) (node (node (lf 1279072873855795212) (lf 112155823800331) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 1597507) (lf 1117021358502264886) (lf 1597507) (lf 1597507)) (node (lf 17114587355) (lf 792714907404861448) (lf 17114587355) (lf 17114587355)) (node (lf 3277083) (lf 828753601907441700) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3424597) (lf 972886377069412422) (lf 1089541)) (node (lf 56628540137507) (lf 9150449835259330035736) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314800843) (lf 9372062994310682837068) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207851638955) (lf 6272586616372495335436) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 253963) (lf 3473789) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 1035940071326973992) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 82473305202710) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 855774099086491684) (lf 2023669) (lf 2023669))) (node (node (lf 10256632912558071889926) (lf 112155286749195) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 104466222563498) (lf 8634085127377715462188) (lf 104466222563498) (lf 104466222563498)) (node (lf 104576584816600607743361050) (lf 1103489672254357546) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105599) (lf 6493992588950267789338) (lf 2105599) (lf 2105599))) (node (node (lf 10805829787) (lf 136348502523988) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 981890277923520576) (lf 1613893) (lf 1613893)) (node (lf 123710025212065) (lf 720650712538939400) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309863) (lf 972878685588357156) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 1333091880732491784) (lf 1116976278525345816) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 100344827939109294114947084) (lf 8634085152666482901082) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941709) (lf 8191093036038052151308) (lf 1941709) (lf 1941709))) (node (node (lf 1302663) (lf 900803497418096664) (lf 1302663) (lf 1302663)) (node (lf 35737416605713) (lf 1117015860944044072) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577716441) (lf 134705073782878) (lf 16577716441) (lf 16577716441)) (node (lf 8523800679) (lf 882798995385647146) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954929289) (lf 105562176651328) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575599) (lf 918844280247222326) (lf 12953575599) (lf 12953575599)) (node (lf 6241869909) (lf 134704671424600) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 7969759136447480545306) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 1117015861950873696) (lf 6510092321) (lf 6510092321)) (node (lf 112163408068740) (lf 9371999937318829768768) (lf 112163408068740) (lf 112163408068740)) (node (lf 15504007331) (lf 747672310303211528) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 7305703377987562766374) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605864921497911300) (lf 3457383) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 1053936877918584872) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 134701181263908) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 792716007721795606) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 105562176487464) (lf 5436088337) (lf 5436088337)) (node (lf 417827) (lf 7379562415175108132908) (lf 417827) (lf 417827)) (node (lf 1108007568620961942) (lf 134700509823002) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 9445854497302812229816) (lf 972881983049498686) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6789122479188201341064) (lf 109956800512011) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691389105) (lf 123151745450038) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701855) (lf 1103500669518282826) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211535) (lf 828753601639006240) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 83566507917336) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 8486484168583169130568) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400238163494748198) (lf 972878683709308936) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3277119) (lf 972868784883367974) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 7305793463174249873470) (lf 1335429)) (node (lf 368677) (lf 900803493190090776) (lf 368677) (lf 368677)) (node (lf 972888033719779464) (lf 8265123241897275113548) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2040009) (lf 101165003014156) (lf 2040009) (lf 2040009))) (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 1116998268757737512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 1103469879031496716) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753462198448) (lf 792721505279934496) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 14161240211) (lf 918828887084204043) (lf 14161240211) (lf 14161240211)) (node (lf 16644513944) (lf 981879282807242796) (lf 16644513944) (lf 16644513944)) (node (lf 136904298930377) (lf 1103503965503078436) (lf 136904298930377) (lf 136904298930377)) (node (lf 69826438225983) (lf 7969732112650693017622) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 156136825421836) (lf 1053954470104891403) (lf 156136825421836) (lf 156136825421836)) (node (lf 5033746499) (lf 900825484228100160) (lf 5033746499) (lf 5033746499)) (node (lf 17114587343) (lf 891794099207192584) (lf 17114587343) (lf 17114587343)) (node (lf 3440925) (lf 7969741127546529169444) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8265042148516679974936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478226456714) (lf 1117012562409111636) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1062978719843958954) (lf 693631313797922828) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 119852807913512) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369477) (lf 90169886597156) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 90169886244900) (lf 2023651) (lf 2023651))) (node (node (lf 10268893331) (lf 119852807667723) (lf 10268893331) (lf 10268893331)) (node (lf 104465551409306) (lf 9150620983040286703660) (lf 104465551409306) (lf 104465551409306)) (node (lf 121510733373595) (lf 1103500667370799146) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018081) (lf 8781388854094412939290) (lf 17249018081) (lf 17249018081))) (node (node (lf 10671579287) (lf 1008926169741606923) (lf 10671579287) (lf 10671579287)) (node (lf 5167980613) (lf 1116998268757901376) (lf 5167980613) (lf 5167980613)) (node (lf 1153045214564942040) (lf 7231862342004387381256) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522857) (lf 7453367401470543560740) (lf 3522857) (lf 3522857)))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (node (lf 10994736874783114616842) (lf 9150593950447406153752) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 130305886871749) (lf 9371981937213971415130) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324327) (lf 7453250294686092181516) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695903) (lf 981868290710913048) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 1144042956669141032) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577667223) (lf 1103478675795738646) (lf 16577667223) (lf 16577667223)) (node (lf 2040055) (lf 101166882127920) (lf 2040055) (lf 2040055))) (node (node (lf 119307280507017) (lf 1008911878707740736) (lf 119307280507017) (lf 119307280507017)) (node (lf 140200686117023) (lf 1035937872303685686) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 134702925742142) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 7969786158045244817434) (lf 3383707) (lf 3383707))) (node (node (lf 123705863954585) (lf 1144037459110920203) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027628456416746422278) (lf 8265060189303468556360) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315677253) (lf 765686708812726280) (lf 7315677253) (lf 7315677253)) (node (lf 3375413) (lf 882806693175001126) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7379382255801213173892) (lf 3441003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532859376786243596) (lf 109955995058216) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449747535) (lf 1103464381204840456) (lf 7449747535) (lf 7449747535)) (node (lf 17114718383) (lf 891795199524126742) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 109960223064104) (lf 11879456909) (lf 11879456909)) (node (lf 20669939748) (lf 8633941012189639344172) (lf 20669939748) (lf 20669939748)) (node (lf 66526963769429) (lf 1103489671583268896) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007725) (lf 972885281584382020) (lf 1007725) (lf 1007725))) (node (node (lf 7969822190145161576584) (lf 1008916274136809479) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115557171377) (lf 139646433132598) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913288357932668928030) (lf 134706147213392) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326223) (lf 7231916398394055458848) (lf 3326223) (lf 3326223))) (node (node (lf 3422904355) (lf 83568521183256) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453641) (lf 8486511190180933402696) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 7969849198544423469064) (lf 16577847527) (lf 16577847527)) (node (lf 3440961) (lf 909820588586516522) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p42283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45968b281daa38706b404591c2a38b169483c47b786121eda8e1c10b06121d428e0c039013946fe0ac81ea8efb03143be91bd90ae223c33551bba2c61f128dbc47900b60e7c8db51b980b646de1ff83e0a36346c406251b5915620a425251b380b60ffc1f151b18ef2458c03b477f8efe031209ac05b028e04d28cbc5ab232d46be3ba80c4a35b09b416e51ab882213ca116c22d0479225e45988970d6946a602d824d007601ca8d3c2eb072146968b187daa2970da4170511d8b5612a23dbc05b2296215c3db823b0022001c88e514b80b61da43c4914a8fef22343fb47a7818a1e9c0ed51a384da0bc28d0c7850f2944a600b80c522521d323e4c8570f91467e101829c90271fe44095143a28603128cec04f23370a1c8ccc20304451dde3bb80c4a0bf031482f84a2a32f0314254905fa0be1dd28cad18106e5464e8b18770a323042c099510580ce441212dc08d04b51f8645987e0a31f0b4c1b9518d89f6170a8c5c6f50645462641987f90ee5461e0298122a30b03fc14782f0a243024407f828f2241460e0f385c8a30322843ff47558eaa20ca8bfc89f21f5090615d8240a2fb1bac8bdc705113e22cc45851798fca1ef644987bca21703148858074a2ef44341805175895e141c2ab86eca20b0aec88248479166211a450c8a3114145ce3be80c4906b22cc41a51718b9a414245ec8bf117a43da8b7c10102ae01f28b6c4970b451ebe07d87aea2d701940e281428f87031489487c28f8322ac3e0516981f601f28b3c04921491ece44d87b2a2cb1ea48b1c89b0ec9458602e81348ea301743a8515f874e11d28aec2ff221b43d43755093808e424a3f0c7e105fd1dbe456876ea0ab443416e475f8d6a1c1482a88948e4b1d7c39251178bca1ad488b8866a29b023402f81fd229a09748adc7b122b322b43e1515780be45328a1c77511561db28a0c0eb04ea0b723d7c09122811d5e4098755818a1d5c3bf474b8f5e1edc3a587550ec220448a151558ef203128a1d14300ed454e1cc80c507c21de48a8c89b1019453e3db8857102145360fe823ca29701cc0028132a2931dbc45687d8a28f451c0625145a28a03123c2c89b0f09451e3c2889b0ef145163bd908f02651d4606287790ea21e1409d42df818a1df416f87dd8eaa1f728a1c00907c1442604891088f0322ac3c05141808a029a892c05d224944fe02e803b01de051c89ec07322770314885d10b0ec144e6163913780ce09023cbc88d0f2d44d60ae84f4a23344643d75133835604ca898c8ab0f5d44be031807c8f2722b43c9512d91562022895c0c50ef21d4440683dea25322b43bb47a7a2161e9a893c0cb05e144960859123818a1de43a887850269448602780a6a23f043c0a147878f0e22343da511d826601cc88dc781223322ac3b05117917e2252840c097210144563aa87b6a227230443ec8b310f908b63db80c50eaa1df2112c225003e08b2888c1fd0475443e16c910d818a1f5c885c8ab0ee9442602680a6a20f019c163910584020902041c0630105440e36b91018e461d7e45e875f115f22bc38250ff87b613d2823c6d1208d43f624985bea1f71b4437550f98aae435a3f9c7370cee1cba3aec75d0fe51d6e105820d0d951bb6263883b0dda1d6c45350f1a1e222f287bc6d121c143d644f90f391661f823acc8a10eb21ffc1b550f18ebe227437650ef8da21bb2876d083006943ae36c8724a1d307641b650e78ff61fae45f87eaa1cb20d4459885ca1c7075c1b650e18df21c9286fc6d50dd51f8e3f1836d0eb21ffa86ec8bd117e1f7a86dc301210b1c1484287e2a1b30bd418050d7895e131a86ac6570e35434e17a90d1846a0c3a44cc8990d69433e3cf8837914620da422c845117e1e6a866c6dd0e5d1e463ad8790a19722fc42250c9908a22fc44e50c7820a0bc2862c33906760bec13550c38f3e430645187e2a17f0bbc17380e2a17b00bc01885dca1770844162826aa1730b0413550b78ca615ac21a846aa16b2284451885ea1671b641a4830ea163007401883d0a15f0814101833ca15b0ce419e809504060b0c13550ab86b60ce2854c4e909c20482853c063020601f2852c063083a020a851c113024513de1d684f6a143025c24683ad0885427e16e909d8f5e22ac3eb509b86860cf284cc3450e35425e06780df03d9425603486e507e5424e031810102c601fa000c009000a000423d83fd07be04d4848c80f211f22343c3508d87e617ec30286caa117025419e50898bd6421e382886b210b228c45a5083840a081c3655081891e110a83fc49701c541f62b68470a0f71afc36284f2a0f311e425350778ae616c283ac10100c605bc03e50738202018c0b8841900fd41c60b3852490a322ac428506f82a241b60878124a0d715b423a41f58192035c0f841ef83ea032c0f750698cb61c6a833c6cd0dba1bda832c0dd03e1418e031810301014186031841b0101417e455882889ef025c246843a89e313dc36084f0a0bb06f40f581ed0e8e16dc38d505b8e0a0dac45888b30ff941662ac86fd0846191c29890578e0a211482ac8bf115d414e37e8647084618aa828c6eb0bca413e44f8869916621a2826c6bb0cb6412e2b6871aa0931bf42ac84230a6d411e3758723113a411645f88bca087047c0c750418daa1bb281fc6ed0d4e0bfa124c2090582092281ec23504a5) (q (ReplayFast.packedGroup 6 0x46fe08291be8d271a4c38d50358bb6483a819d03508fa121c8195035a07211ec81a52978bba1b2a94ac10503d54a4e2c685bea5230ec41d786ca8f87023415787c2a51f4564130528d8ada11aa945d1190479464618491910f0e08ea944c67d0e594a1e0fc91a9223208ea942c41300fd4a0e3a2838ea50316dc0f8527f881a0fca93ec47d10c549ee8428302a4f303fc884527780ca0714071527586fe1c6a939c6e30e7216343985271881201d4937c76b106612a28dfc1b9237d49b60e38142a37f0e0c8df526b8ca618fa934c65124cf19c431e5245808e4912932c2bf05e1498e20e817aa3e301948f852618a4e061a92fc73b0e5d49761ac80e2a4b7072483f52598b5a128a92bc39907bd495633980e2a4a70ea41ea507f859641fa928c6510c7d493e20c8082a49b1d843c0829aa49700cc114429585fe43cc3fe836a85270a54149871aa437486c3b0524790c61dfc3b08813248d49262048078a48f01dc00483dea48b05a4897522190ae19a2785c4771e0e11f423f8f0b1e1a07249105243804a088a8ddc271007246ea920d083045548fe8b18076a47b0e941f951c381e210248e151af835646ba90bc0f1054a09bc90b523b8d6a1f7a91cc049225d48de1cc83e0a46b0de418c52338dc61cb2918c655053148be0878142853706ac0859160852f0a6c38b8296a45b0e9420683d4a45720a42515229809e03f414980a6a44f194c38d52258e560b2c1b25223a10e17a2910c2cb01c5487e8658530a43b0d9c18d521b8f0204d290cc3a507a9485e0fd803b237709748dd8072a3d3195414e51df8fae0b728eec70510060db21d4c3ab07521b2a8edc04f052a11a405551c7835e218a8e1c47f0949419e39a9066a3830b2c8dcc7390dc6163439651af8ec21e048b0514f8fd61f7a8a6c1012297058c8a1c047225d44fe3da908f027544ce0a39132a23b1e1409d50eba29e0f823e3c7c70fee0d42846c089228508b602f822c8e4b1be4392508b80d24232823c0f923b922fe24091da8e9701843a548bb834a44fa45cc0f3238d22de23e911c91670aa48a548b18566470a456c6f9208d22ae049908a9147018c8f4489b80d2477a09ac1a50269226623d91b8912702248e04891855a4532447c6f921d501de02d807680e7016c039407580b601d203cc05b00f118be37d862e8c571bec315462d8df618b2314c6fb0c51189e37d86268a6b1bf429a45318dfa14c211dc05f04750276044809c84bb023412e41878116061a1f0c06107c1109e047842687bf01841ef43e580c20f921f1c06107c508fe02f823e847b017c11e413b80ba04ea09bc05d026d04e602e8138826701740994425811e1092130c08d04c110a604784288e431be439045378dfa14da299c6fd0a651c8e37c872284bf023412f407d80ca01f2446c8a311311fbe45187ee8f1f228c3c7486b914621aa443c8b311611e76459879c8e9f226c3a7484191362102431c8ab235d1d264558748902b22ac443480591562052401c80510051fa640287e88fab20143ea47bf900a1efa3d2c8050f4921864318860909b218c426483b90c620ea412c86310491e8e43187a29103224c4404877912621da411c893104521b6449886c8d6b22fc35a487b917e21ea439c8bf10e51fe63fc889090b31fe442c48338ff220ca42bc857111d215644688549087223442147ab911a1eaa3a6c8ad0e99201e45688068e0b22ec38248b591721c12458c8b10e09225645b87048ea722d438246b5912a1ad200bc753002d1d3e3a780168e9b1d3400b47498e92005a888c05f222144ce085805d2265485607d8045225d09060338240a177025485d50b9812a42e221dc097087502be04880ae81570244055443d812e10f2220c0970881091603382448487019c121424780ce091a135c09504d50fce03483f2828701940a1407f80c601fa042c063010902a604880a8814f024405340ad812202b2040c06301011bde36686f6a087024c821418f8126063a831c04920c541ce02590728493019c12452138e721c6a908c065037205640a1511f837201940a8911ea41f176401a47658eca226c3ed82e08fa3224c3e8520d8e8616fa905c3450531482603281b902ae050a903c65b05310b6615480f506d20b628b7c0650372055c8b75169808a01948b4520584960b728c8c1ad00be0c248c847f58f0a1fd2901c5a3240312d42a751ff8ce20e4e39b873287170e4c386838a903b1fe440e50a78092429a03ec04700f947f601883d6a3f7087482851f98c3e0c6a8fbc20123eb0b248f9c0670c06090a8f8c1b901c51dee0a984f4818b03143bd888d10aa15f23e1c7c304c147be162868e8a5f018c02480808a5714bc295875ea3db03f40f551eb849641528f4c61b0101479e3bd80c4a2d305748b451e5809241d28f1c5210b914786012801f23bf10540405143a28602728b7c143003a45ba03ec15300f947761ff84a4901b02343a84779818a1de444d880d236546d689687608eeb03148da8774a3b7016c0478757236d47663c9880aa3af01540945111855a44428eac80b102f22b440b51d3812a0ae4071443f812e10fa8e8c05b018a1dd4455876100ee001c11651cf85da038a8e6c0c50eea1de4455889b0ec2203403a800907bd110e04b84429013202445591cb905212a28e4c0670576038a8e3c4050945) (ReplayFast.packedGroup 6 0x96419b4291852203fc0554989a1821ffa474c2351fb921962e685e48f1f173488b412d8e821c6a093c12d003a049a145c9b10f1e0a2c4f0861f13c91e3e4f089e50f1e14544e8478fa5f6022c044819d13c227943c781d313d11e3e3d288650f3e20dc3c784fb25f627844f285b30a3a14644748989099a10140a74e6b8f3a21724f4c51d11d1270e1618364924f194438d490f875a0fca40fc7a503390f661a183d88b3b21ac43f445586061ac42f443d98cb21c6a145c59d0516115432d83cf879e00841ec4455931226c42ce834308aa270a145c98913620f044c489b1103e27442ce834309fa11544f089e50d9a02240468e6b1ffa0a2c487459d9362207c4e8859d124d270e4f089e5133b1b34487c73d0e35232e1d383d08b3b193404680890b3a27a437c855d121e225240fc989136211544f089e50d9a1cfc40f871b11960d0c3268926919727844f289891362023c04588cb257e270c96292d313394c3641d88b4a5a71b7c25a8583253613bc218842d07e54b1622a856513c2279439f808b011e02241de8459104e1e942c1819b039a170a40fc9891362023c2b280890c864b4c4ce83bd08b2207c43d92c4a5a7190c2ce89e90df2258c96948cb936211542b2884f0f4a27844f2873f011602240cd81cd0b9111562a9845513a2232c2b68569109226744e18837077a4c2e25784ca88ab154c045808f011213f498592bf138615ac4ce849f077a1154410883709994c2e2a9808f0112212c411930b138615ac4ce849f077a1152985c849106e13f42a984af26130f0426253078ae615542d753058c8a4b42981c83510d2178c35784c4a6031d0c2e452ff8ae21c8297ec2f506920c42316c895110218b23e6c87b0f9927864f092fb8aca26c297cc435253527860458089033a27844e1808b011e1e7c3cd90cb218214dc96fc6b3060127864f092dea5ef099c84d52df8b3a27a437c88b50f464b7a979c4fb0b7d278625a92f313a215a42c185490c8a192c4ce843513c14bce979889f0f3a4b7a97ac56b086a1522979c59d13d226c427f90eea5e31e8c45a50b5a16a1ba2977c5730a694bb6045808f257e4ba625792c19092473e41b84c6a34f227c374518d8e8a1c6a4a2c8a1098e1a94374459d8e6e1672315c4b50a9516768c689e10c5616744e88945138615a42c392e92582152c39687330d6e469a8c6c62b0b3a27444a289c30ad2161c97491ff0ce2152c39686bf066618ea315c62b1096220496249458b3a27442c68944a0a70b948e749458c56212c440859d13a225142b6899d2466023432e867120a627824a2c9450ce24b044f049458c56213c3d28849114216744e8808b01121cb436e894513ca156c0cd9041039a4632960c62b1096220432292c0a5d70d0c38d52e98c56212c44092c50d761b0438d872d0ce24b044f086490686249a315c08b011e18ac25692e91386156c29b52e9896a18aa95fc557257d4b5e33f80e28c5716744e888cb0b1a26c42b2808b011217142df81cd09f64ba496b819b0c561e7c39888a10dba251482089e4a5d316744e8858d0116022435b872d0ce2066c4f087a10c8a2204968462b8b3a2744465858d1362159431589c325cf469c2a552e58dd24b8e8c0836ca5af022c0448657258a267444285670f4a066c967c1cd0b894b1632192c4a5931f5413e51a786521c6a71ec6e30e61258e44088948c57022c047862a9197022c04785530ad2270c315d2bf1361167631587030b3a258c96487a310021e6c86581d711960d1c1b648cba59e18ac38186e30116023c398872f0ae219c429a89e11386191c96b459da59e1c6431587030dc6232c045808f011202341ad87310e5e15c424b92e30f36432c29a89c30ad614ec29c859d133a3d4c71e864f058a4aec8d38926a5c71c0c96fc08b01120672967c62b259e191432689e1124e19c41a182670e361ae431d52db84ce18ea315c56125b6278437d86e3011e023438288af0f4a21ec315865d0e5e0d6c9658962a5b74b3c96d92df12c64b8c38d86cd1362279427f92c90f3e1e9445087050d421ba2971c089011a4b2c1a187a1124e243e3e8890ea5bf4b7c4e186e306b64b862cb8730a5bf1bf4045808f115e26c486592bea5bb099c19b52dba5b6258c96487a10f4a208c96e89c30dfa1c1296ec08f011215ac4d8899d078a116296dc6e306b64b66338872ea5af15ac4ce52cf8c864b3c962865110f6278437d88aea5ab080c13552d38ca62784968c08f011a4b0a967c643011e0224046855f133a196c329892713c2173c31688850faa243e13e821b121d4b36450887ea2f745ec37452cb8ac24b260458089258f075c0cd52c1811e023432e867125814b16047808d0ca22784961c5cf0c594b0631589e0a57f12bc29b52bd80be20448a8911522aa003411e52bb812203f407152b9803a088a95bc7170e3211aa95ac56b0a9d4ace02880a8a56310fc22183a720d5398e07980e701e2398a957c3e1236a01da1a8c2a906d20d42956c5d30c714aae075844b00820272954c03d07f60f84953d1b500e94a9602280a8a413045c90445958b2a4a8e25a8548a543196c23945438a86410a2e3c5210b83171c38585c0a53f040c830c04b20c14a760d88309026546ee078824f055a07f48dd529b896a15a42c18548a533050c26c8180a41f03b4020844d0139))) (q (ReplayFast.packedGroup 6 0x6ec0714ee7820a3b760de80e29db74054202901c9dab194431c4e91809201fa45ec8bd11393a3e82786ea864b01941924e898b9e17a2740c05724a539f66c480e301260cf273ac449088e388a6edcddb064139b61df8423205d376e36f81bb1bb5398e95383de9bdf38ac0a58e109bbf1904329843a9bb707cc6eac5150e7e1e0e18c86f6864b01a42784315892a1cb2186c0fd1c510b5618686a7062904361bc831902de059419882d51b1a05140b7817302ca056436486c309e613d476a81bb06f2489408683250d8e124c0348d891b0e0b546c581bb092601a46c48379244a37546d081ab021645843c1881722b236546d482b10c4a1214213801504c137566d084491b45373615e82f085ab1b1c36186c902e6056427a81bb06f213cc912849300d23b546c48165021a0c946c383db0ae2051401c80e705aa373474084491baa01d42048e849bab1dac41980e703e2278474485a5081211fc2514dcd85aa05640b28e8285ab0434073803903761b0c364817302b213d4279849300d23b546c48379066205940a282d51b9a375422484791bb60a8c16382bd1bbe1d843b4876b0f821f7441981f10b4a128c2048ee71ebd377e039807508123d7c1278f489bb70de436481730d86056478684f29bab0b5407380390d8e06ec1bc9225092601a46c48331064a361c7b38f65081201d43b4876b0fba20cc76e8f530562039c16382bd1e8a3d6c1278f569b9b05140b981650d921b0c0ac84f309ea3b5408682d50d8e06ec1bc9225092601a46c48331064a361c0dd922503e216347b18f551ed20d9431282c7057a3d1c8dd8f5c88cb218445a432583764bea16ac0e700b602240dd849300d236241bc92250d8e06ac08591610f06423c3c981870a4e361c16a83251dba0a8c15e91e7200e121480543258072039c08581ab22c2423c3b3807501120c9216ac0e70072042c0d59161211e1d9c03a808905aa0c962048f091db63c541588dd485ab00e4073810b03564584847876700e609441278ecf220e3afa086c1bb0d861b240b9815909ea13cc24980691daa36241bc8331244a05940b78145021a0c9404581ab0216119495d82a305aa37346ea8ddb01e2448c2428f129bb701a40dd849325760af47714dd581e611e48914dcd85aa1b0c364817302b213d40dd837909e6124c0348ed51b120c9408681ab021605148b087830f26061c293816502de0cc423286c70376489424980691b12361c95d82bd058e0a8c0488145021606ac8b0908f0ece022c7368dcd01e23c2c8914dcd9fb23e9c80380f323510b560dd83790d9205cc361815909e6489427a849300d23b546c486c7064a04340d5810b028a45843c18793030e149c6c3864102ca05bc198846525760af416382a322b21e1416a8de91bba37540fe825b1cda09bc6e142d580d206ec24992bb057a0b1c15181ab011601746c48379244a05bc16a8dcd1bb637bc0fe82d78c4a098216ac0690376124c95d82c7054636241bc922502de398c8aa80f91bae377c70781fd0c4a097416a82d71539398e0dd9225090a11e47074d89812a0b0c0714465828a042c0d5808b08c9361e85084f70b77194c31d4465837648940f8858d06ca0a8c15e8e1d08ca36246c380f92589119673192d2864b0de436481730d8605642798ed509ea05940b782fb22720cc47098325065e06ec198922500d2124c35e92bb25020af47369069006e3a446c684650e3616ec0f8446580d2124c95d82a3028a03c42328e75049e01cc3b0876b0f8220cc74781fd04b609b413780ad1e763cfc79e8445238539d67a08f4b1e8a3ccc3128251242d119697d846509ed32de0858e12821b1b240b986c302b213cc27a8069092605940868cb69cdb48a402781bb20d132de0dd8e771c220af495d410d83760de436481730d86056427992251daa13d4249816502de051435e82f3068e3d6415182c7058639cc7088e751b163a2412780f103e216ec2db832506621c6c7368cb700e604343b14cb7807600f473891db1cf9043604681fd00be32dc03987612262455c2f686db0bde0c443f68897021a1d341cb839d07e6103473e4469874a014423483d6a0d31af40f885bb0b6e029c83480a8a5f7160c0f84f5986f23c360dd8edd86ca16340f84ed98ffa0db276ac6c902e61b0c0ac84f30ae213d40b2816f028a0de40dd80cd01ca03f408283650b2e1cac197833105f63b5476c8e1107b6278473a8e831b1610241528271007201d43b087c104b607f489b8e729db34b4c0448edd1db23a5c78982a504e206ac085916122461e0c242915925f63c1a76ec0891e1a3a3c76e81ab02160aac9624f0d81120a941388f0d1d323634204803900ea1d843b4876b0f821f744198f59226e3a32786c1ab02164584891878308fe11e48ac8f0d25f7097c31190a0a5a7386c7178e131c52023415281ab02164b1623f912380ba448a7acc24f1eae3d6413881fd04b53d5e8e182dd088a112413884f71ea53b9e7ab82711dce0b7479e824f220e3d22885c05704513b9e0fd827304b53b566cb8ee51cee3b8c70e8ee71daa3a4402d8409011200e423f82b10356442a8a3c7390e59445e080817100fd3ff617483450cb63a1e051829c93d30a940fd826f04b9279607080cf0486007c040490f891a243a4f0ce851d0e135473f49d1834a451c09c49b1868e) (q (ReplayFast.packedGroup 6 0x403a7f9c761225a0f7a7ebc02700320f52471c30911e5187630e88d111c6241c9f2806900c6009c00c83f507820f5470283ff205924368d487610472218a471c06900ce006401288e3121a0ffc7fa824d04523f22486c06300320094114821d1b8d238e0338019004a08a448693de8c3b4f8c7eb874124ce18744714fd78c3e3f5a14ac2f505293f5e7eb88d100d2018c01380191fe60ff4204840307aa38027f9c933046a18644c34fd791a201a40338ff31fae4efc7f083190c3e26042d68f7902ca3b2a9dfc61f08f603cc7f9806900ca24cc9f086df09ea12d42568067004e0064012822907aa4f9c10e8f9925530e649544fd780ce018c00c8025045208746dd4f9b9f3609447eb4ff380d2019c03183fd0812374a468c06900ce018c9e293dd11a24f8c9df93e91bae3fcc200861f12e94fa636f806900ca13d436f93d927c64efc30c93eb12824fa44e753eb8dbe4f649f1861f0c324efc27e8933130e4fa62cb84ad00320094114861f00ce009c00c83d527ce08741e08f98a7cf1b6c4bd82f5043a173437e923b05fd4f8e48593e327cb187c47f53e389fa241a9dfc90d277e18649f184fd135d4efe2f6823527c613f449d490d8c32187c9df48d1a7ba4f14468890ca7b7092c1268dec9e574c9417f490d80ce3fdc00c802504521864031890d1f9e0934705490d91e63cac486503ba34a0b72795c0d700d201947959037061217c4814922520754f6606d80d700d201949ec85a291a34f6c9e280670046006418b88d111c604a476853df843a3e7a471c023003204a49ef88e311b613f430f88d6a7bf019c0328e7300ce018c0a58d9291a34f6c18b93df0c3b234430e93e111c6236c27e88d6a7c34f84282850113014f864d5850b12e9234646893e127c614044d7823512754f8e4a08235139d4f864858501120d4f7e9e280631c164f6c9e293df062e0194011801902523a129efc31701ae032401180190c3223440a3812903da3aaa9eed3c506494f364a089cf046a242a468c8cd279a23429edd3c5064a036c06b806900ca407439a85a30dbe4f6625a84f4a7af1d0480e53d59b323a840a38e78a27f44fc11f53d38046006409453d18692223c1b593cf9006231a9e2c6f527894f3611a88e6a7970a0417853c986b64f1e1a08390a78b1464034806700c6009c00c802507aa08a480c8fe51bea404c7da83fb049a23fa9e1c06700c6373c7ea82511f2d4f06127824d1f454efe4998235130d4ef611693bb802a0f929dcc019276f009411453b58a7e10ea9d9c71325894ec620e8084a75f1d9c40783ff275b0f7c9d5c00900e90d460d38350a7530a9c116474b8e9608f2109c6c50d92084a9d3c34306714e961cc83f907bd4e8e0fc93a1856a08f29cfc4a3247f48fc416539d808a03ec03f524f8096493a9cdc49507e54e663048f4aa5131cdc944539781be033c0ad81f2a72b033c066872b0d1d4e4e1d3843aa7230aac0759154a71f1d6c89b481b884e199c42b881aa71b14b40c3538b80ba06cc8b9538981fa029a9c3c4b7076a1b2a9c2c54509ed4e0e156823ea70306c409d537f8ad610b42ca537d81f602023e5c25d0f961fe43335323a646199a9bdd3710d954de61b684c7106e1ffa9bbc5130b7d4dd60f485c4a6e74aec9585371892218c41da843ca6df22544408626a6db4ac483e536b80ce090c01580e2a6d3227c43485e2a6cf21140cd536586821c6a9b1c6770dc21cb29abc64b26ad42663a39098a6c3011c04144c98782115426486af0d6617a4992830088ab20e441e886d0fd211529afc6b106054d761e0935b8b9e178a98cc6a50d4e4c629acc4b50a92243c27c5357877e178a9aac1bb1b114d4e2e6864b0bc6114c9a8c82510dd4d3e44a882308b54d362aa85730a614d2e433887b0c4d4d260cf90cf099547f600e91fca68f0d241b6534580a202ba9a1cfd31fc618947f5534180724232945d28b00ed1fce37087f2a67f00ac89b446588ca16ba99ec51520394c6e2b6931aa0d31944834533b9076131299cc65d0e454cde443889f0ddd4cd628d84f2a6670d1c939531b8cae4c6a998c6d522f94cbe180932d8fd222a4374532ba1820c02994c091012a473c14b53278bca4c9643687e4a4ff0d14048809505d649fa991c85722e54c8674d81911c2d4c7e10f9050903f207c382531d8ad207b298dc097012211c24a2c55d09fe22d43a9883b1289435e28090d6a633131c98bc301262b1fa441e5313807201ca2fcc5f90d954c4628e930f8e7a407297dc34525a7024400d809500564b16114829ea4ff196414e5267862e4072914c89510da178a90bc8810c51476e14f91cf803600ac114496392c618a28ddc0970126440e25a85970aa141a604b809524cd413e04b8093240140be01c80752326224a80ec6df0ded405644f8835098d402e1a282eb0729401e27f84af1fb3473c3a94f69a61a13127b3c6710d3d3d96374889f1ec721a444386a90bc93d7e72581911e713d7636f851d0e821bda7adc64b22f93d6615d8f4a9eaf2acc1df8aa484f743cc443827b0609084637c86490cbe440a107c20f04221b2a7a9c08d054a45ca7a5c20104851d2602f81f90e913d261d2927e9e8f04141c182f09e8b17c41f14f41887a110c79fc56b0c553cf6047848310c53cee0a581389e2b169c2bf4f0d8dae1c8a785c1051e13) (ReplayFast.packedGroup 6 0x19643288657087a008405740ab8ca237740558089011e196414882251ca10a4632c8928815719646ee87cd088a022404680ab019e248c21e80330042228a055c0ab1bba02240468659044a0a42451c22b052324a472340ab8cb21f3422280ab003e008413580e1087902ae14880ab0c861bec047808d1146390414540ab815619647d28ddd0f9a111405880bb01720224135822b01c20b1415c843d075a24a47298e4f1cb236147228e4907fe17c4127874a815702ac32c8fa51bba1f342228709011602240198203087a124424689291ca6393c72c8d851cae38cc72283ff066617c43998e4d05161c7c30d89929c6b17c43a54ddd8156397c71a80fd01f6033432c87cd088a02c4001808f011a4d14057801f009e09ac8008fa11ff637747ff8f7d043a101491f88b69cbf1f342228e35019e10f40108659015d38d63e684450cb202b26f4c54b0d920cf2494c21d1bd10a463e68643011e0224046829092470334067826b006610f2055c7cd0c86023c044808d01560a46494821f04fa1f4c4128459078a26d2055c6430112023437d82911c6a02ac10a87052592248a055c69b011a023c7d080891cbe1f3432c84451ff202ac07d8e6081570224046808f1cbe02ac0228e619bba09446f44e35852219647d28e35019a09ac00f82030d36023c0448e610f9a11140574e358cb23e941488e350d360894044808f1cc3394472e8e61049637a271bc497058a038a71ac7cd088a02b26f4c21f11e136be6d78dc3049e3e9a6d7c24b049a37a2148c7cd0cb21bec22287170c8602c400780030176022c0478089011a123c21e843f006600841d383b5075a15141158e351c6e3cd47a78f5101560a4407d8f551e9a36bc1fb825100ee1d8489683e11c8317443164e35811602247d2826b019a0b0c16280ab0672390471d8e350d8617c430b828aa5a3430c18049238f9a190c04780890cb24b44441882508b20f1449149298cb224a2a56c7050f4a066aa55c6f90dfa2732a54c6c3066d529e10f827ca94b2284375491f840244da3e6c6570cb2190c044808d123e194410f899f04fa1f3496854a3843a23c29bbc58326ed528628d84f0a93f086c3268864a93b0aec123549b805e007411451cda39a000c0078e62a4bf1b8c92f549986720cfc1a190baa92f007401883d4a92b195c1e7549384020912a48c00f07bd377e6ef863aa91f03c43a54ddba23601d2468c3791bb50b6613782d88e9723443a5548d892e072439585a2a70707f49c1548b8dc612d42cb84eea913165c31554878e721cc2a42c0530255520e1e28e88a903156c527547f820a1702856c33d050242b2a3ec3c507822a8aa3dcc4d078a30c283fc06301f641faa3cc4090b5a12a2a3bc787027151d60fc82b304754a9607d92a4a8e7011c0878153024951c61409198a8df03b423f908ca8db1b2c1d485d78bae00d2878c6d121e151ae3a2869ea8d30e6c2238424a8cf0d941a0833ca8cb18049cd50b98c6a3d027d2c20921713e6e7cd824f1f494ec608093b0a8c7123c2a285a2a8c3045c8b5545f8ca617642198638a8bb1964178531da63a063aa2dc021024551660e28364a8af099c14c51a18d7e1ae4362875b0576090a894d1a1030d201e02880a68793100c226804101da11ec1cc93a510164544403882d07921404251410b8116042c0d591288eaf022c03081af0eae4e92a2ac39908f6483c3b89453a2a20f7aa28c04b083601faa27c1032761513632585e2a6d31b4c2e693690dd5512e17a875ea893192c82853a18be24e82262c557095e1312878d0f10e4150460fc9410a88f15140c7544580d20194a21c6bb28831adc27c543d834a50f272ec089011e3972a1fc5610b6550f607a912286fb0df49b2543b83664582a1cc1b1280550de2b584709f4b09347d2543580d2006401282291a25490e00c9242a86702340fe874ca863022415380eb0efd50be37284f8a85b1b8c477542b84ea027293ac38524e950a63bf8833094d509e42c857ca84b07e411d54238d7e13e2a10c7e90609507e36184f8a1eb43d4180541d81e2093c153941b90c6448c3b0800500e550660fe822ca82f193410f8305282b4c942f55157855a455a943c24d250d22f645e90faa82709d482a541184964ea29fdc149034a076a7c4d10d21b13e1e7c483ff1f0d3f5e9fb8fd6a7d31a9c18053c5a1e643627ebcfd700d23c0c9f493c49d2b3a5475381911c493f5e1fa8fd707f60ffc9fd4fd780c60fd46d18fd72789503e4079151211e45540059160a81b1f943de8254a817173c32285e4a8131b1435f84f4a80f075c4b4518d868a4632a02c5cd0bc5500e15987b6a8033f3c1268ff6a7ff1d149b253fda1e60c129fdcfd71df94fe61fd9012a7ef008c00c812a93c3051c4f053f586621b2a9f9c6d10e414fc621a8638a7df15842d753ed86120acc4e853eb873e1092892c1ab22494fa6013801907ea0f529f3c7e1113d36366c78d83032236329f1c21f0c9a17aa9f0c0d7019205140f992669be7403c6f952afa1ca1332468c015000e4aba30ec61d004600649f181288c3b187428c88d1004e00649f083d527894f869f0861d0a3a235a9f1c51d0c394f8630e80d70192008c00c81450dea04a40f69266a78b01a49e293dd87fe101477c53c580d2018c9dfcd9f07ee3672933c06500c64f52807c3ff080a)))) (q (q (ReplayFast.packedGroup 6 0xdca751c1d71d463a6c7528e151d5a3aa47538e9d008603b423e806128553db6a658f6d188a314c5bd8fc518793db6a318f6d039a0dcc99587fea8c72b546358b8b043a0d2475b4f6da8d23db4a314fc58ae64f427b6c3c1043a3f147b685ab1f81518e56f94631515535e36e94d6a9b3110c1d3828508e93b7e1328385088600841148edea9af1b2c1978730a9ab098ca6a80e2a98315cc63054b386c6531276fc421070a4284a5f8443004e0ecc0188021025621141a1826529660a84231809704c6028c07193551dbd4d765de8bd517ae2f345e384ff0ae64d7476185e11e014d561a187431d3e1c6c9aa94c09dbf0d0c15080a31dbe53569aa81b9283e4e9a76fc26504c6096489b831b1dbd53466298c51187a53446224edf8c5a3b7aa69c0f90ee93b7e76f83891d8e3ad41258ad4a9a315cc45e5457868609640e294c5063618b4a69945715aa087475a54b3933a118ca594845870a110c01883a7076a0ecca5f90a1084209b40c183350666063c0d081b7108a0a1414092b1299e39ae12c844508ea1c44365862d1cd5533612c862c9cd71b3c1668031004204ac7358c51177a3114867c1d71d5f0dcc8c086ea9cd71b3ca6894d30d2e39ac62b94cd18d139ae97681d71cd6433c70a8ea71d5a3abc7518e9b01da010c0308487056e4232a69cbd7179a2f1c54e8573043a3b0aa68c6970725533e22183b507661b344754845870a09941a188451db7533c1504df79db637daa67d4410885532e5e68bd7177a2f1c5d3857307823c02a20c021045121161c284430062063c0db81bf03420ccc19a8183004204ac1da83b3297e0d0c8508259084209b404c828708c63a7c31688449d3f1d0c2e24845a98a510438386cb29963a7c61e8c4518a64b1c4228f4e9d3f532c74f86070491533695f90c9a1921baa74fc19d1d3e1e6c62b90cb257d532e5e68bd7178e3d3ca64c8450339531639b873129871adc38d5441a8821c6aa5fc34304c61d1417594bd0886009c0188021297e530ca6282a0a98f17fc8f754c584ca08a2a61c2eb297a025c051846301c646341ac94c18d7a4e9aa5fc333031e06dc1c854bd892251aaa5dc4ff099904b6366812c870b15ac1c2862aa973174432f862e8a3f147c2df54b789fe131c41e88030fd2438c86c8b52a96b31d46358b99290713fc87ac2f521ea41029d9d2e320810e164e98384a75f228487d49d38e86274a9c8c0c901464eba9bec88d10fd27b6175946a93a7151c2b5842d0862025c1a1818d04ca1c6c9c8938d006a028c2e28475020a4df21c2c9ed070a274c9d953b18ea64e7e86090d893a709940c6870d0ad610b42188259012e10844e993b0a6fb015c150517f910e45fa4e9c62d13a5274602e89d0a683326c660805f26810e164f6838527653bce27e84ff18192596368905091d71b7c36543899dde3a842d58ef2870b15ac23a842d086209640c68265070a4df4a4143858ad611d4386842d0862025c9cf8265031a15ac23a83b7030610c412c809708420f34a19803501920e14a188965219e075c75685a71d510e1612c806500c61c34a5983850712499c0bb862d11d552ce11482a0a9631334a57d315060952667eb8974a6fb025c21083cd26f9520e3868097273f0f5400c8057273e4e32a3cc4fb2915433ea3890cf099951c60eb8198a8d3303c5b0946383ae0d2475149658c5a2592735c1d70b6639ac0cc545783ae3a82a22c6dd0e6150ce088812aa86306dc0f8542b856642329d9c9ed0a8e15ac2168431012e0d0c0c682650e364e449d8d38d275f00d423a8057273f0bb415053918d6e4d229a0ccd719a6332c6608c7d08fa03b40da82b3268127b60c1856b085a10c404b809908c2029405189ed271a274c37d8645103d4e36131818b01c54df601a89b30c5b1bec322862c93db0a241438099031a27b29b1c79f218220dc9a2d2df098d27b609589ed268947ae450879e8c5b173c31649ed812e1d1439b89ec9d3f075c7548ead1cde3a7c74e8e9b1d4611f402e82a901f247aa4f6c18304c6062c07181f126fa4d8c4f686f9103d4df6322896503ae3a6c2f08ea4a68b025c9a2871aa6c71bec40f535d97ae2f549a9c6f90da245ea9a4c06500d213e29a2c265288a00d2976d2ed0b4e16b4756533d837e13e298ec31b1aad4bbe37d917aa5db3c442d48ea893c305344f052c98aca4d2294cc0f3273d206e242881aa503015c1eb5225838e4a623e1c1ad0f854686026812aa32303cca3c50b9892242e23abc4870ead435e38793b2a19b03cc9d750bb81124e42855c3bf26a541fe07c82e09e2b11f478a4355855e0d5283bc2b32321411e23f9046917f03cc45f500b8d8e5262800c64529053ffe048907e9ff706dc98e4ff98caa515a01fc03f28553e9e02f94309f43017ca194f7d8aae435a7aec1af27193d56322935c9e8b12247a24f51837a4a02785c2bd1e153d3e2aa92ee9e9b0abc12d48b781ee22da459c0f511653cd62aa90769d13082c1224e6180ae51c272fc47928d139660b893b09ca7070ca314e518386511a727c745201539363228e889c930d244474e4783924892722c55725d93906081889a9127039c4494e33868242aa6eec5fd2341361639f933c93271cdc9b14045808a4df2494c3171eb9150e0e18542914718cc85d47cd8e6a4332148c6590cae0a4406780ac8523) (q (ReplayFast.packedGroup 6 0x39ac8af833b067a1af417d92eb0e6e0d9407082e50886510414c515f868601641c48e6b031e00c417e8443066e038447583649cd70d0c3a282eb05320a74a5e84630526110c35e80312136211619b81c1031d0e2602c83430ad637a40c58183133a10b404b884513a638ec1c48e6b1356457c6224e6b8686025c73586fb26de255c8f581d701321914a56536f8686025c8afd0530532085476d4e6b936631445de8c5320a60a7404c8e6b258d0e2602c856b068637a40c5884513a60e2406c915f26930d9419b51eb80320094962518d843a3b6a8afc3430ad637a403480650a8e507a1c4c09700b210b42b583431bd2062c42289d31c7606340c1899d20a60e1414c829d019a0854a42809928620e2476dc6fb0b9e1914743d0870bc90e2618d94b5071231a40ce8e6ba3d643ea71fc2f527cd38ee1a1874325d61af419b8e3901b20d9271cd053070a0b2c34f4bc78c8a4d4a4f7c0a50539274e2b5842d0686025c8c682eb1ffa1aec35e8299053a152c19b80a503160d5c9db80e2908b0d0c2b5842d00b2025ca598737298a0d8497586bb0d6e4d241c245dd8df6173c322936e870b414c74380e28313022c04489c5136a532495f4059870a01640c495090ada21149aa80a325610e1602c81892a1215b41318e9f108a06dc9b9418993a63cfa02cc059070a42842ee89ef108a062422180a322bd27be058800f0176022c044844508c6117471d8e3f1c720fdc25294531059062602c9531070a0d0c2ee8259084221144ce8443074e11d41438189068e18b44ea89b5290627aa0c4c4430062008409583432a12025c13180e3133a10840c494570395062622183b32a12428404b94d480b30e14a9483852a6254ac199826504c6096421089ef0e161c44231845d1cd600c40c4844309221ccc34f82cd05022f1c01895092142025c30c861f217a0162735c9ef08c654c41c2952b2a4e0ccc19a950904ca177405b808b012e09b40c7803501be3b6c14094cf076a0ecc22e8463214210847354edb81be09941a18eda93df0e1419983430bba0964210899d298a18b44ea89c513de26d4a7189eaaa630e14a5f5529819654a2a97c2830d3d53ae80a86e8a69b2f540eb94ea90b7037c1b2484797aa318463a8c6903ae53d42b985af10ba216c4239045269a1a9487050b5a16a16baa96c6e30d9554ae0db81f12a53063c06780310885549e00e8021031e037c2215525868a04b243fc87f10d64d6aa91c1110245548639a9444aa3f3f5c4c8551d9fae26324a7cfd7129d546e1a493b2aa331b7c49490a109de13c425b84b90886037c0a155178686098ca8492890e62110c197836307660ed41d386cb1cfa1c440518474a8b700c4a2d551585ea0c0aa84c0272a11544e366873f0e35544625b8034aa1f0b341b952c38c8a4b0a8cad1950dd154361918d0aaa171b641a48722aa13036c2215507a0a61a7aa82c6e509dd540e3728616aa031454a7fc6df09dd53f641d886ea9f715b484c53afa75e230aa7cc51709dd53de27f8503180148ee17a923b21b153d61a48b96a9e706fc08b818ea9e313fc8bd54ef8dd2227c9a2d0f3106a4d12a76c6b3098d52de9f386eea907520c25794b6a9d70d1c5cb94e98fc64362a73c6f922fd539663a8c610df25342a71d463095e13fc96054e18da25296a52887ea7d3221c3a9889f21824fa4375548398c2520c5c254df83ae067aa6ed2f1033d536e41d84caa5d313f49749462a9b3147409354d7a61a132aa68d05728c5532e36f851909dd3f167e2851d0ff5530e8608304a9831f7c17f4ea3843a2b7a5e6c347274d1fee1d980310dbe050c27c45dd870a096421094bf0ff6033c06f842b0922211438587110ada118c22e869f03e20b3414085dd28562f1e3168bc71d462f346348ad518d651a687d821d202b4ff444f4bcd979a4054257934d109e200c0eb8372a02b31840eb919521f52f3663a8c6309fe1bbc2579014978f2f345ea8bbd17ae43245e35463895e4d32864c4af269a1b44864542b8dc64a222eec28101be033c06d826504c6428404b86190c3e177499580598dbe3f1428e8127010a01649a0c03505fa12e43654fc58dbe13bc36490431f894cae36e9288908b124421580df01b60d0c4758845297e4cac1428475088a00749a083d4a84752bc265534185fa0074142834304c609b434e929f0c360d9438d8249274e50cc9a0532ba97e063c995535da5be132a995c2630d3a0d0c38d86bd1f8923ae9448737298521161a1899d297e0994850809708421a7c3838737108a11d4052803505fa098c4758fc586ca4e9a76fc4b9024123ae17e809904b2060c821811728461b2c367862d11d53a8e6228c53187a2b140eb8573043a3dd2475c19d0f3e430445083050dd6087456e484588c2442c15047fb870a52fc12c8097084211142218027006200841d983b5074e04ac4228edf059a0a14176828120a64ac4a6c870b0e2223ac7518347065e0d8c36586cf0c5a4d74a6894b506d61ffc3fd88a1208a43843758f6da98231a2751c44300620084095825908424e9c36187310c5a099413191370342110c1d383b3004e428404b826d26ba5354751946291d7110c1da8281059a0ecca6b8f6d065e23aa4c4c1d713113db62218031004204ac1d3825908424e9c179861f0c5a3db2756c259084218b24c4d0d91312) (ReplayFast.packedGroup 6 0x14f404b84530aa60d0c71c843104ca4e44216870126fa1d0c82685bf1d3e152c27d81cd03164e340f589bb12ae1484a8d94eb9fae24ca9bec259085a025c2108c4913563114368938d0a9612b45bb82f50b9e4df496154a98aca114a29ec4530aa60d0c29e8737298a52cc97583610d76152c19994a926d31594962c5610ace305229ec34308a6154c4ce84210a7a54fc2b28547259e4b141a187030ac2159c60a8c1d26d21af419b83470b9e43ec3a1889f115221f4401862706d6538632e9479859a1a7a9d9c04f015114f6229842104b20d0c2a9899d0aca151c29e92cf8ace306a962c5671759151e2b38c188a7b159c60e94e12585114e1a1809700b214f4229899d0a7e0cec19e82fb0a8e4b14995843d004e0084829822905314b16aa0953f06c9151e06580df087a008405492c488a7114c1a180590a7a550423185470e6e264c9db952b068e0d8ca5495350df64b3c60d8bbf188e191ca9d52cfa59e1bec5d68bbb0c8e1b4ca3c917aa59f1bec1a192cf0c8e1c1482d87e92a720b345bb829905ea5412967cc1527662d9a8f5c1d723b9151e229834300b214f4aa0854708c654fc9678c5318a2306437c86d123d6192c8bd52cf80b2114c1a1853d2a7e4b3c8c68ac6a59f1bec1a195410a8e118c9678bad0c8e221c44f8bc10da20d0c8f586e8a59f1bec1a194eb0e8615a49b486bd066e0d1caa286470e0a200c967836caa8b1bec60e95438c8a45faa75c6fb068655042a3846329d6191c3828887113e54e486f8b76aa731fa4401834303ae4b1c1b982f3059a54e417f54eb983a30545b381d723d6546a9a6c34923b9251643788710fd220ec8ca830288a70d0c02c853d2a82118c2298737276e54ac1b194a9128a532c9a654a9812e15a4475843d004e414c14e92bb1d3d251629e8944a69313fc8af44538a7a016422994a9068654fcaa0854708c653ac2b493691bd21af40c59348a9d731a48f5915ea9531bec1a1853d29521d0c2b48de90306191438287a5259e0662a54c34300b214f4a9f94eaa3d713ec8f584ef06ca52a2229c3430a7a0164a9f8452aa83033407082e5087a0a7401080a8aa7f1d141758ead05320a7421e804f2495151e364854721354bbe36884ff25dd54f61a494e8a58f1e9440181d70686426c19b8183068e4b1c1b78099059a0a72a75c53d00b2114c4a28c6b1856192c37c94bb878a533a8cac6b30995251632286fb06861c143f4830506020854179829f213602640c1881e88a714f402c8343084225148ca8c7518662f5432586f9078a22d445788251076411422984cd0b4e39245cb5195a32a2f5c5d9864b0df20f1445a883b2975465627f9194928b14f402c8421128a191437d83432a7a53ac5da553d8c8a1beca9dc34303ae1c1440187a528e2067c0c1809906760a741a3953ca9d722d444a83c5104a21b422c953b1c9946568ca82cd2a7253aaa9ec2cd06dd251637d8645128954ee10a8099053d54e610a8298aa6f197c2ee553598a231145bd8bbd2767075ca3c93b2aa671b4c375534da69a31a2996d32d21b154c63f5830ea32b13fc98c9194a9d74c64a755505842a0bfaa78c6d129e151263d29471030618aa9b4c7430ad24baa8cac4ff03ae4652756c4910d3d38e625e818d0a9514f612c80590686108429e8e391d5a04b42b486190c3e18b460c8c4518963a8c5f750ab843a2192756c0591c720d0c29e952b1d5a314c6288c191eb71be43688f5a9c730d0c29e952b05d6096402c842126d204b42b4862d0c3e38e4a244ea3893e42aa71cc64b078a38e4a9386f90d5a3a8c181544998562ae45f1821d09fa0f04a5853698686016429e82eb2a56108423182590c5a54c432583c52a4e4da463a8b970df20bd445a8303104a51229b4c3c50c96549c86c8b990df24da445a8b9110761334a8284caaa6330d461986d11f122dbaa82c4ad09f65412a95c74506b65314398853f28af1b0c719544988b2085404c82a09c73192c45a882508b202641508215211114f612c805908c60d0c2108e390a7a264c316945718a2306462585cd0da6512410e8ac4a8af18b4a2b83c50c96532c5cb90d92a4f1f9c3f4883b0e0a1aac26554cba8f2457aa2bd47928ad507e1e2864b26d114f639b86cd0dba51144ce872d065e14f49bd4e3984b201642318421096a507c3168c1918a6192c37c88b5104a539c62894cb2a022fbc62283bf1c71507e25a826304b2016423184210c5a507c27d84ef09e21b0c35b86df28b24e9c29f92eb0e8652d437c94ad29df0f14a6ac64b299f1c1445a94c98fd220ec9ae54ad986613fc615541f8c5a520c36f94cb2a0213bc1e7851d024e07bca0f83c50c96333c986541f97662f8c61583c1283d520e3169457078a192c266883b116a1be48af8c74a8af457c619541f83ae3a929f3c6f51d414c3698684cca2bf4c64a774e39893e114a231c3ad091a10f21c4c09709220b2c1c2405980b20e2473595090686025c8af870b08c60a7414f82e5293638e49f3836501be070422190af28814f9e19b833b05f6549c1144e3986864edc1b18e39031e4a24361833ca76f52a4398537397822f1c5df51eba6e647aa99ecb75069231028afc38922be037c22183b306860164850933d26e707040e2936fa83e0cf299ec34301be110c1d990a123d70cdc19d86c32679457e1a180590712))) (q (ReplayFast.packedGroup 6 0x463c56349218ac2310a28fcbd7163215ac2168389012e10845e387430b7e3a7c87786cd0a3e148c9ff9565269624845de864d043e502c433861910f652a45dd5565839a5594ab8821f2afe0c1487987fd2b1555fe10f86492816219c438861910f6200ca54918f158555c60938b05142608945378e59043a01c46c8556598a62ca4906c21f2b0e502a877c7430b7e13ec74f8097084255c49a58921043e43bc4d99565177943be3a18097084219242e7940b10ce21b443d88a50c4e197434f90ef136e48345df49219d3e1d0c490956515f54d2e3a180970842314c4dd8b2917824834324821f0b9e1a7c9a5940aaae340fcab88b2518a2193410f86d10dd255f644f90f305fe1ac48285571839a55c4324821f0b9e502c433887110f6543e40186270cba543c34f5571964e19142e786d10dd2227c43485e5043a29ba81fcc531652315410f940b10e221b43f488a5207d2f1e5eb8b190ad60e24210957f178e1b349ff9571177a2becabe8bb8aae355c4ac2559190da527c562558f843e502aac6d537164555c63818561188a2c8410f85cf0c321794ab88c42ab0b1be4ac28b25188a19340eb87051006562e8c78ac4ab0b550caacc5dd0cbe55625e3c38917ae55fcac28421178e1be4aa1864d2b13087cac0c7050fd254545bd4bc7964a2c9cac08bc6ab0f4c94182558189f62c945938b210bba142432f8b052b022c8aac2c7030ac231146238b212b07087c2e78964ab0312d4962557f98a62ca4624957d843e158476d557b9006463aab9c5cf0df60bd436c95150fca1f7c43686b509823932ab8c86710f652a2a24d15f0aba2cdc5c5821f1c7f38fc820520d83c242fa5ebcb19071255c42b2856b241a5124abd957d043e1934ab986cd26ca2d4c71d8bd6aae731d471d8b96a89315acabf821f0c9a5604a2485bf1d3e13ec0e69572a89315aca2483050aca1fa4a93870507821be430f8c0eab031d0c39e9448aaff2d0c5a08af10e7a54f40e681d70b8a2cdaabec7450e7a2f52abdcb41104e2bfaabcc21f2ae551262b28c7518d21be4a24520d8ad64832a5ac6f90e0948362b2915f09f648342b293490dce52d45c58b372aef1be486c864d210955d69a48b36aacb0d049ff93752ac955ce2b2830529621f9c1db87a308ea02640cf55658d7a078485f80e328d60d5cab255718df60e242b284212ad619143a98895218221ac44095392adf552486c864515ea52a430c8aeeaa931914aa4861b1eaa2c3aa24d4490e0955b630d8aeeaad71bec2b295698c8a4fa2ab3d2f322bd55961628336aac7140c9a952c58dca0fac277504d8dba1cb258cc389209a2c644c992c5164a312c5bd89ab043e55862e6955fa64e5452a9ac2f5271b54d43f282fea58b191439b8421271a4b14aaec5672a5554d62e7886d0bc954ae37d85dd0ea61974860872d0dba2df44e98b26a58b173c5898b67258a306a9c6c6450df6264c39b85cf271a159c3a985dd1142197439686cf0dd54e365898c1716ce087c36d9050a69719749a552c5843e0bd436e92c505fd2c66826952b08c60e249c694cb135615942108b19078a549c86c955715e12c664d58b6f163230cc86c821f0a7a1fa421e8705006600c4010822b025632fa410c3c5013620829c6d04d08c61084a65938ca58b4b143f2538d8c8a1bec2b287370e0a1fa49c685dd0cba1cb436e90d916e1532e2b294caaa570d04a9552c591021cb432e8626a09b41341c48565258a1d0c2b38c1d1626151c2a984632aba54d460d555d843e173c3818964aa6b1b349b2853d087a0ecca80504d87124134a9a8b251832026c62984210c9e1be445a882508b20efc5f794e70c3e3142a9ad04d071254d2aadc65d0d3d54d6a9a94ff0842191437d8895110252a4aa18b272ab318645915535aa6a53faa8dc6fb22f953feaa18b2884e70f1432388b50ea618b4412886b08b209cc800504d8712546c82653559356118c21094ff26aa555e04d821f078a549c22c830310461ab444a535593564d52a7fc9ab16322d0c5a083c50df222d441d84cd099613ec25694fea09b26acaa6904d043e0f14aaad527060941364d5904caaa7087caa8c6f92a9f5084382554d93562c641e295272a9743645785549968a52a459f5547912a2204a545545a6922ceaa8dc3892a35209e1a0812c8a7b033c29e482188b2208441388370f4a132c0ce84ad0306152aa8dd51b2a7e550e37d95418c8a54eaa9fc645271a1bec32288951102108458e8b1b2952186458b551b8c8a546c37d953b8e0a1fa4a9cc21f0609546ea8d95358df6550aa8dcb1d2a0b19149c654fb81c2033c22954a98ba2197c3135391878a51329c6c3c50b9e1bec9bec75310d651329aacb19209b30d45b7821f1c771be471cc2f524f5274e10f9514935719343258b1892af0ae4162869e8a7b1cf4070845385e23ab21c4c4210686114c3818553133a14f44ab8737298a52cc97586bb0d6e152c39683330cba0e242b289b3136e24ec2e786d5294a189a4abc53d085a114c2a98343133a1c0c04b89571bd2062c4e98e3b0aca15841a18097189226ac6228c470da2414c14c85cf042a41424abc4530ac252a429e809708a6154c1a18e39086209949c8842d0e024d549be89570e8653ec82689ed0b7e1adc289862b28ca4e3403284f8a6ab0d0c4ce89b7188e4e349aa4957a952) (q (ReplayFast.packedGroup 6 0x5344611451f85ee187c62b43c78522062413986570e2e110421f90a101be038417b803108421fec41042738522062432b82f70cb2190c21082731ed21be459790c9166e30ac10f83c5211109ce21082910312190c38b86590cae0f1c37d82f7108e147c462917128c609cc616451f984a147c59848478b9e1bec17b86d1165612bc4238c1f04e61d7c17a8b6a983f173c37d944b15d92cae17b92ef183e147c5955371866e1b0c599d1370c2d0f1e2108b33078d1fee49487fa98d71fec28e84ee98af31ac61a8c711d46303a597c6f926aa2cbc6308c570c9a53c27b4c9ab26aa318c63a8c6b186a1bf425784ff1ed1432686494e4a6ab155c2ae8c569ed30f147b4530989fa4c22979c55300b1309e2ab8563184d4bb643587fea5d3173c10e85e4a0af015c1ea49b18cbe1b5c39048c58c8a1bec82b4847895e173c36886fb28c615cc424884b109a223444088c505e64b0c4d890f688a7086c82843c7968a147c61b42f78aae158c2ae8c1e8313211c22982910312159421082f70dce4bb437c92f30fa20f1c326821f0ea622bc86090cb06060bd45c5946317090f1e2108b2f166e4ba41e38b0ca5e715949aa4bd7806609aa1e3c5192a310bde2b2842105ee0f1c3e89374878f52b45a08c690c9a539217bc56518c64dc45a18c750dfa12bc3e8864d25e631aa0c4c4530aca10841488189108e4bb45eb853d088600cc0188021045604ac29e8443074e0e5c37c856521423d5417b948315fd0bde326821f0ea63afc75d8eb91d86430441b847d00c20f1c18186b305f20bdc263874d10164e92a41cb3703ae54f45784f558a7a3d5421f53f583ae54f25ebc56525da1be421093f516823184326954d095e1d4ca728c33106e31a45eb84c6a7eb159421093f525da520ca56c6f91f8a2cbca718b36a907457c5ebc74317ad4fd62b2842126eb26aca6752ed98c62d0c37e8fc5843e3d6e326954e908f0a441a1856500b21104018843f01c2037c24889ed08a6008409580cf214210849b88f5b108e1d0c75682cd1f8a1be46198bd50c9653d482d48478ade07c44ce884725da31a27adc4210522114c2b28059087e12444f693710df20d0c220803101c2037c1c482590dce3d6c3a18ead059a520c27d85c1039a43ec44f88a9110e200c325837317653d6e37394831eb652b29b8c56518c630d437e84af0c960f14a6b4f558ada4dc474f4b3b8136067a229c5650522114c02c8f5516761594aa184210aca1bec32288af10f61d4c43590c12add2cee59d87d186821d1404b856d0fa24ffc74f80e101be52f435e837b218a0cdc0c79007805e09aa59dc6fb0aca108459995410df6159432285dd2ac61d4c32f90c121b255b45724b338df61594aa086fb16662cec3229006a5e713fc7ec4f55aad6159422980590df60a442108f5525e615b474f93710c8a1d4c457886b10f6563caa453718a7a151e221854725614bce37d8565084219142ee8753115e197c860886b10f654e421095490c3e18645858b3525d22cb28b8cb3128c62ce27aad56b0aca114c02c85650df619143a9886b1db63d5410f8b110c3e2d1272bc5652a8937a637d956897af15b497944538df615941488097087e110407080df092200cc018818f17ae09ac32287532182228441b8453068251ac862833d06f60bcc35e830327fe15bc2e084fb098e1a94374821f2a7d114e06f80cf01c20e24386845297af0a442108565087e12444f684410062037c0708343104353341c447d1888600842b692b126ea029a2a3c0212711115e2b685be8713063c1b2833a852310841c486430e121c3c38a86590cae2084148899326e2115c5928c4b16f6314410f86db22e1115e22b955d1835115e4c984570ace177432e872d0d9e546a22bcb13182e2d9c36d93f4852320841c486570522196438b87150c8610845eb8c531832151c37c8b250136087c44a88b50fa2208c3d1827d08ae09646f481830336073474f8c450b56089472b4bd797ae0e2441094cb0b9e087c3219421a84221c42f254cb8cae19642108b2916262c9c2b3955897af20841c486570c862f5c10f94cb0ace3b6aa65d58318394fd610f85cf20a12f5e32186590cae1bec5948b130ace45fa410c3890cae118c32c87150e1e1c2432184212aa24dc45eb94cb186620845a053718dba5114995872d087a4dc41d993f50a9555461c4842117ae195c32c86432aa120862b28820aaa31594a67d4cf043e5534aa88c34aa9b1594aab54cf8aca5532877d31709992f5e5eb85652a852f5e5eb83890c860f142b186fb299d2f5e1c486590cae190c2b286fb0ea6430486c8ae69633087453d451f8ac61bec13943899632147cab2899307122f5c5928c4b16f6087ca8a95910fc92f5e2b5873721de19744c98bd7259b108496686490b9e087c313859d28154b365938b230c8a173ca9992cd0c4d55c65be8ae916f219242e7821f2ae1559e281915eaacb147c58c8389084255942b5873717ae559aabac6db247555c63699050aacf15944c987370ad6559c326821f2ae231bcab08b96aae3159439b856b2692457c18284fb0fbe1fa425a86e309e616fc3f587050e6204bc5c586a10d5a0d1c18855679682559caba55658ad643bc973c65d25cd4d2e17a86db0d694b9e2b285dca1df1cdc1c9872d0d821adc9734bd7a88a26741949488978f) (ReplayFast.packedGroup 6 0x2fca9bac2f50daa0c3a9b9cc59095e311a9b8ca5f148a13f452b48d79fae235a9b7d32f066d2e5636886d50da62e529aac33906760254997533b8126025419d532f85f60bf401a532b85664a1a973c33b0672025436192e6a63f515c96652f386b60e3a977c6fd0df63182974c2b904d54b9e39d835b218a0cec968c2c50e5d228e19b88a30d954b3639d835b0e6145fe45790cb209145c696f8532a2273e9419d47cfa9861f3a864c7e32a29413610c9514a07f221c7c4c7fd06e53da60eb8c39033d3d561a3905a97231b4c36a8b909e5709d41824eaf8e6a4132751c6d10daa2e62735d3370d421ab49974de9aafa43ea635c6a71e55314e0e9819898731e7c3d290c10e0a1ab41804c19843e1934ab04bbd8ac251c2423c64d108d2eb610f821d14e52cae0e8953c95ff2bfc2ac855518592bfe62c855f184927b618f838e91d7087c10e8a78918b15842ad8c58904301c40a747fb867a0ce4161826a8fa3087c53845478d8e0cda29ec2f525a2067228fc05507a511062b08bce878f1b547c44295a0a21a9ca5b42918ace1584616422b81ea50420c4c1d7268d016614a8657031208ac1488c3d0ab60164592821f0c9a30f437e9580852b06241158c19052a2c943278291187a156437e9588852b0a440c4822b187a30642ac843f09221bf432c89ed177a192c14a8c510e7a4cac34f8c5316f60b341c9c34920b50a563a988a12a66312c4c990fb18a508ae1c9822b052a06241e388c50c320d0432b812d0aa6108422094fe878f0e4c115829503120a4430c86571eaa1d6421083c70cba1772108c34904210f1e32b853d11d6195c1e384211eaa1d64220d58d0c92147a1e3cc411652087c2ad8eda872708ac32b82950e7a1b3497992ea84570a540c48291087e1104248803300420e4c17b822b087e110401883a70922186407080330486187c17b83410c8a4cac06f80970842151c28f87d1078e0d1c0c790c48fa330ec2ac8c168a8f30745948b7f17e6313c56483bf043e08d47cc451f8df653fcaa3954316450f1e32f94a922263c321c9c291087e038414a932b01be11041b290a1006200cc1c9826b0a7a1c5c19b86c316550ed6620855918390e4e99580df01c21cf436684210cb20d0c975855310410e168609514852b0a540c48291070a195c1da87d1072630fc5938c470aaa550a1c9c2910cae0ed43e881890eb21bec1c986d50dd6227c43483c70c92221a1e3ca6f0c8a4ba21dac657297e39aa1c2c295118a062414890a1087e11040708491006600c41da82f704d60e1461f8c1b0ab20bdcaa18b26870b1244322842101c2037c1a086fb031e0cf417986c316660e142ad90da8727550c574438598823a8c61d42f78cb227b214ac189078e0a545df81891696264c5dd85d10daa0a4432282f7070a4c7c57d4295878e062414882f7070a1cdc4c9957105ee195c3fd856d1d3e151c24892891d5a0e4c36782cd068e147c14a821f164d1fee39b84210ff630fc62386450aaa54aa3fdc9932ae20bdc36a851f0cba4b323acc55b0ac230e228fc6570e6e0e4c47583471d5a0b343ac86ea878f062414883c7176e156c6358743052206241e38bc10a3e15b42df84fb26e5147e5db8421175a1564a9b87fb17750f1e1488189078e30fc57f855b0c8a1bec0c488950a3e21b4ac78b2695ff315461f8421183615642ee865f15fd0f1e2e78645052231ac3a18189084237a432b856d1d3e16fc0e684fb078e1b44374889f115221f4a8743c798d61d0c14881891bd215b42df84fb18820f1c81f4de98c8a1d0c8508421087e1104070849100660ed46f486d11d463abc3fd85531d3e16fc0e684fb0dd2227c454887d10064b0c1b9836d04b20b341a38ead0e2e4dc2757cc3b182e1564a734ea38da21914a5294a89bd3191437d8c41183a15643a987fb114254cc6274c6b83120a446358bc1177e2ee4368818905222edc2aa86452a3531ae32286fb18d630fc62a8c470ae6155445790451c922df2635cc6b0ab637a2747c349052931ae32286fb187231042b0917e97af1914747935a95ff31343fdc6450df62254436861b1db64d6c10e8f56878f156c28f418983121cdc14890a117ae1fec0c488c50e6e0a441e38657070a31ac2b68e9f0b7e07342a384fb25123ab436782cd1d4655e457f4ea39d5e55e45a04c6b852206244c987fb078e0e149aa8c6b18de2e5c6308b410b9a1b6c37e84af0c9a512a635c29103121fec1e38385214250ac22183b30dc613bc27d9448983f193444348c58e6e0a441ad88c50e660e1460f4c57a67621ba615c719031e0cf260fc491087d2f5e36e944526560d8c5958442965f087c10e8a6896570ecc63547fb852206241e38385118a1fec21092e711d7110c1d380330cae1cdca84809707261cb41b083630d8609ac07195290d3e0cf407f871908e90e1632b87370522542404b834325e64bac47594c529661adc1b095170709231639b834106b61ccc9db84910cfe2f5c22147fb8cae1cdca7d451f8cae01621e3c18905220bdea15843e84e7421c9ad4189852242840c487170cb2195c21f844101c200cc135871504e63a7c1d9803101be0bdc0f3818f02864dba17bc031071109ce0c486590522195c321842104e618641e3851f0df20bdc3fd83c5108e2cdc59e8ea30c3e2c32423c21f21111fee37c82f71856))))) (q (q (q (ReplayFast.packedGroup 6 0x54644e786d30dd622943de8453059a250410e903c88a7576c229957f12be19644a09375069227749e6c7370d3d4dd6a8c89cf0da61bac44e87eb12824f349ba55dbaa32273c36986eb114a21dc2e6865d2bb555fea8c89cf0b9a1b4cabf865d0dd6229443b95dba79a17d2aecc64510d221f44328925924a4b92abfc2f708a5249610a82590531114ea8c89cf0b9a1b4c492864d08a554667eb861b1301521e12c92e4a5bb0d0c96e54458a7218e2a15d2db04ce151a96dc65525b5503e1db841ea7db184cacc50cd88f6433283fc2ab20fd0d560d68354a5e71cec97950338ae240ca9bcc6512bb119fe39b867ea6b71914abf52e58c8a54623acc5650eb145fe322935a9fff07247ff4ff986863fe201fc0eb007d3d4607e8f50a2eb1cd497251458ad2576a486c05f121914ae37e852aa1d7017c9f64f8980ba4512237c05d281d11b6237871508d93cae2f890eb2741398e202803d00e904d60a390cd07fe423c09a8013000a398a5c8c08b22490ba602490ec84f70ba413cc6ff04f209ec7c442e9910e1d4c3fe90c11e560dca171c2e905c6038a4a3cb7b22fe4de45cb894728562e148ba9571172150ae39c85692be54de628a89470b1a1702972c6dd0e5a0b2ca22468d8dc21a34397517f945246e48bf9272a383164c2e2517f928e1cac28b85c092931cbc162917f067604740c749478b1a1b8c8e081cd0e7225244a394872512264c1a3937916a616fc27d92e50a2a2e5a972cb9125c94de60f4835ea5c74b8c37552d78cfa4b5a8e0c5b724e650ac5bd95fb16a647044a489470376038c0f28a2926f2141c2828b970c3e2d829bcc55316f60d1c2b48b85095e07349bc51c1a38249caafdc949128e07a41af9272abf3164494455f7857e3b9a1afc35f06ba038aafac1e9072157ce2c385c4a5e70d0497953ef83ae4fbaaf8d4f717de142462255ef8096020aaf6c091012e11caaf5c093012e153aaf4c4f52b5a13caaf3cba50cbe2e9aaf2c5172811520ea41855d0ac62f7aaf1d4490d3d5786a4c8fd709fe2602aefc6752b9e1a7aaeec6750c75576e2c1862aabb319bc31d55c5812e5712aebc5a31ca657560e48338aba7031c06982f0aba3480c2a655cb81c2572aae7c2b9057e18eaae6c2d304ad449e06e9126ab97033c17855c9837e571e08b8142a57300bc95c55c5874e00d2ae1c43b091e13c2ae0ceab1b4a051c74255bf958208d462155bda2c2002c43155bb85d60a82adccead088540ce2419032ab6f189412e55b5876610ea3f1c7e305fd56ce9ec8324ab630b1c12155af85961a3aad6c49307e54bf636c92fcab5710c42354f879f0e36c28a7d515229e4bf2ad4cead087d569e7eb8de311fd4f065578ad7093e2aea40dc6251035378e6f18dbd27823e5aad2c21904a5568e26784d72105568658484ff1609567e5878b3909fa2c9aacec0df07e5512606680cf0d1d378ea248de2ab373f5c47f55998592090aacbd597147614345f555978a0e13fc51f541d80be5072a68c1d928af157c24f85b2a6e3515c9b894d1188d5126128824b1b9d30462b88c26980b30446029448839705040e54c119822315427e8c6c980b140c27f8c049bc73f549e08de2a39b01848e648c38fde230aacac113022a1b2aac9c0cf01be07caac8c5990a95437686e950aab1f08d4859558d8d2e0a629d7c6cb023213d2958c1fd0f85497656b823518cd0ed62ac83b5184f4ebc9f9435786ae49721dacc270769009e00c802700c601a41eb841e89871b445eb84c329cd10ae83e92b108564202ac5d58b0a06141c521558b97de143c52a5589a82a0bfaac2c4f524da13ba6f4c21f1bd1560e06680cb06c9560610f8b3eaaff173c313557b857a0d92abcc34906d555761e2955caae7148498055718b1a264aab7c513260155b61ad9272a5271ce4949556ba312129aab4c5710b8114ce29988aeaacb543c13f5563902e20aaab0c8c10e451566ab085570ab2306aab0cc3f0ac63092aaec3c117c919fe1b0867f0e5d4b462c88732a2ff0d849688336a1ef1d141c84c6b8df615648bf45d798d617922eac6e50d9617542eb47ad90661eb24f6c745113a229c822886121ee16bc1a381cd13d955660a28320aaaf55cc71c488d85ea1b6444655518cae11d2aa6c64d0c8a2d02aa4c0f90949551e39b872eaa8b167c396487f90fe5462aa1c0f905564152aa0c64d0c8a2c9286ac73721a954fe98a84caaa730f045f3521fa43e219a58cc21f16311f4610e87d0870b087c1c2485f90d6217aa76c75321b620dca7655378eee205c72f552b9c92437686e9514aa37195c4ce55198b9e18a23e7c21f0f9e09f2a8bc21d2a691c9636b872484e71bec139550f8faa21c2262c4fd07821312a84c21f2719485e44a85cf242d53fe879878ca9f708d42fa54f58e6a1f3424b9444a9e3132ca7e935aa9cb040404249ab8c8a26aa800c6fb210e4002a71c04d025153462858bf0a99f19742b88eaea99b19741a387cca9971ff48c754c5aaf61c1298bc421076e11aa299d0cb0a653df698b8f7c93870cf44e18338a987221c4608720a5cf0d6c97354bf8df21bec63a54bd891e10f2a5bc1fb0e9e1f1412d52e984064ba2a59c50722bd52b62b88730a94b1b8c966548397b6157c5f554718d5a0bfaa2bd45726e1518e27f85030a0e28faa2bc5010a0a300aa24cc490a12) (q (ReplayFast.packedGroup 6 0x1b242a753cfa79e3922068c0d501a2025c04995d0a3d715848f55321a6423a2a81fc1d7207d5a7e3b8969da2a225d2b4dc097012a4942b4cd15107c15a5e04a80932d255a5604a809306860ceab49c341067547668ec8f5cad2312d42a8540da81a0c0aa97c70d0e2e19c4a9788e2ad1f243c238568d8cb22672b45c567110d5a263229516ad0f0d0c14282bd067a070407156858ac2156c5e15355806a06349aa568384ce0d0c7fc829f01fe02a2b40c3350d9559fe2cb923285f30be4180567d8ac2221ab3dc3c522fd59e68c98892acef0404748567587fe344ab39c513252559c62178638acdf13cc24984f4acdb33a46728ce301e64aa2b35c6b90d6e1c4c383870f09d20fac1f4960f01c642fcaef838d2b5e1a7a3f0c7e10d62179ab34c64b0bad599e1bc8e46accb03cc0788d48acc713a420f566181e63552886c6d5221a5452925c05724960f52b2fc75d10f15976024822904060894389870f008a418c14e565b8d6e1aec27a51b5a36a25d2981c64d260559660e48d88acaf101c2048d64acab0a9c11e5653802a08f2b28c0a30541593e23083d6ac9b1734914564b881a353ab24c0f31cc559060169640abbb1ae438795dcac8f01642a442738c8a09ca971c6d525c559162cf9288ac871adc35d814109e606f40bc48ab8d7a1c4c45556418e221c3c00d809708e20f5ab1fc3cf191d58f6388870703ca1722ad2c6550ba618eaa7dc6db29f545e68bc95a4ac7706f40db931eac730cd42a188a2ac6f044472856358aca436ab19c21b281558c61d98541088558be107826aa607087c2eb51a7a606469ab16c61722731d6c89c562b9b8a10047e35629843a175ab13c405200957de24b95f6ac4b1b8c2d08730abab070caea5623896a56d2b10c56b0a91587e02d80f1054a479ab0ec4d3271d37a6368864d1bd14fce2b993f2ac3715a40c756198e2a1c6414e521f8aae12bc2e783c5289a108c90f56178caa099c19d83370d8e0474728863ea6f3174c9bc509f84ea03ac84f5615822204542a556138cde4ab271ac4891c6958460738076ac1f1cec1af8730a79f4f3c9a3560d8aca221a752d60d1c313a667158e9903223aaa749ce9303223a92b06ce8d03223a72b05c62513154cfe99f80e2abe700ecaf95609807601d2b03c02f0245581624785452725580e2479392ac0308248f955ff8afa0424afec527031d57ee15487a68bfb17f436555f384a201caaedc03900e9443e04682a504de443aabfc1f9047955f639f85c8aa3308241609136a0db011c83654ad808e04a2a47d2bd07c251160078015045949661fe9258a85b0e9ca5e540780ba017c189520b8cb2482a9f0c43525694dd62b485870a954d2616482468baf4d2435185d6a69355f4375532d8aca457a8d8c0f1207601da8a7c479094911962b084649ecb3d9435186a11d0d43de247843aa16b1b2436184f2a07b194c096500d8cba0bda3e3c4b909e907fe0ff87c704b524962e7886d110224942f24f17868a0bac87b4ea780ae57126d8c65927fd27c60329355022e00d24f6c6d9229d278e153948e93bb192c61949d780b646c24e7c6091e9126ce24393a4935f11ec9d24981820217224bdc0950582038a4bac481073e0f7a4b4c1171ca1252e0d9813a91c719c431d48df868e52b246ac0f100ed1b3e3b38074870f174c96d431d8aba4d220fad3c51181036e36f80db03ea114c18e83870a1a13fc27d88db00ca018c18d817e870f036c229940701b60e1c371894b2a7a27c218ec0db063a0e1c30e80d901ae1b3c26b86e3129627c41b2834906364032367c6e50dc6260419243878dbe25a218ec0db0046006437383870d9e235418e812927c11b3e06d838712f615c403480652942253a1c3c97b08a63f5c4ba86cf11be15c40348065136652841c348df91be15cca1646cf8d9e114c37488a910061b9c06d80d70192019c0328063028a076487481f306e60c746d88f771e2e093c471497592f61b9c06d8453004600644d78553025607d44ba8145063a499a4bacfd70ae201a4032934911b652844ba49af935e25ea4d9c06900ca1b8ca508990935f1b3c22986e90d8215c444f879d0a96060c5de497b8d9e036c4bd932d125925ee22986cf0dd2229c43093ee928318d421e43878ae625ea06dc0db0dc6035c4a083250b4615c437286cf08a6019403180230032273c4eb8387135e239c4ee81cd13650e1e19285710dc61b7c367838711b623bc2ae84ff0dd20d044f64387870e26ee0328063004600644d9c12b02f10e1e19285710dc61b3c0328063004600640e689b3025605f41c083869367277446d4387839a15c436786bf0d6e0e1c4ee89bb0ac2539c61386430cba197c38d9445136527762ae84ff2169275e22989cf01ae2504064806500c6008c00c81450a1a04a44eb49cf81b61b8c06b8941064a168c36f84530192019403189b70aba4fdc4e788ed0a02275e0f695c0939f1b7c4a582f50dc627c437c83250d6e1b0c032806302f205f41bc8381070e436c32183390a761c6a4a0c6e30dca1b7c4a0898193c6252c22989f101ae0324034806700ca008c00c951d0a3623b409481ed21b2074c3ef8e6f1d4e3a7482285f106123c324a0c45309f6250449d895f8aba457a4a0c6cf09f64cb2485c6e300d2019425a859709f1114e485845313ae3f5c30f898088a7) (ReplayFast.packedGroup 6 0x5140798057045208046518697196611fc91684a5195620b42f8915122c64eac44c4d81888a4a04222814501e632a42238e63195a1d8434b912d0d7218ec659846308fe495c655481b8e920a3c24c828121ae04f438886b905d61964136964f08ea206c224844d1ac6360466e4d6b8d9a35aa40dc0f3103640bab27c0f300ae0f5c222902f028a590e8eb96be8e930a3c24c828121ae0bac32c826d2c861d24b65805707ea0f5c2228caf1a0f039c81747499a0e1264140828f0e221b3432c83f50c421a5c2f693791a6e32bc69e84751afe0fec15887491add341e1478caf05d6590c13680e71a0e40bab21c6cd2a1b0514a37c3231aa9341e1478d07195d486e3668323194d341e222828f09320a0486b8d0719ba476e6ba844b1ac935ae1918d4e9a0f0a0435c86591b013376a5e8058893334641478ca10932039c1758cdd028a09b481784450892113468b8d11074e0f5c02a8cbc99bb1b34a864499851e328407380890cb21c4c14f805b0e221b34176826d07ea188434b8d191a4210141ff847f1a22344ca1a83cf0c1211142388d051126123415a876d23a60684431428f851e35ac24c8cdd07ea1014b638d1099bb12646b58cdd051e0a1432c91db014a014468886971a0e1ae431d8d2108c611fc68b8d79873635e28edc49900d235ac66e828f050a341c0468c9f00b61c4417682e50cb202a42228697245a3484235847f056212343ba81a12575126634b8d6b051e344c1ff847b19ba0a1468382ed1a42126483b8d170c4a0e7c9598445230b33c4252507780a241da24cc28f050a341c69082b10cb21ae431d8d6b1a260ffc23d8cdd011a024464f86cd05ca0bac688803d073235e468b849900ce34142f896c12551126624c848f1dcd35e62238d330c4a33c64158817084d126668f8cf11a1e3c2c02c849899e3016c36681b510c61d846784d6b851e346266ec28f01e6346264fc2e505d6337407780e719f2461464f4cdd8d9a196466e8d7907ea1a5c3108d6b051e344468c96c72ce935ae1fa805b04da34dc6888d191a420f3c20483ff088a347468984d50c1248b468f8d05056a328401b946f035233e269bc3f50e221ae413682812d8a18ec6b284751a6e35ac1ff82b11ac25b0c30484630eda34a46b187c103fa56da6bcccdd027a35e48ed921b290a333290dc0570502435c1eb8445027a0bac136881b290a40bc64d51db9a2232f48d7c055025541de1d3964e9af333741478d1100a204f483b4cdd9af233728a7cd331a2d35e6147813d1af141de0958cbc9b031a5c31d4d79a34232f266ec3b7027a1c4432c847519ba3284a428c9a9a67111c8a74cdd827a1b34175826d19ba0fd420283fb0c421a5c68c8d7f1ade17b41408d3d26f20ac43a4c4630e9235d266ec03d0d9a337468c920f0ee2458c678c075028a543266ec03d103601d43b1876f290a483c669481b828a461cb5f47498736112c40d43b98e260bb432c905323a602448ed413d8d9a0bac18d965b2cc204f4093813d021e3384b2d82eb05da526c685803b0e92008c014905319e233f40a3806b021200c400e817f1aaa0ee41ea8d4f24363372678c477024e05140b381f11aae16949388d548e9304f43a48ced828a049a3a4c0df027a043c670811119e2526c685965b00d6008c014802f05ca1d240e48f0b1ab233f4093817f1a6633b46a74d3381de00c400e83d508163544b5c8d5499db596c011802905ca00bc09e810f2936342c0888cf10e923c2c67e80ef19c204248d78cdd9cc635523a4cce11a9a44dc693824d03f241da09ec2eb2d7e1d2435e86bb027a048417586cd2cb601ac0db831b02ed1d3630d82428e9304fca4d8cbd2cb6590c17280230052414cb378145005e1d241dc86970d9a18841f886b90d6e2cca1dcd65b007611dc0848031003a00bc17283f5082201d43b087630ed61e048988833094a11141eb86970c36090c1dc8ced19ca33742f8966c87730ee4694943b088e34cc2478d2c877300ec02d824d03f235e46b083c5077224243a64d79a8764e846b58d81088e123c6bc4749acb600ec084964305ca008c01490532cde0514018801d005e33a4b6b87610f025b642088d6f287635f4247861b1aea090c047839f0e9234bab6cc47700b61b341ea8d650d2e18846bf85ed255235bc24684930c1235d46be8d2f03660ad479e56d7acb600c400e86cd2c1246a41fa8d2f07aa18843048d652d9f0fec6b7566f81e603bc68181731aa9590eb2182eb263b1b3498e5643acb601ac01180290d6e1aec17584fb2d7e590c09f966f20a55afe36696bea4e303cc938565b803a0bb417596cf2daa0204720841d027e596ab6ac2eb2da15b4e0b28c7cada31b3418d8c8cad9f44bcb6456cda3121292b65c713053e435c82b56c98d9a0c8c64650d78066008486b56c780a24862b62c711079e015c23883a707a95b0e23a8ca91ac2118c44984491ac55b060a281272d7f0c8c66356bda24611bcb5dc01307bd5ae623e8134ad6f426c0e08336ad6b077c2e056afad625abab59c6c70c66519a960c2151ff114c625792c10a615ac60e981d115315abe50181d713f15ab65ed864b110d5aae08196a982ea0212b53c04b01015a96081808488bb117429c9602ad47007c01983d4a32b465486d56a18aca159c60b4c6b8c8e31aaae8c097012a024c19d833f0e32))) (q (ReplayFast.packedGroup 6 0x388c2448e591c564e9440891150202429c042912f1c2e007cb6582bb0e995b2e70c82b50be207e411f8e1f06120e0c71081bb252952f6080912f02025144711848900c600840248e172d96386472c80851c560fd49d28e291016454407c9159105a12942548445193e169c71681bd091e52f44bd862313d2386ab65c24b21ae17c440891152745055e714815703725b2c70e92952daf0e0c70f56d58e3e3c52b65ce2f091204040ab94511c460e64b5b83df22a220b40dc80f9095216940f656c781e601dab62c0852d8705bc70f56c1a0ea387ab5cc0f909515ade1ff83fd07ee360c71590731c4559d616284910c6a1a3c21e843f0e6e00cc29f83d904d54816137920491133c1c70c820111124544b3785ed048959be1ff966d89120f8ab30c91f1c2d1f2e15887caacb7123cb185419811a5062b27ce1b2c870ccc709562589b23842b01c24b2273385c7148f078be2122407c94ad1b06387c78391e51c56385424d83fd227220b2ae2c5f1091245443d983e1002a4e82acbce2b2a1b05d470f54ad81f20ad4127946f87fe38d2448c24b04de2242a31c54521414a3e0d2928ea86b188c33353ad854e017c116917320aa07dc0fe885704da386c33383270666188c19787faa757199c222862308794dc6708932b89d238b2953ce15020e069c92d8e20a517000c006928aa51f13a470847b79c2237bc3db445f888a117c71081ad0362384c4b48e1088bf123c05980bf0e5656bc3118635094a386c947882a86fb11ec1be8889102a454441483e12a920e6422292a71c450df6247809700ce068415580f908f6199c33586230e3a0df41f09151105a552425484450b4a52f472980311c2606b40d181ab1c42385470882c701c651640f1814286fb068464d8397073252f48408e230ad6117c2a28e13035a068c7108e15058e0df41b252a7ac06151470981ab1c220aac07c847b248b3cac70f523f84a2385a90dc3691c4144e68a883e29f43136471583fd1c513cae7958e152422056408b8e13035e06b47168e2106f22344ac1858d03dd3cae0d181a9034e384c7168e212b9205140ae816109d2360c7158e2508023cac8a8916327593cae27184eb19361f6c79591391c313cae27483331c363894ae4815d1b0605847158401028a3cac7178e4706ce0ddc70e824f05c13cae0368f4500124a9a036c4890be207f404682b500ca017c64d8f2b07c2093c126880b22a2204c70e8e170ed601b48aa921b028a056495480751c2a388c01b81a30352069c7098e2d1c42024c08b84eb09c6420c19883a9006901b6077806d1c2a3e840849210a437572470981a3237f46fc70a51db820646a688c808491170adc23f83f309d213742f68e2d1c561c7c0da866b1e2a2154445511982ba387a86bc5f1073212241f2503183f640be137825a9e0f05d48b345f98bfe17e2737c40d28c936066c08e0507fe40c26c0c3f707f6382a6bfd3712b2e518c287850914a135f62d685a71ee92c76326864b163935ae3258a109ad3136c26886ca9aa71384273875a9a6f052c0a68e6e99ef3464688844d194132ce1a196b6996311f49384cab89da1b2a654c7372c49328e73a8efc993f327c783844b1c51327e22684471c4d1d26634850118a1059e079923f1a6504f617581670e9204f4b648c812da6059c646813d827a1d2436682eb193e0c8c0b78cb8993f331c09ec749027a0bb492294ad02c633f240dc59909ed1d2617581672da21d2409e8ca305d6206c3a4c13d05d61d2464f94ad2d7d327e64f874905da32a403e8cc69953073464f8749027a05ec653c0470255328e0b594ac90375afc0ba8cc68e93059cb6a449b88f616b41fe84a8877300841f941678d9a0bac18d8166851f11fc938416782ce04f48d08cc682cf0bac0b3881b194d059e0b380f307720a3c01d849b00ea1d8c3b786590e26085414f826d205e483c22284490e92327e175881b8d9a0c6a3d8c1a502711d266a78d53074e099c66e449b85d61b34b604499824e5afa0b3c6cd05d6543436682eb28de0ee432c8713051e085414f813d05da0bac1368cd302ce04ac0108055195e039c81795db0ec212641998d03032233da24cc44501ce022402d8d5f1a06476c0d3819119ba33dc31a8e511afe35f415b848b10c5059e0b3816502a2126c095801900aa126224dd51919c2329c6a68d2701ce0c2499544998e221c1c0dd8d8903e232bc2df80e7205e123c8ed43b98cb21c4c1478215053e04f438886cd04da0fd434b86210bda0ee46578d7f093234bc0338609041235bc1fd8d65079e11c4ae2805519a5126607383f5049a4e8c3d891310ede1d8444991a9088a0efc0a283cf024e33321dcc6cd07ea188434b828f027a0bac079840508120ffc24c83b909360514b218d6a89371b3431091a9093618246b88d51064605b4668449b8d9a349c698832302da33021dcc3ff081210141fa826d0ec21d8c428876f1126111424f849b08920f3c6b18d671ac2123427b806909aa0ee42938d69034215f224cc5ed243632cc65581450c12328c12691a922324e8a147c6cd0cb20a3c24c874910360fd420286971a6e188240dc74901e60a3c24c828121ae473c64f82e505d6196440d921b028a36049d58ca91cc61dac41984a508ee11f423d8cb1286a3b9a9d5c659051e126414090d70e92206c175921b1b02) (q (ReplayFast.packedGroup 6 0x594cb848e2eae0b0374123860901ba091c3019704ae1f45840e08cb6ae0b389406e9137003e032cb8180812a32386c04681a11c5e122415883f502165c1470a570d891238bab81c0dd048e037489b82011c2e387cb81970b8c320c6ab81cd831c3e094470e838306ee5c0c70a51f381ba47ca16cc2d9227d5c2670b8251227d1d5e06580dd028a5c1c6c1912f003e1d5ca28d1371c311d5e71597071b06042c70a81491c2206fc70980cb056605346c1814528a2388c04284151c4a38a407b8756aca7594cb83ce2b1bde05340dc8e14aca7594cb838e14aca7037464d81471c22594c70c8247226e181c269875aaca75c340a38e1109ba389407781a100b6071471082b7037e384c04591550f664544b848f4507ca01c4b2957098be25c2ab83d70d037206dc0dd8e111c263884b838e192e1222c2b86c48b2e1a38b40e38deeae1b12242458e2509aa38b2b85c4dd1c495c1e0a38e1500ba5c1cb84c0f31c515c1e0dd8e21056e06f4716871f091606dc709808b034203743bf87f90cd617b412356fdaa32386c158808d01ba44dc1008e17003e091c0d080cb2dfa02043a683f51c4a1224b82d6bd01ee38a2b7ecd8311761224b7e57039b0603bc71081a101ba016c48f9519048e385c70d86090c06389471784892dc2458cb0483ff1c5144ce8998e12ae0354640468e1aadff03cc4eb56fd8c1238929fdc2b11c5e0a9470e860327f55bee2f691b2adf3546470d56f5893620cc3c556c5820a47c2abfc4790736109aa31c10b1c2a03dc20e841b1c56388c24d93a588f620b48a893a4a253007c1214157854e44fa085d1291c4a055c717810b227d45be23d8e288217042c8b78e10a25310548945241a5220fca89fc6971c3944a608096c491230b2ca328495005a038a1f7ce2f08fe03e42f682a301c20fac1f78e1100ba06c484e8e190582183470d8f5310ae199c33586250e3e389c7168d8709aa224284ec1b100ba0c2479d91550ea21ecc008823e9e77002c006913e911703e415182c70586386470d8f072c06385c8ab909d24090fbe1f7888a912313a42c18e110a8a384c0d58cb70a4e38ac30c8d7f028a44a48b047b5981a31a427e8c5081a738440d98e2d0356384c2f681fd1c561ed471082bd1c3a0b2c71786e501c203640698c9b09ea0fbc92094631c4e18944488e17210600d408e908a8f6b0a8c06681b1061208fc3da908f02723cec0a2807f1b0549062f682591936188c34295a51122490470b42978bda38ac151804b00ae360c70b8def01e61024b04876122620a5c70d82c11c320934abf42979c2e17b412c96f51c320aec70e829704de5bde1288a6a85bb0a9413782dcadeb07ec156824d0479500e714847b08fa4cac71253fb8206360c0828e151c52039406694031c324fecb7a8242a7f703940818d831c52041470a94031c320334b7b8e2527f6090ab7bc1051c2a040c6c18e2901ca04d29fdc0e50206360c71481051c2a500c70c820b041a00cc0a381a500b6033c64d83f31ad20fd46a98e2b2c1238b42d687610ece458c42887ab2dc215fc9fd8e210e3a0d9cac156f5993611ec23e8e251aa638b2a01c08d028e0694156824d1176500c23e847f1c3e38847168e2f06ee391ab79c145028e5bc60a18e10addf385428d8e2b02f216b42748e2d08fa06a42bf502f854a40ba904c1b3035e06a47088e131c2a4824a5e8d82a32f11f48cb56eda20e385ab75c4d51c55476e0248e17049638748ed8e1f020602140b78e152d56017c0258e230042519471782b51c5238440d28085028a38ac07b96eb080616b423f8e27091a243c3728b911c2656f42518445270a588c27955bd905a20a43c295bcadd711e404780f7082a4184042852f0102388c73a8e170042519471796e91c32017c15a824b1c3e3874b55815d1c5638442d68403034a417ab74c4150c1227941f956e78036025c0638e27010238a420a86611c495b96031810301c55b8e0d382a910c55b8604682af22a91986b658660adbb0694b12466181ee018423c808f0cc23874b00969d105a45540d481a51c5a384424d96db89b238aa330c0f708f24a7c73a96dd0cc20694708815f2db5198694f8e2301ee0e7c23c866107c245444168d328cc34a7c73a86611c561074b558e1e8cc303dc1cf806108f2023c92c882b1052205c43184270cc25b7e34b8e2eadbb4a7c73a80f708f2513cb6dce2b24b25a7441656d9aa1a459ab00c2a3054a0a9c1558e1b1c32580471756cb87ee388c02583fd1c560fd4a868082ad870a9c23d806101f2033c24b84911c5a389c04796c31c2a06a48aa915112ea0fdc1fe8e231c565434a2856c3811e11ec03096b712ea45448aa81b3035e38449048e12a97b5adc70e80f904a200ec03b8761225a52f470c94ad2d8552f6b5b8e1d01f2094401d80770ed21f743b0912d297a17b4b6096c39c5e12444ba8e26ad83387412880f90556092416e826f1c3552f68db8e27092259bc71751e182020c346c196b704a200ecb63507586ee387a818c47f1c5d1d368f080cf082a00cc30483f282171d3470c82a70202018472c90611c56388c1cc8e1f23ca41d470b803703f2092c714847b01f226bc085880b1022384c8ac911504760c2471090310666386a3a6c1571c5e0b243018243003e5b020abc65d02ae38443a68e1d2d8652f23a6d6c3253e) (ReplayFast.packedGroup 6 0x22c61ff84892232056e3088157252a056c71585a711611de624482b1011a443c3bc91198be2527470c4779811a0ac424480610c221de2887c0610c221dfc40996fa9bb70fdc8a9497b856256da40dc10b1c2a1984713848f012e055c40d8e1d0206472434b8e190be238ba40dc5ed10365b6470b824b1c3e38640ba808501060334894481b82163854b6e881b2c020b342f6810b1c2a1984713847b0c2201840318c9b042a25ec6ed8e1b221e38bc2f882491c31443e066848f0d2218d4a2496310e4e083c1358e9186860a824bdc48f012e11ec308806102ae038c4bd8e190be238bc92d82c51c42386c1b4910e92f7055c4bd82c91c3638bc046826f2a85376e046826f20a911be23783de85b30b644b7c0211c823874b00810b1c2a03d41d68e27011e0e947118e2908da327c23c84d51c5616b420184a312de20a4947886290375b6470b42d9ab5a0b643048e188eaf055c15182ab0ead0b6624984e91c221384ad685ed193638a416c86110c02422c71782b51722427470983311c411d5eb728e1c85b338a423f94651c5d055e0d082d91c3238a43ab8e250c22055c1fa8ddb1c5a071c0e481c31c2238847098cb705660c24045881b1f1211fc23c8e2f1c4e0eb4487866f0b32420240dcddb1c5a071c708881b1b06042c70a87571c4a0524b754ddb9036360c0ab83f51c5218443ab8e2505b238640d080df019611f488c81451d2201fc70b802100960fcc71185ed0806376ca089710a233206c6c1815707ea032c88c91a91c214466714847d1036360c0858e1502ae0fd430887571c4a0b6470c9119038238841598309227e17b44878e27011e274288cc81b1b06055c1fa8e2905b238640659119054e387470f96ab1c565a9c2018e22a233384c714847d0c222e4240dc15707ea38a430887571c4a0b6470c80df081210147158e231e9213542f6860109ba38b47178e112e1e594c15a909d172238840e08e12875f398c71141579c52055c23e8e2d0eae3894b7582d91c3238a40ab847d1c5a072471081c71c2206f470a81c3196e1d5c71284791c4e18442d68149253a1e2c41984ab088a206a0abce290c2206841d791191c2a055c6c1961d1c4207140e081c91c2232dc71696a922c21e2c41988b6ad53376c71486110eae389416c8e190342032c0a281491c3e38ac2098e912d56385ca088e1cac3b38a430883af1bb6446470a82d91c32017c0d082b3227e38440e391971c5944fe16c8e191c521844899c2b32139446e0a48e2a9bb738a430882d91c32022c05c8e13037e0704708909d1c41055e88c8e151c52184416c8e1902ae022c001800b1c2606fc0e08e111c42051c6ed929c82af0b6470c911b1c5e055c88d8e2f1c5218441d782d91c3206848e8824f227d446e71486110eae389416c8e1900be0684b2982b522aa458c73180751c4600dc91651199c5218441d782d91c32068408581b9036e06ec6c18e111c2632dc710808b05660c248e88f89049e594c3d8d6df1c39184607980f722650ebe2f687571c4a18446c18415021638543ab8e251c520b6470c80df01960fcc4878021074a0ebc713846d00fe023c73a8145028238448758e210382072470985511c5a14b45ee46118bda1d5c7128e2905b2386402f81a101be18443d883f3121e0e94713808f1cea1dd2308c2d91c320acc11c82331c425c0c88d86108f6317b43ab8e2501be1ec488c92579e92388a88cd7071c520b6470c805f034200f473196fd0ec208d43c088630116002c7098133037e38423d8c757082238923abc2d91c321ec470881c51c420acc0d081bf1c26022c71481b91c2a03dc0e38e2d00be1d5c6c183ff232d1d5e3d88e112c3a1d5c0af9118947f0fdc92b47579c521ec470881b91c2a071c71685ab1c5617043ab83fd028228fab0ece290f6238440df8e130116068416c8e1900be06e470a80f7038a388415981c71c5a0fd48cb47578f6238440e38e2d038a1d5c710511981960212458c80907c51ec671488b11c2a11ec07b81351b061ec471580cb083a5aa470f48b19c5211ec16c88b11c311ec6714847b05b238643d88e151163042c0db81bb1b06384c71080f311611ec671480f72dea052416c8e190f624464b0e5475861251d2b89c14501095c3e2438e250916120c7178e27075a519288dd11b00f15c2626e8e10ae0706ec0e28e15028e3842b7ed70705b2386402f81a1227a022c70981bf03821edc710561d86123882af9c0f501e244ce70a810b1b0544660d081c503825c0c708474d81e257ca308c1bb038a070470a91331c210b6616c874d1b050b6616c80dd19364464b2997071c5e091c308961ca2335bf416c81b91c2a03bc02d81c71c5a07147109119034201cc8b195191c365b84b82c47d1c515bf606e803b2cc10b663a682d8a3e7182412142d99c220b6406e91371c2a06ec0db820b04120cfa16ccd83223203bc0a396fd1c5e47cc10082091c2e386c01d80730ec21da43c087dd2e0a0b64710570583425c3ab81ccb722c15bf66c1965322325bf23a6c0dd226e5464105874d0392070c19f474d81ba44dc065801f225e1d340a094a10101446606580dd2e0a3844b849703226e007c88c912eae13032c06e81452e12360c897801f226d5c46715944f1c395c2606e96531c5e247cb8457058196037489b801f04025c140a2912f1b06)))) (q (q (ReplayFast.packedGroup 6 0xddc78595831c2a068c3bc87550ec238b4431872b20610d56014802302ae0c1c07180e5027e38843cc8e1900be045c709808b017a042401883551c5e17c4b0184891c3a5b947858d831c2a38a40d18e1f23ce45cc45f83770f2e215c7139583030e1c74293866d0c46110a1aac7991c320c1c09f8e210236046464d85f906aa386c2e5868f0d2e18d470e8e291c4e093c6c1810b0cc238522e5c119023617e4018802f0e5242e494b43558062045c08c811b060e00a4011815701c6326c3cc8e190bf23274072813f1c42017c709808b017a096429586cb0b961cac71681af23ce1dfc42a881d06aa389c30ac6312561172e0ab94668a571ca4a334355835e0e7c29684290c4656bc38e85808617123c7134307874211dc05e924508ee1e6470c805f022e384c04580bd23ce45cc3cb8857060e38bc185848d091e38942f8943500b10c2e08b8e13011602f423b87991c32017c8f38797060e38bc8aa91510212389c7ae8e2d092638942f8839f1f420f82183c109061504fe08b8e13021204fc86b8797060e0c2e24b84910f2a38b2183c13f0236046464d85f921ae1e5c09f83a1022e384c0d687991c32046c08c810900623274a1383071c4e47649309080860f00c409f94270742045c709808b017a06b43cc8e1900be046408d8c9d22e61f2486b87f70f2e0d1c084802f193618cc30a868f1c361c7439381fd06aa3d3436587c3030e0c2c18385cb0c9214aa319c05f1936188c27586cb0c663d02a13c13f0742045c70987991c3200c408c811b193a435c3cb81091c5a1e5470991d92563110c21e856b0a95476602f86230c6a3d069588e1a993b326c64e8e2d090e120c7128e271e8232aa86bc3a1022e384c0d687991c32017c04580bd2806479a64ece2908f60e8e2748e24827f04fc1d0c6111c5104fe71781171c2606b43cc8e1900be022c05e8c9d23b242b48b991e722aa445442a9151027e509c71285f121ae3d141f28e2307ea00541d183a1045a08fc18583072bde387c35a8d83113a100403886e91c561bd45305427822e384c0d684e909ba38b4715871f1e2a38a28ecc6e5022e0d1c08d8119005e326c36585d30c2a0cfa856c119022e122c2448e2d2152389230ad3a704d5183630686150d9517f664d86e50bf902f605e82a30f3300bc89b47959eba389a090c3ff2d96360a05ec2a3004600a401781571c320a9c1568e1d1c3602f4090905304d5048670c82ad1c360acc7108333006200a4011801d265e0ad4717802f193618cc3ca8e2d09724d0427581208f2b38641568e1b056a38bc31a8e27056638841998e13054e387401480bd00463c2c70a8e29018602fc08485ab0a5a3d74a138798817b386415a8e2f0922389c24a8e25073e125c71680231c520ab470d82a71c3a0acc71080c3017a02e40848031003a00a49978333064e384c2968f5d0f2a1e6440e84291cbe188c71190ad1c2e07e43a7803b253e360a85cc7290c661b2a26fc571193651848b58e130212046425c84dd09be389436583ff2172389c8ec8974a17345ac0189461054642e470e837728b23d0475783209e8312443188f40a1730aac1528e2f2172386a89dc0bf1e55361e1fa85a708fa20ccb5c4cb1891a495c6588d829ad306cc0d781b51c22384c7108cb1028a5182658c03d0b4e32c23aac05b0b4e11f43088863105222e4894844509ee149c06244ed9936354c716820b041a35a471585a71c5e082470d82b1011a11fc3088033003e1d541f989cf07ea10547118d8300b633c46c384b50eb613b47088def036644ec7314cf188fe389c64f91290c4a0e6c67847559c5e386c158808d0c22033c24683e91c4e1904312857b0102360a2bdc5a708fe016c2048c0123724a6c6078bf9095215ec3aa55ff8352465aadbc6251c35550e23f8e28a54f38643018248a53b184464d807507fe10247128e2b1bba35a215bc47f056e4552947c05f1c3602343b088631c3e46fe71081b11c22069c8df521b849e23528d4ce2507ea107471593a5116d44667118e25073211ec030809707ea18440ab848f0d2e38bc8d48e152232018c08196e52392474c15e8e191c3638842f881a72d325b8288cc097091e1a5c71791a91c2a38947118d83083e26bc2f69118935f11ec30889aea353389423d8e230c22055c08581051b06107c8e485b91c3217c495481452dae07ca4d7d2a9028e5892147c8591026388c14789af1c490a3e1fa85ad0c220a3c716847d0352454e2518445227f22c427b428f9c4616b420a913f1b0638bc01e814d051d44fe1fa85ad039a184424a8069059a10543008f491b06041c711814d1cc61d9c3b587ab106644a404b92a724b6486c0ed51298c22389c64f84790945449624a8157057e5b9400d8e409123023c23e8611021638540318157029243ac710910f1c3a040c448510f8292017c04781a908fa16b43088157054e1dfc892912310b257fc70948b18a4e15f240dc61100be042c70a841d249e388c40d83f71c5a24048cb47b98596042c70a806302ae040c1bb96e706ca19f407143e39c3207e471293a10f721ecc88a881309120ad42f8805f0216385486b83e507c6388c007804b116238b4714861107fa45ccb6e8e2a9163042c70a81a922aa0394040477981de053403a415b87fe12243bc81b5036606a47108e111c2a41d445885ed02b5) (q (ReplayFast.packedGroup 6 0x386470f83091c4204dc6c180b500fe17b402e80bd00620074011802902ae326c16183af1c3a0ddc71483650c221c74370932f0bf618043658e2f023e384c045877c875f01fc1d7860b0c1e00c400e8023005200bc64d9340875f02f4af980b500fe17b409b8d83049e506470d811b1c22001c1848e211c5e4eb4045964285870af41618e1d1c3657cc1279418860f182403f413780fe0fac09b811b0062007416c80810106033c84a84b92a1a13ca09dce2908fa38b209bc11b1c2200740a28581010502d603f86012a8638ba03fce29006201fc1f983f50236384430881371c5a135409d8d831bde02d406081ab1c2610347118e630ed620cc2528445270a327a147c03d0c22059c2528e27088a4e1205ac031026e38b426a811b0276360c6f786111c2204248b080b5211e11fc3b38e2f1cc639bc711413b806201fc30a41378c2200c403f83f307ea046c708805d017a06cc23e80b51b06042c2c08e152b7a22da05ac03100fe0fcc1fa811b1c2202f408480b522c2448c84780030d9d02d6018807f07e6046c1d7407f800e046c70880bd0212007401780e1019e11dc249848d048638b47138e291c3206cc04786110612388470f9123028a02d403f88d11b06051c70a40b59c2216041d78d82800f046c70880bd0212001c23b8493091a38b47138e290366023c3088750800f38a401880b507e617b408d8e11017a184409d8e2d09aa38ac1aa8d83051e04dc6f784091c3a1e248478307222a1d9c70c8075000e08fa1aac10b05b2052470a428f827638b426a8e2b023602f409b8789211e37bc88a84090ece0d543198e188277184401880b507e617b425c811b1c2202f40848c9b036611f43a8808b1e76384c70c811d0c1902d608d813b211e1d9c1478d83016a38641838e1d1c520d541d7c4111bdd0d56af98e63139e388a183c02f06aa0aec18340b5851e360c09d908f0ece1e2488a83f5017a18cc1d78e1d016a0d52147c13b0f1620cc1fa810b081e104c70a8e291c4638ac2d69129051e38741aa912520610ebe08d8411081a37bc1d78e288c67093c90d8007047504ee08d8e11027606cc0d28e2d1c2a042c6c181378236384408484d51bde04da09dc11b1c22042409d45818216104c88d8e1486ab046c708805d017a04241aa82bd0572388470d81b1011a44741d091548a571e1c9c143558236384405e81090062008c01481571936038cb7280e5020a360c70a8147034a04cc7c4908f0116000c3b38e1300ea047408f83a2860f550c71786130485061e0178244827f07cc70a411b827e046c71782c5022e0b2c0c3411b827e046c70e8117057a0ae40c3c119067d046e0c38e190232046c01785fd0489061e09f80cd003a061c12796031b06226c7124187abe60c1c09f80e1022e384c04580bd0062061c716848b06aa360c2958e250b0217b430ac41507e516060858e1500be57cc8b987dd2832386c16188b31c4114aeaf985f1282244e21aac30700be045c709808b017a45548a89173222a0d5471285f127764e821aac307022e384c04580bd027e038408d81190062326c1aa83a387ea422a1aad1d113ae17b401e9256830f42b402f95f3060e04fc08b8e13011602f48b987dd222a0d5471081871b06042c4598e14830f0c1c02f81171c26022c05e915509d238940c395c486ab0b0c70d81fd27420e8a183c13f01c2033408b8e13017a008c01480b3035e068c0d68e2d1c2a388492d810b1e160b1c7178d831c3a386412784e91c4a38d40c3c4012db504fe08b8e130c2a389409f81af265504fe014802302ae0c1c07181871c2a0c342958e2f2d8a387423f835501ca04fc71087991c32045c709808b0b024eb20c3c52b1c5e42b40c345818c2a389418381171c26022c08c80bd006217b41f984dd21520fd47a484151c5638b47118e290eaa360a0c3c1171c26068c04580bd0052008c0ab830701c603943cc8e1900be1dfc41986151c4a046401881870bda0fcc85483f51c5a22dc71441878f32386402f81171c26022c05e80290046055c18380e301ca479c3cb86151c4a160471383550236046408480311936506470d81870a4e110c31b8caa8c2b14ac71783550052008c0ab830701c603943cc8e19022e384c04580bd0be2122430a8e1503464af49de461581ca042c18685cbad6e38d46c145818a5638bc24280290046055c18380e301ca1e6470c805f022e384c0458119017a04242c08e252152172c71645818a5638bc3cc8e190be21852295c157027e388408b811b0232326c2c086330a565acc365452b8b020c1c64d8157022e046408d813f1c4218cc2958e2706aa00a401180e301ca384c05e810906ca0d9c85f8e1d05c21f643c98f5d09d638b2295c6310c6a14ac36546338b020c1c09f8e210236046464d85f92b5d18561aa80290046055c18380e301ca1e6470c81171c2602f408484810c2a38b431981a31c2a042c18696b70e96360a319cfa1291d185602f808b0b9706bc8f387971eb91606014802302ae0c1c07180e5027e38843cc8e1900be045c709808b0236046405e803119361c74394872b0d9638b40d786151c4e120c29691e710aa16021aac0290046055c18380e301ca04fc71087991c32017c08b8e130116046c08c80bd0062326c1aa8e2521160fd420684150822388c7148d831c5600f41278e1f1c3a) (ReplayFast.packedGroup 6 0x42c70a85811c22069402e847b06aa38ac20e83a3028a57bc8b38e231c2e0fdc1f1915522a20f842098e190496206a1f1c08d1202386c12592a68747042c70a85811c2238a430882d91c3a58041aa8e2b083a11ec0d283e307465af21f1c2d91c3a58042c08e111c5211ec0858e15034a18441aa8e2b083a003c23783a387ee388ca8695ee86ab11ec0d2814907fa0e8c00796bc86430b6470e96011c5218440858e150b0238440d2805d08fe0d5471283211c560524ade849a8643389471483e31c32580c19043a382920ff429543559c5211fc32e82d91c3a580430885811c2210542768e1906aa0234047808b1c36389c709890f0bda0e8a1aac4150b0238442e58e2d06aa5baa2e5ce290c2211fc2c08e1100ba0b6470e9601021638540d2877f10b2197470f84ed1c3210542d59429088a172c89f8e268b970b6470e8e290b0238440858e151cea443caf781751c5513b6714860909da091216cc10b1c2a5b9c2e58e2f05b2387a2e5ce29021638540ab91250b9638943308e2685b34a7c711810302163854b738e290c1a0204b8996ab004238ac2d684030c16389416c96e90b8217f2305ce291c56100c23f8611021638542c08e11034a0f6c330839908de182c278460da53e388c714810b1c2a105471291a90cc238b488c8e268c17389c24787568bfb2aa48ed8e188b97124415f96e48b03387c003815702ba050a295c1a508dd0f8ea8683e2882711ec1fb923687c710740858e150cc2389c23d944f010a493c04183e11c3a03340678e23003e0084408915105560fdc1218857105a55242f693aa8643389420e83211c323c1c1f18e168643107419087db22a254341f0c47b010a493c04180cd1c46007c1fb8399048617b41f04321a0fe0d9c70f86f502ea0c82090ce251c32048470b84131c5e52b46c1946307c5048615380610c2211dc7838e2f0922125c7138e2d011e0e7c090912b000e055c0d481b31c2a38440858d8312ea204c3b5807908bf05140a14413854e0b342488e27092e38b4090808f0c2211dcb618d83007652f44eb81a91c2908261668e2f0922389c24b8e2d02420e7c04780610c2211dc10082091c2e386c152920922550f9627691f2875f326c6a982448743184416382c10592388470d8e2f0362023415b4351807603943bc80771c2a09440828e1c860f13ec003814522d637ba161c24f2be6001c0ab916300f205140a18dee830f57cc25441379c4600f4204824f02ce389c3b588330ec21e0420484fb049e001c246890f1e92388c6c38e2d09d238446f7813722c2394465b4137818206ac1478e12823f38440d887b6823705840a140bd8592180c9b540b5874a39ba059d6d71c2901fe0d48f3c800f001c712916f1c5201fc0c38e1480ff0b0c0598e2f026e02d471683a1023e38640038e250236384402e80bd004600a408595f72d6e360c70e924700fe204440991150ed618cc098807880ff001c712811f1c325adc0148023016638bc05a8e2d2bee3874161810b1b06278c2f6811b1c2202f402e83a1026e491c24b807f1c2600c44ba83df1c4e00542a2845f08750b0e0598e2f023e386405a8e2d004600a40c38e15021657dc6c1824f1c39061e0598e2f026e0e840038e250236384405e8109003a069409a9123060e360a059c0b51c5a061c1d080071c4a046c70880bd0212007401481570586387471480b31c2a069409a8d832dca040c247912f1c4e05140479122816702cc0c380b51c5a008c1618e1d1c52046c708811f1c320e8405e80071c4a17c484e8e210052042c773837b2d6e360c24795cb1e8a093471388111c2e215c14095b70ccd02ce71480071c4a047c70c85f10742046c70880bd0166069470a810b0b950b0e0038e25023e38642f883a10236384405e96030166069470a810b1b0652b47144187823e38640038e250236384405e83a1030e38bc2f8909d1c420af470e888b1c51061e08f8e190236384405e810905960b147108e1b03620c24406411f830e01fc709811f023a17f205ac0b51c32046c003857100fe384c08f802f285e091205ac11b1c220b0c18480b51c410b0e0038e25058638bc2f8811b1c2206cc05e810907423cec3a840b5816a38740038e25058638bc2f883510ae201fc709811b1c2202f408481571c3e0ddc19983651c363abc04683a10366556489143a3a13a0ccc71043518236384408482b9057a386c71083090a56252a161c0b51c3a046c70881b3017a04240ab83a1026e448c3a882c3028a0c2470a8e2106f64a5209bc07f1c2600c409b42c3816a38741d0811b1c2206cc05e810922461d440a38e1f0612360c3dc8e20816b046c70881b3017a042400e95f3016a360c0858e150586448c183c1450292429471542c3811a386c03f8e130236384408483331c420c244a587f506a102d6af9811b1c2206cc0038e2500fe384c05e8031049e02cc2f88e2f016a04de046808f1c36389c2488635031a110a05ac11b1c2202f40d98e1f0212448c3a88145028e37bc1848e151c420de48c540b3a57a51141f2407f8052008c08d8183006200749978ede800f04dc6c1807f0bda001c08d8e11017a00c4011802919360c1c70c83091c4202d405981b3034a06ac0988e2d1c2a384c249811d023e0ccc7858e1b1c3a07f4127823d22621d841d18078816b046c7088007060e))) (q (q (ReplayFast.packedGroup 6 0xb0470d82c91c5e038403695f30216360c4e786091c46243c1a98e26823702cc1648e2f00da38a41608e1b011a0a8caf9810b1b060fd41138e170236056c1168e2482b7056c2f6949282b7056c104411b80da02cc15182c11c3638a4046822d1c4a059c08d422d8c12104c1d78e2c8237388c0858d8300da387caf980b30582386c1fa82271c2e38a41ed8399083e524c0858d8300b6001c0ab85ed1132046c8a883a11c21089e01d825100ee1da43ee82dc82cf042c6c182511c2e080488540b3816638a209fc1671c3d02ce036810b1b0602cc712813f0bda180c71782ab02b608241289660841357cc0858d8303e600dc004803b1132385c40882010fba46b4113415b8216360c3b0912d2cdd04fe0598e2500da0b340858d8302ae3d2c70b803b04a207cc3b487dd2d82090c104936a816718241f2860902ae12549b5406d9c3a01b40598e190c125272059ce291c3a01b40348157045a02cc23f84791c5e389c15f809701c502ce70e96df1c3a02cc09f8e1b055a38a4308810b1b06016c141808d22aa1ecc9c1877f10b208b470f806d00d2001c0ab815b1c4e025c07182bd1c420c24708814302c213a471596d51c59056e70e80b3027e386c1568e290c22042c6c1805b02b60a0e116813f1c3607f470f8e1d00da01a40598157018246fc15e837701c61a5c17880971c5e09b471386250f9508b609f8e1b055a042c6c18e1f1c52184470e806d0166016c23b8493091a12547168e271c5e056c0b3d13b036638420adc625011a4c8a09fc10b1b0604fc70f824d1c2e38a43088e1d00da01a402d815723a60c2c7308493091a12541c183771c4638b47138e2f1c2a3884202808f056a069c8cb413f9c52184470e806d00d202cc0ab8e1f02b6474c09f84770926123424a8e171c5a389c71781f9011e4e8c15a9115050608b20adce1f1c52184470e806d00d202cc0858d8300b6055c70d808d055a455c3d9911502ce056c0718477092645cc7168283a2764e2c708415b9c36025c488815b1c4d059e70d808d0c22042c6c1805b057e0af47178e21237e0ada0adc5fb0c0219047178625122504fe7148e1d00da01a40858d8302ae474c730848d1c46389c05ec03d080a059a036c2831c4a02cc0858d8302ae38a430883ff08f601b471391b722a220b405e8e1b012a472470c8697094a38bc73a82b50a5639841268e16817b3894059810b1b0638a40368e2708f6184405e815b1c320ab409f88bf248a38420adc28302ae019c15d933e817b09640368e271c4a042c6c18e2907fe0a0c0ab815b1c32377415d936b017a4724320861b2c1638ba0adc0b30216360c8db880b22b207f415688bf0d2e387c71791bf12f60af48d1413f88f6042c6c1861100b6387c1bb8e21237e0c24b7087b3270501b61418157012e472470c8e291c4a042c6c186971c5e0ad4295824d1c2e01b41759243217d01b60858d830d2e38bc71482b50a56093470b869b0d3a326c036871b051a0892036c10b1b060ad4295824d1c2e0c2c70d815b1c5a387c23d83ff0c2202cc0ab845d1c460e64954806d028a37bc2da89af027d0c2e15c93ca8507389405982830e2a1c641cd86971c5e38a418583a31c310c2e13684770216360c15a852b049a385c1408e1b02b607f4185452b8216360c308946e87475464882829e873702cc34b8e2f0216360c71483ff0c22572c23b805b000e055c1cd8e19044a385c70f838306ee385471081a72a325bcc70d960922c65b821cdc10b1b060ffc23b82b51c3e0e0c1bb8e151c42069c45f8e27091e38b445b871f237a20c2141ce2519360a0cae5869b07350a0e34d826d016611dc0858d8319361a5c7178e290d3a1c6c141828d1c36385c0fd815b06171f2c716862506150e6e93a8e1e83e70ffcb6340b39c5202cc34b8e2f074638642f88e250bda07cc4878e27090a023c03482b50216360c02d800702ae326c308839b0572474ca2e82f109260a04141869d1c5a385c38d824d007613b4715852b227a051494a857bade63852295c1a90366385470885bd272d13b620485a724de5b1a1cdc61101661a5c71783a31c3217c471285ed03e6243c7138485011e0ad40858d831c3607f431283531c460e947a495ad01c2572c716945d04da18f44bd857b0f9238ac9c5970886a712142028d7883e70fd41d18e1901661a5c71782b502ae01a4208840d1c52388c27691d303e6386c716808d082507ce0ab806923a6386c0858d83007a38a43088e2b0746386423f81f3012e038c27482bd1bde4a3c03a41f39c5211fc308810b1b06055c7138c9f19e20e6c31285a50b5a109c70a881903e6458c0a28e6281670e8c70c85ed0216360c0ab869705ce38bc71482b50be23894034835307ea10442068e2b1c4600f427691d301c6386c059809719e20dec2d68e1489db124c2468e2d1c4e023c20943538c22055caa183670216360c02d83e1121e124c7138e2d011e41d4710871f036a479c3fb83528167042c6c183f5082238a4715861108fe4a3c3bc80b28827103471184111c560fd40858d831ad21d521f1d1b500ed0f8603480e3005a0fca1d1c5ed29390d563ad8242864302044f283b885b30aac8aa410b9c52160470883211c5e042c71284150c0251944878033004225bc71393ed010638b470c88912b2d042e1908e2f05b23874b008e290c22) (ReplayFast.packedGroup 6 0x386418492870016385a008c00d1c3a38840858d83220a385c01d806d016638440828e15028e38a40d880e500b60904a8c820b1c365b848b1929c801b042c6c1800d04a2093c09f8e1704023862006c06d01ca042c6c1805b0166384471081b1001a45543d9878501a63864184815b00224e02069c10b1b06034c09dc03b1c2e08040368133819a44da069c0b31c2238840d8810b1b06016c03680e5001a218c3b081331c4603340038157227a5bcc70a891f01a6385a099c10b1b0600f409d400d9c4202cc708806d019a0324003808d011e000c0068e1b1c4e04cc70b82031d4e388c09f813b0ec244c40ad891f1c31056e184823a827f01b4066810b1b06093ca28413b80da03940858d83000e055c0b38073061a15ea099c0b31c2238840858d8304a25c0470c830911e9034e03680cf23c2273c712400b8016218c8aa8f890ec21ecc00280111cc601d411f8e2307fe17b47a48e24801701b471480b31c2203940858d83011a002c70d81331cc2423c71187671cc502ce036810b1b06001c0ab80d3020a3854b7980b2823716ac2bf40b381a602cc70c949d0dca046a059c06d01a6041470a813b1c4a13a471681a91c5211f426e8e2b0b5a042c6c1840928fe02cc072805b027e061c1f58aa916ba260c0ad418795a62e24145815b8462218a09fc06d01a6041470a8e290276389426e8e2b0b5a13a4a3f8e2d016603940858d8300b617b46588e2700fe08cc11c8a86827702cc89680d31c52042c6c183ff1e8a5b7a08dc0b3225a01b40698e29019a042c6c18c9b293a17b49c784e51c4a500c8d940b381a6326c0598e19293a1b9408d8e2b09a604de3ad8240823701b40858d8301a602cc70c87611c5210241a891051c2d02ce414876100da034c0828e151c5203940858d830166093470b8e1f023638ac204814d0ef2398c01b8e231cc2386c91682ad1c4a11ec79591cc823701b406981051c2a38a40858d8309ba13647128e2d07fe22da059c06d01a6041470a8e2901ca042c6c1811b1c56137426c8e251c5a0ffc23d81a900f202cc0a282b31c3e137c710411b8812053403c40d3821601b400381072422387a059c06d01ca042c6c1805b1c520ffc923800303e501b603695f30236389409d82090166124c09f8e2c816738a408d8e2500d2042c6c1806d0166386412795f302ae056c7108d891c3604dc2f6915722621d8406984dd1c560c1c92440d38216360c03680b31c32093c714815702363894034815b1c42362470d81370bda455c898876102ce388c1f582091c2206ac0d98e131c5a024c27084d501c60a5c0694137841238a408d8e250216360c03680b31c32093caf981871c2206cc71684d51c5637bc20480791e9204da0c3ce290276046c71280b31c3201b40858d8309ba13a47158e2d0812169c161882d030d056e104811b02b63892104ce290276046c712806900da02cc70c82a70216360c12795f3000e055c1138e1b012a0824711803d080a059c4eb928b0ec21da4047800d0bda44c442887dd1c4e243c11d848d1b12038c71082c5061238bc70f8e1120fe050c90883492ddd08261138e1b012a38a409d811b1c4a01a403680b31c320a9c0858d832be6016c0ab83a5041245540478e27091a36240718e21058a0fbc08d8e25011e389c2468f488413089c70d80951c52046c712806900da055c104822d07e636240718e21058a0fba116c10b1b06016c03695f301663864153811b1c4a1234713824f092638b479e87d705c20d9c0708157045a3884130871d06c9098603680b31c320a9caf9810b1b06016c09d811b1c4a1234713808f0efe1fe442c824f1c521254717905504da124c71680e1044e386c64d8f150cd238ac31184d109b658ba116c06d0166386415395f30216360c02d813b023638942468e27011e1dfc42c824f092638b479e87d71c52125471782e106ce1c7c4598f150afe387c70a8e2b0b4a05ccac942279c5204ec08d8e2500da02cc70c82a70216360c12795f300b602340fe94191ea645542f687c922c6059c71183a50412243c9cd8e2705ae38ba104c10b1b0601b40598e19049e38a48b181671c46046c71283f508160b0a0b3c03d080a5b1a0adc1b1036a4dc209dce292e0a38b403680b31c320a9caf9810b1b06093c0ad813b023e388408d8e2500d211fc23c8e2f1c4e025c92d413b8276046c26a8e2482b7046c71284e9027504860038157028a04c4b78411b9c520f6c03680b31c320a9c0858d83049e57cc0ab94ad02420ffc23d8e2f0236386c04a82c501c6019470881671192056a0b3c1b10412388208dc0b31c32042c6c1806d049e0a9c23d95f307fe1d2c2f694ad1c5e0f6c09081fd0236388416581670412384493b80931c2606bc716872b09b256bc16186230f8a0982104c00702ae326c0d581b31c2638b434a869106521c6c29d818e82cf02cc70c808d08f6042c6c183ff00da0a9c12795f302b7016c923411b81663864046847b0216360c1ff806d054e093caf9805b248e11ec0d88e1100da02cc70c82a72be64912059c06d2be6042c6c1805b01660a8c16482c1058e38bc70d8e21011a38a423f811b1c4a0ffc1138e17040222240ad85ed0cd6199c38f86251c5a389c885837d1bb6388a0adc10b1b0601b4af980b30582386c714811b1c4a0ffc11394931c2d046e08d8e290166)) (q (ReplayFast.packedGroup 6 0x273e2b691e290ff191443f49af86824b9a4c1c2250452080cb0c497b81fa4aca4b7c0fd0151252e02990ec923f03aca09491d8a8a420248dc2c50c6a4b52119c2331b0210041fe83f91c0508ce119891b080e100c703491ba05610247004233846640b2489cdf32031115e3a18456858f0b1c12349118abe0f1427f91a6921b196c19a89ef265d23d620894648b37166c94448d18cb20bac34995ba91931974613489ba93e4bb48c748918a8613d2445c265067922262b6921290b3196c975481d8b9a53ea40dc5051dfd04ee939813b2371204e32c909890231734325880da10e4d5a3fbc7d90e86077c0f292d70e5a1adc3ec856d0cae1d0c1ec8059251a11c43fac05127111f663a1856d0b891f2e051842a846708cc81b423b868a1d1411d47c38aca06623dcc3cf07aa014483e47b7843e21923d8c24b213d1e660b780848f2f01541ea448994d62b9417a891b123a1e5c3f287df0f7a21dc3f58619161608742e682350db6503412994fb0bee0c4c18782a901e2197424481b1068e0b7c3e6958f16211e5e86c8ae48f2b11fca6947938aa61d4a3c4cf771e42051c6e747878b9a4e423bed0e7061d184e1ad861325991d9636d830e8eb71eec12a4757843a553a3aac5970ea312d497a44a588f612923a5c64d043e21a4879935f0bc91cc610486c527c11b3e46390e08d33147480e4693844a08a432c919e8d1740d492846759f2e3eb41848f1a8cdb10641e7466189960f14a9c413588f604d2320c6990d2518de1af8ca925ad18ce30193488c4b1b842c8868b0e591856369915c8c271cec1c7838d2bee1cba15bc48f056d184602a945b07a9183ea3e8f56815b03f4056460d8aca52c223ac4750ad6110c236460b8e8e4d922fec6e10e61172e0f9847b1fe516d63a986a90bc516061e294f0822b0454a88457fa3de56bc19b457b822206dc0c7452b81fa137e02680a889a70874a1044778e86249a209c67108171b8caa343ef8c2e197487843eb8ca64fc21f2c21d05860c121d7c43524d10e8e2ed820887430124041439baaca17921c3c1c90fe50df632a826706860a7a1a9d61b24250d4632b874320950ca6325864518450c36322921686170d6ca7a43078cde0e1a16cc67524a90b5e354905085831b545c0828f85820a3c8dc42c18da61b4435386a318be2b4410e82ff0fca21b42f382c10c362ff2161d3250bcd0a3e14786d10da6317c3378c630da22b4432286a7043a4e32160c3c118810a3e33b828e857f196c74842bb88ea11c415bc3a708850a5e2b28fd8851f1b4c36a8b82851b025c2478edc85073bc473c82618296366211fcddf088508ee175838c846736042028e0884634214826422d81ea4152113c65504ce18fa105c5db04d2082621a926a83f715942b08c46830f1c2c384846a82af036cad9413f88fa06d4431413b85963c22090c145024e4f5208fc111031d042e07a82d881a7011c94240b381ee49f2036c46d0cb642842b58474801b10bc005c6532559001e0068e1901663844003806d0016441470b93fb2df1002e085800b01a5004618c831b0dea05e2006c007054e0ad43d8400b800e01b408296011c39001e059806d01ca042c6c1800722de38940058121061a11f423f800d1c5a38bc70c84d5023e387cb338e208017004470e810b1b06093c0058e188243042c00880d3820e01b2005c0111c3a001c0858d83001648fa008c0072a865b7a006d16f1c4a11f423f8e2d1c5e184c1d7400b840201b406682432732180cb868e24800f002c0038e19001a02cc708806d01ca03340858d83048e441c70b82511c3a04143048e291c2a04d4712400d801602cc708810b1b0600340a281471c3e48d470a400d801a061c3b087c1016638440d58e130016001c70c801101a638741998e1b2dda07ec817400d8016001c70c801100da03940858d8300b604ec89e40078216360c0038e1703f201b4072800b001a055c3b09131047604843e0813f1c3a40bc70d823d016638440088333121a06ac7094121800e385c0fc800d02ae1d84898823b001601b4072810b1b06016c090801110c5055e0038e1703f2042c6c1803b001a002c0598e1100da03940678c9b00e601dc6f7814707ea387c70a830d020a059c0f98e1d1c46389410483a51e9213442f6908b2752043479d4007816638440858d83000e051c70a800b1c3e0de46f781452315001e006806d01ca04fc70e800706ce1d94006806d01ca042c6c18073030e000c0ab4007827e3874006800b01663844036810b1b0600440ab81b3034a38b470a830d030e1dac41980071c4a52b47238e2e800f01b40598e11034a385418681b31c5a06ac709800d0192031c0858d83000e326c270820904160a3c711420b80ae0e9401a84e72105082603680b31c22069470a830d036638b40858d8308125baa0c3c06d016638440d28e15061a06cc71680e50216360c03c96b708125bac7124157827e38740598e11021650746c1413f801a002c00880d38166384403681051c2a0694072810b1b06016ca0d400d801602cc708806d01ca042c6c1805b049e093470e8e17020a38a470a8147034a00444318761001a00148914011811a022cb27400d80da03940858d831cc601d471183ff00ae48b4712400b8166384403680e5019e042c6c1805b1c4206c40068e1d020a38a470a81470022) (ReplayFast.packedGroup 6 0x94034806508a6566c48380db0a36035c27f855d09ea12b4376415783ce2444acd4125920e032446640d78daa23ca033c915004b0094a8e8067004a5264064c5072659019e01288d701b2019c0f385171375019e012845329321574af0915e804f092c6434025804a009c4a78025004e008c00c81250192035c0f6845302ae0c7c27d92670ac223b48af88da804f009406b80231216063c37180d9019201a40328e330d9213d428d81ed063e4bca012c0d91c7e009417593b927a6019a012c0250ada144c01340259e0e006471f80230246009411180d90d36087465e92751d693c1e00c8e3f0046048c012822300cf087403380631d6236441278eb29cef3b146cb824d1d6538fe06c81e71221386e2b48476936f1c2c34f4991829639da4c6c61f11ad24ce8988761243523fe23d83de91ef149c21d48e784ee4772464c58326b10c9680a953281b33f5c4738933119226347eb88ff01b21bd447b8fd7064a15c430e858d13220874a95498785ea1bf486d49618b9a0f92488c743139e24424afc65b0541253e06d806900ca146c9ec94a0927749346ee49118a42009a477c34723fd23a6325891091cf47e406c48c99e0e03620bec64b0b9a4df206cc0d902fa0f1c49d40d982fa03644db417d81b223a44a7895f00ca23240be88ec91930c942b8806900ca502418e84530b1a05f403480670046006409488ef1dd63b1c46488e70be2309a4afc4fb0a36144c476895f08a5253e0a2894e91d3258447480d92a3a0194031802300325264094817f09f6261a4b0c1cd01b254747eb88f7126638fc70d84fb12c138fe06c951d039a23dcaf08e1ba08222a44018e3f06e608541668e1a930f457c2ae851708a5258619285710b1a3d32474c06500c605dc9ea88d681b323dc06c80d70c3e25841b291390c3223a41a4951e91d33f5c033898711d223fa89cc61f29d5386e03380632b4d258683380d70192019403189610a464fdc70d49618c3e235c4a7c0d701924f4c0f59266925b146483348f7929e23dc30d896091ef44e40348067125a4ee447b913f9f623e5c2f88fba91ef087447b513d8e861a7a496c92d227223dc11a869727724f0a89cd139063544ee1288dd8919301a403388c92a0544e630f894ea26f09a419e461386820d6c99d8612a2573e8c37a8faaa253549c18086ad0d66535a892c703296118de31b835f0815448e2248892a23b45fc2cec59d26b5446e0238080a233001c0c88ea8a22b1c1c3898394a0732c24acf448d891a588a237c47f0916121481c400fad7a003c23745418a82123cada407f8b5601fa335c47f055619aa887c343066d441e23c84490946462404e44bd897a12ec01a510588fe12a287ec049045143c62b4873f0b0616fa876c5c9037a16fa874c4672565439e113849125b5437e0278228a1af079408341fd83fa0ab412e50c58686099c8f449418aca553a190c4911281090e20a96e90c1200cc19080cd0485056e0d8830928ee056a71bc0951c6d42e604591c680ff11e407b807f245542c65f083c1182d278e1ff89e2a15b173410e85e6a0f70d0419b4f099e1241ea584c50309fe2c22099c133010142a625a84f2a14b1594967509f838a06e4941912695a70f2c5695091a1220a6a84ec08d054a455284ad5270601421e5438a8d09fe2a0a842ce0720ff47544ba5075977a1584978439b8c9a0b4c10d839a900f11c4403846aa09719343258b1aa07712449c950378b9a4d5a005c43500151df63be836ca06b4c5487c5031a7ce3aaa15dc7190e2e0aea410c50b104140be37183a5062a0fca816cd0704ad40ae01f914922814066325954ea00321842b893ee9f5b13fc87c4fa18d024ab27c4c1010a5d237e42e87fd03b243a446f85ae9cf303b473c4f5d868e104a0bdc31b02f53d4e38c870d0b7e17242b88f529eaf1fa445490de9ea707349e74f4d9fae24cc9e789909cf7366c0a58e7a9e9705246c54f45854e03e4b24824f20753d0638c870d21f93cf61b6918121f53cee32587569e570eb448794652b493c560188021025505f600c802300c605f2784d5ad28113c1e373831a9de3015c916417d825605f2241c08b0a5a120c0624edfa16246ba76ec0e7262539e62248479211939d62ad81990f3e1e6c86090cb22e117ee2fd8f489cdf053c0388ace9cc7159461c87c29cc31be48f54e358aca53b23dac6450f6938be948908a9c5b08cc5f14e2b8dce1882714c4b5286256440f84e2783ae53a2712c58308ad388e9cf879e85670acc1578fd289f346ac27c4e218dca1b7c3104e1f881a13c270ec6712cfd0c562cf83149c3707c40bb4e19a67643120adc2b302b5126e07b849a9c2f157498445318aae14c270ac3432c2d384e046961e9c2311fcaa4488d8df22232704c5650339381e24093ea9be7111cabf4a3f88f628fa6f7c73725b1034e0b580d29bbf195c9464ddd81ce576a6edc2eb2415361e01c96109b071484b1e48e38ca2238a4f2c65913c9189639c86249b031b8cb224d798ca2584a6b4c0912c81130e32284c29aa71be49a64cf18df2555a4a4c36112910ba603182e8996f0fdca2a4cb1891e575a655c64527191e0e39e8782993b1914a784c9b8c96400240fc565103d318e324950898bf1914a9a4c2b8c9a529a3e7c64d0f9d308e2b48c2a95a715acad549ef8ca2577a4f2c3452b75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdcc2d9847d036a0aa4a69432781ae520cb5640d982ae2fc40cc889f12f2035c19380d917d2156c60f8887160a19144c68bee81b3161c31589930fee0362193c0d717b60a5cb454199a0822d620abc157064e066406b8619174a2d1c5488e27043a12fca8a93252159066619386dd0d9a06640ab8ba30aba1cdc06b8465173a18645d28a91043a3b6c5d386711bde114c5d08b47095e389a232cba30aba035c32583c526190c9e0cc815717460c745d4415783321bb419381570e6e119430c897d1b02159436e80d7179a08743ab8edb0c9a1ed45fc8c07095e1734aba8b60979b035c5538aab095e1734aba8a7e92fb035c5ff8aa90b9a0f9425f957516b90c9e0ab86ed03321cdc19384658b2e15ac70e84b52c8d0c9e6c086dd08ca193432283270f6a2fe4556821d295e43e23dac6570cfe1cdc33890691bde0d8c071869f059a0bb44c48ae4864f0c9c41e87e921b22d72232c56501ae1d4c41b8465064f43e45fa41578332520c376897d0dba1b3439b86711c3a37bc3da8eaf064e055a4bec0d70d821d4c43587571cd525c6338826702ae3aba1b7c1d70dba19c41b78eaf200220023dac7371c3a15bc49346ed8332035c4b886ed180625f43999039179a38043da4bcda0ea58d48f5818305e62f3200cc0191c6d12f600c84bc8c270064309494b8032252a09dc01902751fde00c87f6921b0064486468b80321a2a146c0190519045600c81148bab00642ea42d980320b6231bc0190c6d3a9e00c8ea6a2830064b35513980325a1a88ec01926a9434600c960ea17f00649b742e380320b8a1afc01906bd41fe00c92d686af00641ab505380324cba7ecc01928d93b9e00c8ee69b1300646c44e7d803239f2785c0191e15375600c905297bf006495d49958032496a4c5c019217d038e00c80e2806b006401a497d8dda300c2ae80d717ca2334a6a46ed81ae1bb42b28733161225f43228e0129ed25f606b93e88ddb13fca418bdf0c961bb45ae497183324cb4601855d12e211943268645161e38044ca446583ae157406b875320ea43040c190d908c925c606b8be5119a192c98646a58ce2099c352436f8cae1cdc3388def068e51e41b7494f868e102a376c0d7266106660cc858d12a2253c00c85230e6e3abca90867106c616fc2e0856903ca4b5c4b8897d0dda262a4c7c87529f5253e36e8dd4833306645d4894f12a3006432b86e31b02163493991b90cfe1f641b186712576016483e494f92a2253c7eb8a2e929f2e741e282970aca141c266883910da55c4a028ba4833306644a7898f1faf00647eb494f8332253c71ac56d0a2e4a4a4a7c0d70aca0a5c9f446a582ae1cb20ccc565033229148af894f2ae21a920ccc56501ae52cc0cc8733161e253c4c68e350c8a2652399c64d0e651a9651c941f148106660cc829793761b020ccc56501ae22d43d1883b052e23340e884cb033212b4257818326ea2fea14bc56501ae141c8bd86a5052d3f5e2c692732372145c1b192d703ca1702232c0d7116a1e8c0cf8099107611949868fd921f215c41db84ad08da2d6c21a842d08624ac27a6c56d00493c1e0e883729cd72a8cb3d8aac9c7f15aca444733843e2502360c64b0c8a2f8a315c6710b0e18ac39991ff0d82238c199937498af196ca9248e98ac60f1447486a30d4a315ca264e33842a2792713c21d0b9a0bd49a594c08f97006498d86570e6e164c829869f0ce21f2c96b4e018cae1cdc338869f00320bb431089930fe635e49bc848f2cb130062b6865708ae172421580fd2712201c0109080961b19343228b0c937719c48dc4995a2be30324c6c6570e6e19c434f813d0c420d442e9952e929f15b44a742978a0e0a5a4a7c4fb25252456b148aa4922318645f0490b80321cdcafc950691e718645f64157a4d2055c47148db88464472380c11922d51bb61e28423243e533c88e4661868a0e521a9c6c71c8e18ea06bc0d70df21bf45fe84b50df2035c37d8c0f0dfa2ff41a9899525ea4f840c685471c2a42dc5588225235e087465f454780324f840c692f5086a1944199868b0c7a496c05094368853099c2a3822686a7035c37c8bf317ce1c0435586a9272221bc41d8660825341fc21440d786a61bb406b86fb0252236c5d3834711e630047138b60920f15ac42c48f38dda0d4c2b480248ddb0d4c37d88db181a1bb427d95f111db15a494946ed8dda236e1a988d78e6e3872466d55d17e1228619393788e6715a42c386c50d7e1524318862a81b315a42c380d88ddb1c0437d86ff1cd63032315c587228d18762b592268b8743949f744538ad610d4329863d064e1c6a1a9c6fd0df62fe4328873706a6170c3ff947908a5170e37e83530d5a1a8445087ef0dd62fec3e68619068e2a9c5fb90d116b5114e37e86fb17f204a45d08f5d06d50d4e37e86fb0ce22fe20abc5d921ed04a637186fd024a1bec5fc835b1bdd04962cb94a481b74b3435b86c10e760d6c2fe873306824edc98f818d031615a42a483530cae59d206cc6e30c5657249ac40d78b2e5482034c5870e72170a032c6550e35018e2cb84f2804b145494940238cae41aa00cc0251fae4f9406b801901b200944948023025201a428a93b900ca018c10e8d911ce2052c76040d7804a0364494898c80d3187401240679ba217c47004025804a019c092891480cf009406c815700ce) (q (ReplayFast.packedGroup 6 0x539c8be86a72459189e59b8e35029d0a3e32286fb1fae479c8be9337112a1a8c35384fb11022dcc8dc88ed0cba0a3c313842318c62b9a5b9c64529ce09cc1e28b729faf191437d94e722fa1a9c7eb922dac6a2dfa59bcb37078e4602913d629210d487e18e8ae8966f0f1c37d86e7166e19143ab9086966f1bec377889f0c8a221a592d303166e0c7459240698ad201a2031c4b50dc6018a90dc0450541485e35784caa427016425a9620a3c70d0c32b91e324170254048829ea3c70d0c32b86e31b0232a433f8dd52ca2038a8c5c15d09e13f5e1a18fd721eb19649694c01895e4d2a513c74318010ac6982935b25860ac4a5b452981e601d2261c6fb23c5053e0a784c3078e28a42838b7a898714a41e3814f1446140c50f8a27231609cc1e28a210ada59cc2618a2c92d30edc1394529878e053c27d850f0a0e2d2c513896903a2191437d90f50aa646f49498583096a2dfc962852916f143d6a7391dd26662dfa294d0fb113a411444f887d0cbe52a44d888ad084214a494d933c852b15c422b414f852a43d45148a8b029e2d4a904d0f30f230874a8a427f8326086413f414f8dde22a440188a70f22227c87981d11e0e053c1824295a1ea1914377889f0df60a54b068a82829f09440a742958b9e191410e8294a40b420402c51ffa93a4d2434f494f859a1a5c4a7836aa35b093c8d651f98ac24cda8f4c73707b115762d0855ca3cf4c0c5744bf381b22fca8f1c6492cf916262b485889147195c45148e989fe23a23e5c5870f95441607c9104a1e3145487842d78d420b5a08dc47d02350abe07b82ae826b03bc09a4429868610a218ac6e3062947860818798a32b15948ca51df866658e23d8c2a70f61258e37d8962a3b703b48ef4cf18c8a33c28ecc561258d2436195890c8b03192c2c051d580ba56f2276c0f309d91e561558794a273024489c494981ba25222e5c3ff0b950c3637d830c85af1bfc16b51d381ea5b8a059c1a90165046e0d4811aa3a30a949024b3b8ace2cea88ed5d12239472632a9682855f11ec92c41ff855e07fa4f8d33b13e12c26584959e9937158c64d50bfa67642fa578d30315e1471e17a8c62a37f1d0c1ec4b09ab422c242848b2094930f041df8a48a1bf0f045b3491f8112247a827d04f21bd46f62b2855b16e939f61b183611cf945be37d894722dd46de384870d0531460e3a39182939f1d1c0f389ce8bfb1cec1ad85fc944f289c27f850d144524862b28920871f0d5c1c750138df2404a8dac2f5228d46ce0c0810f02fd46b615391b0a357168491951a9831646a42a686c92ba946a60c5854ea34f37541408cb299530d8c65444658e561192513ca270a0e2dda5c4cb8909fe2de28d1c031096e56125c7cb8f09fe2dfa8cbc5610ace2daa60ec5650ace30728c5c565144546062b2856116ed16260f08588a2f719343228af0a2e7014c01a51718042029a4bec34112f945be37c86fb173145762b2856716cd40662b29018a2af1bec38251558aca1584560509585ea0f1484a514983ae463a8a3c56521dd0d7e1af95ae8dc303f414e40db86821d1c370835b135e036c966872f02af070c0ab510186922ac2871c7df0fd642ca86fc4b50ba9426e1a186591ccf399c14c507585ea58d2832c6452c69410617181e9068a0e4281cc59725452fa63848be8a033159c55950138df62b7a2c4c5890b8940062ad856718413cae0e485a294bb07440eb8a5c9cd7075ca2b4e67a7660a72732c0cf01be07c271bc5690e3538760f395729c031b142a44c078196033c2d148d1868a2342601c56b286e152405084bc97f30a6486f829c97eb1ee46ef4be98e2a17225e6d0c70b910a5e14b80e297531be48804b47868650aa583d50b29c255e2582c567160526362b2856717b525f61ab90be92f3156c58349738e8625c62b685c8924b1914492496996b2141c50f46858aca156c5f446838d061a140714915853a420c86f490b8d2e3aba479c6dd0ce237bc75781c90cb219c4834890a91470bbc34f461585ea1852352c6e30d4921ee2b0917c8f9716443e546a58e6e1a923fbd3670a6d1ed637192e08ddb219c43d92e48c6f033483245b3819e037c0f5455d8b3e038a1b7c36f097f12fc22484471cc912fe808844d1ccd0dbe734901b0896404a185c21f14d5036606c834106b60dbc3e695210dba37bc366830b135e070c2cb815686170d041ad96970f9a5484232830b0dba37bc33f86cd0cb236c478b81bd17be2794468802100ae11d42cb856e88cb1cec2c983272bea41fa1b7c0d906b61fcc310432785de1cec19343539b0218da193c98b20fe4b4214bc1e90b91055e2a1818f05fa228a06dc58701b503660ab8b9f01b213ec19386dd0c322fb4552829717d608741b786570ac2075c76d889b17de2c143388def04ce3abc96d92691e560d4c84d86c508a725a427a436f81ae520c80c8bda852f0a5c193c15717e224540ab8bf1064e19343228b051c022fba193cbdb0c96245206cc157173e03641938beb08a61584552821d1db60dbc5f7445382ae0c9c06c80d729062f6c325875310d62a9485588f2864f036414bc95102ae0c9c5f78157052e2a94a8b8b58864f2f6c5cf862b12e218645828bed154a17340ccc09b073503660ab8b9f12e625dc5f88199113e229c4548861100603645f58327088a15840eb93ef21c6) (ReplayFast.packedGroup 6 0x380435182150bae19148868b6ea58f1a8c963866f05ee0892963ce010d46085488686a3042a0c945b651c98cba207270dc64b0d46085416b4e018d460854b3448e98e6e380221bcff9086e04f470d4437886e4724363802111d13d9e2b491be9c0319447b344cb878a132a2c2c5090f2910de1be91c925ee4b747fc8c1d003a07040c7961b21ce161421b8e0097cf03645f35289860a17849ae427d843609f2351d28909a61b9c18d814f043a58a43518d151d694a2694483c715014a262b3864b0d4142562b3864b2129495e1df8bec9ecb4d4c58c8f64a3bf4a94959841ea2ef0bd437c90da8d434fa435086ad22ed47069819256a2731ce48e04b538ada2d4a4f1c24f13c5426e3a192c68b131d1c2c448a38e8a228a219c5d90865410619691de9eaf031c8204e158196426a601c0c718051fde2ad87f6890706bc2414c3581ee57fa13cc70304f1278e23d89e2921b024c4864c1d81fe44e256fc2671c2a4eda33ecddb13ca0d6c1318f172c762f7c33e82f68d474b3c7ab928c89a7134c373835386b65a5c1a0873b0dc636041a98ca90c26262c18f81e30721134e94486a309a6307455e8ac92a0a2b7a269d2d9186a173c32284d2a2fb325c6a582511a3923a611390e708751a8e35182eb25ce3fe487d889f21e61b4437c936922fa191432588e90f222dba973c6a325cb4b94373831f04760d1c80688aca5cb0bac32c874703ce3c5c1a3955b11594b8632e8924a5131a8c1758ff891d32b5455c88e915892c76aad93f294f70d1c32e8b468d474a2458e93032c5229ea16bc2d70d4645f296cc64b2c514a26a349288a5af4c949f15289a0324a22493c745124d185658c8614a5a7436453347ad8f5a22da968c21d0c294b3e3c8928ca1af01ec86b454d8126025c2a64d6b8c9a35aa963c56926ed441e07691069f37016494d4dd39f36374c6e048c98ad22322962c4170b9146ce11a8c4e8303106c20b8181236646ba961d53f21b14af608182a0a5770d6c2094ff583c23fd2958c1e905b1164e2c980e29dbb59e476e52ad8ace1162954ce591bc54a9e0ef81e505b14a764dd814e979b1d0cae78bcca47f1b0c364923ea52f48d428180d6a52b1d0c71b528f8e8e38da946c64b0c9a2b9a945c64b0c9a29b2944c6d10df243ec8be889f183e192c5365285a42a11b28adcdd52509444683e8bdf12e1429e90a90a7053907f6888915b03f94a1e82194f309e5379e55d809b14f1374e7cd8dd30496379a942c671279905e6b728178a507503c43f46ed8dda502a344ccb3031d1a1e344868701c5277632289dc8d1b1944338946a86bb1cec1ae868c85cb1964172869e931f173caec898e82fb0f140be527d8ab6159455f420d848a546410688e291df4fbc0eb857111de0db293acc47078a30b2937c4b52a59499e2b28c50919b47b44664e939d26001a68dc273168118ee31d863d0bb210ea08ac035022a043c2794d15a39201341be41f3807607ca642cd1501ae346c1ff8c849023159c40852618f5e11c292dc097018e201a92ad2552d35496601a84390d151a8e3518e86966f159459b52578aca156c58f52558d8a57aa5c4c6d30daa2e22928c64b0e092c56325864d162949264d8865f2bb22302923c6f90dfa31924dbc9b708d5491619e9243023d0d9619b836524870cdc0e0833c9bf74cf45db4df99f1e3e542028db883d743b40f585c89bdb37e46fd8dec9bf3407c6fc8401204537ee20383f91bf548fe2c194f890b7038442d52378df2530a91ac6f90dfa3102589c64b0c9a2c4a916c5650ab630fa8f6c3bf0782306a5e7c1d303a22f3a801ca5f03ae28da6ffd5ad216928d652e8a349bdb37fc1fd90269bd71b8c34395449bcb1594a404581895e1602219c43324d530561df83c11829376607e846c94970fec7e34a21944208d45254dd79bae37626f0cde11bca101c20490029bcb37ac2018de49bc337846f6513381ee44ca8f3c1c309e13a967528d8ca34b101c6c64efba7ba3bf41fd8f0299474efc6d14c9f993e328c77d518f9b22092c6c94ea5a6420934752513ba276373a8bfc05707a539a67f3814b1e4137466e983f91ba1039eb7f89d701ce39a26ebd17f1bae101c7f7517f8812100c6e8513b9fc20ffc7f24fdb85ce0ddc135907a9f573f6c9ed8dc7049e3eaa7edcfdb22763e7a8b7cdc71f9e0ffc7e4515da8020934807c4051f853fd60f4907e9fe33b441278ee49d470a9c7514de1ac4e40226eccde11bb13f5e7d883ff1f6937867f884051fed1e9e07487a6855b0ab415a8de09c6b38d46ec4ea381e2093c039c2e1234a01ca71acff107f63fd2712c0cd01ba07b2140c28125d137d66e08dc507ee36fa2cec59d281537c601c8006971703bc0ed491392262e2c9fc8df49717403c1fb8df096e73cfc61942578f76095a5a9c7cb1d3d2cde2ad8c40885715b43a1897308562bc687691ec91db21a443e917f262e4d6a13fc703231e0b4c13f442b8856115a313c55b1595053e1e3814f11da2d4c578862716de196c4a38b9921f622a44018743166e13ec4b98457039a15c41b994e1184d2cde9968b7a8c4f23b42b3862691db0f1c0a786a797160c745bd46278c96053c1e389471d4645bc8be44ed88fa13b2147c56516fd053e0a783c7166e0a3c28b86271c4a46f2313c3c722ba0a3e0a783c7166e0a3c37d86270c8a))) (q (ReplayFast.packedGroup 6 0x4d243e648a79b1a211c1ff8e94914b087c50d489d8c6a1a3a43eceef1dd20fdc775487b814a5542423d1191d2d2066ad895990f991e767498e9907f23a523accbdf05411d3e93181768dc31b8473346ef8ad6315a374d30721ca43e21e3cbf10ac62f92100c201078d1b56861819e8da31934aa946a781b22eaa343c0a3020d1a162b0856516411a0e54a83c11521194e10e821f14ed18a64fe83c513fd185610f821d13e9178e77d8ca2872b1c2438b83948baf158c0be45898c9a087c74345858bb23c22290c5cd0bc6593443786ab29b512ee61b83c518a912c67de8fc107fe37d2232d0b1078a495a217c2732112593410f8b3c87df211cb268b3e87d735f47e843c7ab323d6434f43bba93652121bdc01b005a0f54af6436584b221fa1a5c04b07a90036341800c864b194c2d1916d2ce10be601994408563194c1a1826706fa029405184330122414c85f92431cfa1a1c217863c84b70d0c1338ff906fa10cc04880a520a642fc42d8c1c842f243419d40c3864a030c0a78653042e096c83487370686099c56f926906c610bc8ad425b86f6030c1588217029e0c1c12d83c706c9096e0618b950dd6229c430889d208a227c879879d064a111412d82f91e7a0c740eb92cb219e0d241a58dfb260e3cd449c858527e50be63ac94e70dd622a4401889d0fd6411444f883521e60be49448b77135a310ca8592fd2af24d1c59586650cc650f212dc14f04b60eec2b993f314f622f21ddd0d9169d0dee06182b1029e0c94476821686cb460437442b1864a030c10b8743029e15b41a1826707b2577435e8364851f17349a5428d84ce0d9212dd0d91699085e12d828d0c36085c3778b890dd5085e0618325029e085c338865326061cdc34f88a91006253c5718b2f22190a3612d83250186053c10b87550eb2194c373930316121bbc44f90f3210e1e443738b090e6e19c43718e2b0e5a3e842b8842114de14c4538425b842e030c94e421784b60a34061825b042e1bac44f883521e60c946f4828f21b23eb2147c14f0ca615ac21a8d7908e2201c3d780cd01fe1b9c18d8225048e378c969425b8da21b5430a4217842e096c146c6eb113e43cc98190d915e9096e87d88a91006227c87980c30df21b9c192814f04b6470460f94e70e86194c18d8225051a25cc22b81cd0ae2309c32e869f059a0dcc534879115c50a362908417024e3ba42f08eb484b71d0c30d92ce842f0c943a1856d0186053c329825b1c5619bc2e993790d3e27bc1f59519179a431c10b84fb0b8a15c426a84d707dd096e19287430186053c32980d70dd6227c44e88a9208a200c12d8685183e2b945888b0715ed096e2b68653086a42dc40387b9019a032c06785d90976444460884fb265a2fca10bcb370dd6227c10b92970a06307c5944217a6064cb459440c386f60a3414780c30b9e191437d82170daa47ec8aa9330842f191437d86e70bad030e13685cf0c8a1bec192844508ca1b5417a86eb20a22f5c44f889d0442085c1dd887d112e1fac98284af0962501c3a782b10f8a206421280c3090a096c31444658c8a1bec8c093e8851f0a341bd86450df61622146c28d08ca0c92146c28d064a0f1c147446586820d6c99d874706a21adc96684650e5d175e5bb922723f10a3e14786a68b134c0c2c486d505ea21ecb1a8b208b13487c576437b86f622942c489470bae227a4a3c6ef0dd657c430d8b888baf0dec45285d70b130a341e38588924b196c97d8b531fea0bda476c56b01a2151a452c32524fe0bac13390c508663ff4052897d0ce60bda374cb8f22be2dfa346c35b15bd11de93f83450ada11dc35e86b925610dee1bd8b25051a4aec981868c8d4f2dfcab3915f16ca141c4e78a2c8d1b395c5944615a6062bd21bdc3250ada0dec28b918286f70c942b6828d06f6162436a90d90fd222a437484fb2b164a4c30d861518e116264a38b9886f70c9497c86a6864f162434681e106f60c9a353d1c126060f1c50694b315d116263ec856d0ce21a3489c859111460b9c071428da1f6162414688a5064a0d1432d82eb201a24922c4c589163a43ec44f85d7a1e643643534589a5ca0a321c7c80524550a362eb83250cae2c742b6931b11da1974451946b0b12201c17380590c160a3484086bd00663f6a146c74500b20d04146848f071d23b6192856d0cae2c7487d889f21e623b4981954a8b13162498d856d0cae228ca358807085a262a2a3c435044e10a43628546a563099c96e90e71ffa0d5a313c5610c4d3eb65768ae91f5a2baa843d15f15d12c763a292c7064a43ec44f86f925620d1496c8b1d0eb2221a58ec3250e8a4ac41a292d90ca60bac9638703163a4b048864b1d85d61d1487d889d208a4b9c8438b1d16ed421e373915f28d2421a973cb75063a2e0296cc61d0d761ae460852b1a58e175e87d889f0df24ac444385d70ac22eb2958d0fb113e43cc32690d925614b3e2b68653086a50dc85b880701fa4b143104c1187d64bd432e8c10a58f0c94329931b258e19bc6bc946b085e262c0f0858f0fb14b1e19286530dce15b49ff92c7139e1882963c31f024e331a958d46914cd3cf60eb8f3c9c4b186c7278e25212e1a3c17b528d83c24ac2700c031031d2db637c86fd15a10c9670092c70d460854886814f0d4608542eb928d064a0c1c5b643258d46085419252c7a58e) (q (ReplayFast.packedGroup 6 0xe4a111d12509910886080879883d3440453f41e189de13c425c921082773fdc804824f1c1500a63a185bf0aa6115c2e080ad03c21a8c303813b03d200a400382211dfe3c3c226915f17b5088609d845703c21a8c10a80ad044219c433790150da50886014869703d204ec2e084570e8616fc0f086a30c0e02b42b487152b52327c5ed85071472079c0a740298b82115c0f086a3024e52140f396b503ca00a416c814e83d3115c05683ce827702b422b83cf08ae1d0c05685c10b7e1c540f086a31f12088410a86e70e3208cca32803300420f4409d81e503d20a7c287910d144504ee2e084570e8616fc38a871903c202b43518f89044208cc2b484f728ca00cc01083d10c02125430382150dce04ec111836f221a2d9a1e8c2330c02125435186e70a060f4409d8df704471a5c11186e123de4a9c946832287a307940f4829f864637da110c01b005a0f44a32823283c302b411084550b821d0c22b85bf0e2a3e240f08719090e0a7c5ed41e1879e078214fc5c10e8616fc38a80ad04421c6422b829f090f1a5c1e7949b05f208943709485233a0c8464f429f8b821d0c2df8715015a088422a85690aa61c6422b829e83c30784119429f842a0a7c1e080d712820894360869704ce1b8214fc3cf0c3208544a28e4d053e3e248e782f9254e4e6c716429f842a049cb3b8eff1dfa3674204829f17b911561108215015a1d0c2df85690aa6115c4668455184a0a7c60d44558e86115c05688cd044208542df85530c96115424384cb0d5e25142f4448797e2561c726903718a219bc626429f895e508a110c5c108ae1d0c2df80ad090e124446683cf0ad2154c38c8715039a1974110829f043a3ebc7e08fc30c420c8c1fe84090c0205bc6e0429f95762b1c56784af2592132c04c8de710720df414f8881290e2b72110c5c103ce07a409380851d723c0477e8eff1b3a087411084ec89232abc06b8be517e2192c10e8940890f02b43a185bf0ad21c642e081e12a02407427886c909720564a79916b06710786a32901d0dbe00c425b921109e502b62d9848708ae1d0c2df8569015a40ec2e0897b03c205146dc86a30e321c542d28491054247f430f80b5083646bc4758dc91f9a3f2c7e88df1090249c2248c5c103c207940f3849124c916ce2e087430b7e115c056897b1b721c6438a86970d460a848fe861f235e23ac760448788ae1d0c2df8569015a40ec2e0897b03c205146dc86a30e321c5424384910d4616948fe861f016a106c8d788eb206637044d98fc6892317043a185bf08ae02b44bd8db90e321c542484487828a0fd42d28511107e44b45168975090e124634b82a0890f187c4758fb302b23c72056c5c103c20794b5a81450e8616fc22b8db90d4615a42a987190e2a1694056861f083e477c0b78697054223ac7d88fb91f5e203c7db40ad83ca1a8c24a80ad2416375407182c50dc102b627b81e7015a187c4758487254e124476d8c3289230c6c1b74487803600a44d2812b193d07862e084570e8616fc6dc84870922049c35185690e321c542d9880924161a5c15086e10c3e186c20a80fd058a09245ef91f103c20c8c1418baa90131d0c2df856908ae17046dc84870b6613dc34b80ad024e1a8c2d2861f082a23ac0038c9f1d6a3acc75f8ec31b223af475c80891bce268458d832306f203c457182cf1d6e04fc41445b38922049c35187190e2a187c20f8101254a44bc34b801d00420a847fd843b11d63a2c64f8ec310123af2248c1270d4619740678495092219cc2d9861f23be279434b8c9f000e23ac58d8c331d6609c437648098a5a3092243c4570e8616fc2b4903b0b8225ec0938db90d460fd438c87150b4a1a5c150861f165202d44758ebb1d663afc7618d911d7a121c078880912e936e634b87430b7e1c6438a84570b82473ca4d82f9044a187c30d948525021b841018321233a08a4024841f092a36e495396b503ca41fc8f74db9a18a47bcab68ca90646053c0a1836f050629324d9cdf124e1203e1fc89b3101e210c2884db58a8a43da6c7c1d3287d35f600f96069a6f34dc6be8db707fa36e26bec3ff08023e5269bcf911b6a10247c94ca3a86e41f46034c71906a3b6260ec1ef1d41230e36c830f1186223a374c5010dd1304682682d322f120d641a90f32c1a1a2e2b29288840f19441a0826705d6376c8628bf929360be4027820705f642bc34590e725624ed25f9d16f17af58ac20483fd1b812f3608090608da71bac87d86d318150e261a1826707112eae6f18a089733414c19f4b958d96420c08e8ea68c0f03f49d94137a93a181c09b4b8f854e092ca124b89a312129259ec10f0752252a3d8c1f90f62092cb2a4b29883657ba52ec14514ba074c5e5430b843a0c2a592c66f0c412c76270908a96134bdc3638226960f0f148ca450d84362a3227fc4ff0a1a141c56044ff93fe13fc5014af789c613ac8414af589ce13848414aed95c6558c72f4ae581d64272571c479088e22e253bc0fb08d912961fb84a4945b1e0489684872d7650ea50cc03d00ea59240778f7a941b06ec0de9520939f570469b8f4b1b1d26b64d68f251e4e38c41e48f22935b05247c18e431efe0f247c046338c661a7a4c0ca151422108c50c490d8cb224324bece7b1ded251e04281012af924e62b289fe921b485495e8084917b260404248a9858e) (ReplayFast.packedGroup 6 0x11f430286e11fc60eb405f8e5b01f603fc6e78fd505560a9425f8feb1fa620b4190916302cf028c230891b1fbe378c0b340bf9fd23f9423e80bf0ee620cc25f40bf9fd218143708fe3075a031c05f8dcf02063f5415582a51fd63f4c1908635088a428401f856b1f2e3b1cb0a820322e502fe3708fe31fca11f42d98fd5020a02fa2d9c3ad08860aac15284bf1fd63f4c416832122c611146c382cf112502fe3708fe3017e3f9423e844301ca16cc3b0876b10a220cc8a945b39eee00e403584430b651b867f2847d08861db4416882b22c6205c3708fd501fe04140818e5b1eee373c01c85b39bba1de42d946e19fca0aa415582a51fba3fac7e9850f1cbe14b4370476d88863f9407284a30892396c07f96b91fa918167f28fe908fa031472d80fb01fa12fc6e78f771fca110c0728591029a16ce3c484dd1fcd164602d882d1052458c059800300e912fe2218fe501ca12a2062cfe51fd211f422180e5011212fc790805d0366031225fc0891fca3fa423e80e5019e033406384bf1eee0404b628dcf1faa016c30290b9027e3d0c7ee8dcf00723f542218fe501ca1d546ee87630ed61dbc41985910b651d560a295c88c0b110c7f280e51052128c2c8d105089a3fac287c0b51fbd13966e7803900b63f540448fe508fa110c0728449220e128c13888291fa642e409f8f4306663f7225fcfe9035202247f2847d0886039427280c590c6031441485270946111422484be89cb0734221805b1b9e10544bf84dd0b81110e7f280cf1a4e0fd42218fe70812100c1fe8dcf1fbe3f8408180fb02020e9405a8fd51cb63ddc7f585ad055618147f485910352422c28784e500ba3c82302cfe508863f9c2048dcf02063f541fe8fe108063f7c05a8feb055611fc0808f770b5a03ec72d808901ca032c2748f2100ba0694a1484490bf73b1c2fcc6ab1fc516467f284431fce100c7ef84091b9e012c1fe8fe1074a031c829450f9fca11f404480e52852031422284490a4e12fe27b8fe28887110c1fa8fe5019e164405a86011fbe137426a850f121e3c847f4810301f604047f184bf1cba01747ea8e5b1eee1ba43b6880510a202cc6f9811b054a188c38e91ef1fa5164622180cf1a4e3fac2c88fdf1e9217ec3028ec72b2a46ba2c8c5911fd23f9423f80e5080a373c08180fb02023f5472d8f77089a1ba42d5956a8b231354221c3f51fca039489d8fe1020603ec080806108f60fdc7ea8e5b1eee3f7c04487990eda1dbc0af8feb05561ddc059859082bf040c7ea80611fca11ec0808f7701f6396c04487990eda474c7ee8773106620143b7804b01ca1d544048fe902be3f8c7038527238a52320afc1031faa04047bb80fb1cb602248e98fdd01ca349c1d385f91fa60a9422187771f2e06948b3815f1e4120260818fd501f6396c0258fe502023ddc3cc87550ee620cc23d80e50b56129a2fcc635065e596c2fc939488871f040448fe5019e0a944f481910166188c7a18fe90a8a110a3aac7551fc91e6602586e90eab111422488cb1fc51ba601f8f971d8e05ac8b346e186663d0a36ac0b51fc11b4e2748fe08d5706447a18111288d1a1648d8fd28c9f06447a145b3813a09c41998fd28b2306947f484d91e41143e6e78fe5227610147a48fde8a071e249178ec689db075c5284327905246420fdc55326d2030c0fd8657133a0c9c8aa80c303f646043c887e510da527c30c8920898f561ca4f432786861a1214fca5d146907d695a82130979072e257923a80d301a40e58c67189a159403481f517a60a7c6378b9321b226243f382cd0f46431404c94de853f31342b2829e80d301a42b28c4c80d32cfc626873303ea2f4c37c86fd0dfe1aac35686fb18e6317461c830118de1f9c41d84c709f60c9c0e681d700d2319a193cb3b0eaa30c20efc6c708260cbc47141cb83ea2f4c0e581df18e60d245c941dfa666072e0e58c4d0aca077c3388c6f053f2e4c37d86452761077e0fa81df1c8e31cc32e829f09f600a214fcc4d0df2159498c88352ac1077e62681df1812072c14f8d4d19963c54093816902da1e5c9cd8dec853f0d0c2b287430cb238dc1a88c5d186212bc1de92c31725077e626856515b607d45e981cb0e8608749fe83050ffa1f94436940b18de19c463986f90eae0db432581cd0a2625c461841cb8e8619640fa8343189a072c067869f059a04f41a8871b1c6e30c42a98c5d095e077c63986a50b2231bc02c842317260c6c961901b1dda0edc26f84be83bf192c0fa8bd3053e2e4a0e5c659068631343a181f517a6279c19382cd027a37541a8871b1c6e30c42a98c5d0c961bf42578705116a200c4268f0714c2077c7aa8b4718de412482c81830ae2072a193c659227907d619382f709da2e4c1ad8c730db20d1c32e81f50e4513b6193823b063e0c9c78b865905d61d145c989e703ba078c56d869f05b25a2463744c9831a4962248c1d30dd1121e2b090d903a61b52193cb9305ea0c9c6338561167e1934ac08487060630c43f4849118de1c1437c86fd18e61d5462e4491967e19341938c670ac2455a193cb3f17260bd43269581064e31bc37d84c918990c9eac08b3f0c9a2e4c17a89e7092230c41938c73189a1be4264c56524f51246ac08b3f0c9a2e4c17a84878ace1114626947b08ab0c0c4a287e70bd20f4641d92168727193c3a9429f8df2)))) (q (q (ReplayFast.packedGroup 6 0x560a12ec0bf1b9e01fc7f380151fca09747ef825f1cd20f24369425f84ba3f7c12f80c7019e0054066838f1eee3b9c7ea80bf1b9e01fc7f384431fca377468387610ed609b413a8271100a20cc7cb8fd323864b547f586230c6a37cc7f1425d84be031c0678015019a0e3c7bb8ee71faa02fc6e7844307520974683443d88f23f8a1d4c25f018e033c00a80cd071e3ddc77380bf1b9e01fc7f28d271cd23b1c08784eb09d2138c1d4894b007e3f8212fc0c7019e0054066838f1eee3b9c7ea80bf1b9e022402d857108863f9407284450892113c228844d1fc63f7c1d3942d1b6a188c7a1825f1fd611fc155843d1bba1d8440a88630cd2199c0d68724887b02fc6e7807f028a39a421e8ec684bf111400a8fe508923f8c2268fdf074e50b431180c7019e03341c78f771dce3f5405f83ad1fa60a94138825f0f82476c9408de2887b032c917438f817e373c01c807f1fce00542218fe50b5a1de43b5883303223d0c1c78fdf08be1114224843c88bf110c7f280e50196128c76384790bf10e3e05f8dcf00fe3f9c01c84430ef21dac4198fe50b5a00540658ae30bf502fe03f8fe7002a110c7f280e5019603ec0808e5b1eee16b405f8fdf089a06447638f430d56047c167cfe30a4e11e41c78e5e817f02fc7f08015019e349c1d2840f163902fe07d8e5b02023ddc03f8fe7002a3f9405f8fdf059e11142248fe3074e36d432742cf9fca04047bb807f1fce0054157882b0513205c07d8e5b02023ddc76380cb0512064429381f3823e3d0a05fc1011eee03ec72d8fe5089a4e94157407f802a01fc7f080bf1cb60b3c22f8fdf1fca11340818fd5088607cc7f58e1110561dbc37441f380c23f9423d844d09b63f7422180e509ae52342d281f30945136e0808f7702063f5404484431fca039415481a70ee9135e7f2844d0886149c26b8f430a8a42147f144d7820206447bb445f859e005469384190096135c92942cf817e396c7f2807f1fc2005422180cf01960334063845f1eee16e477382cf007e12947ef841709b63f8c06c85a30a4e4212252cfe501ca12940f9c82d22a228fa01fcfd51f2e07cc8c9803e89b70e9c20b9056859f031c0678015019a01fc7f080bf08be3ddc7738e5b1fca1114224844d1fc63f7c1d384db22c60b3c0f944db888a005405f8e5b1fca11247f1844d1fbe0e9c6da8f43285a150406380cf019a01fc7f0845f1eee3b9c7ea847b00c2349c26b84d90d963c8431881ab21763faa22fcdcf01663f9221ed6051fc50a260658e070bf502fe7f2801500fe3f8407d8dcf01fa3ddc059c4d9026a3c8203fc4d5002b3f940678d271fd201fc2d38fe7002a3f8420884db09a238ba00ac0cb019a033c7f28fe90b563ddc5ef8e5b0202373c01c81051faa169c7f3844301663f8c05f8445089a00547ef8feb074e0aac14491b11bc60b3e20b917e85133f942268fdf1faa0976136827504e23e5c7e98057233102fe0598fe3019603340678fe50b563ddc5ef8e5b011204046e7805b020a3f5423e8443017e09b413a82711f2e3f4c48d92d51fd6188c1558795208e15dc9108830817f032c06680cf1fca16ac7bb8bdf1cb604046e7847d08860394b66889281673f942d58f77020a3f5406580cd019e2f7c72d81011b9e11f4221839f01665a7c89140b39fca112422180e5019a09b413a82711f2e3f4c96a8623230901fe7f28fe908fa110c05f8fe100fe396c1448f77020204146e78fd5007202cc7f1844909ca441c1679298816704046e78039020a3f540598fe508fa110c072801509464a644158de30ede224c13682710d0900560828fd50202373c04480611fca11f422180e5019e032c222844d075a3f7c7e983a7054a10f431180150f8a45643e491630eee4e2c6ee81af1e420514ae38f42802b09c4152806104ba27a40fb80151f2e3a9ca298ae5035e06cc7a181171e410a2604480611fca110c61a82891b9e040c7ea82a9054a3f747e983330c9d0eb6222844d06420e9c7ef428983523f9423e844301ca033c0b3882d10a6128c2228449089a3f8c7ef88b12725059e03581cd08863f948a891631bba05143c48ec7021e28fc8eb8fde81673fac0598fd5020a3ddc03084431fca059c45b882d10520a24428866502350a2622191512cd9059e7bb80891fca110c61a40b3811201847f2847d0886039406582ab220a30d441688291eee458c43190b9020206cc7a18dcf1e42377408b845e80ff02fc7f080611fd2110c7f280ff01fa3f547bb80b31fc6023c03f8feb055630d203fcfe301fa3ddc07f8fd501f6373c0308fe51fd2110c32e807f02ce3f7a03fc47d007a2b8c2239299105601fc1288817054a1bb46f941679fc60e7c07e8f77035203fc7ea80611fca11f422180e502ce3f4ca29909c82cf01447f180ff01f63f940b3919b03e7373c6f181f31f2d059e1cf8fe508fa110c7f940b381fa3ddc0d480ff1faa01847f2847d0886039405987610ed6458c8968833213a059c25191051fa60e5c22283211fd502ce7f2847d0886039405984a882cf110c7f2847d07bd02ce07e8f7700c23f9423e8443105a20a48a88167292202ca0b3c0ff1faa03ec6e78fe5019e349c15482ab054a3f747f58fd30c6a059c21e8923072e4e1c14488990e5217b42bf416781fe3f541528fd305563fac07d8dcf02ce3f9205fcfe51fd2) (q (ReplayFast.packedGroup 6 0x3f940298fe908fa057c7f385a7007e000c0608f2102d606cc7a1857b036e149c0f6857d02c6214c6e791632c9105ae7f280c11e4202cc01f829b01ce423c7f087672c9210546e740c1800605440dc81ec80a705ac7bb914d000602cc0af83b702d63ddc0d38f211fca00fc6e796490ec21e0440280c100a505ae1db815f0166000c0b58f21034f01f4b31416b9fca057c7f385ad01ee02cc1fa80c502d63d0c08881c31ca20b3c0c7416b9fca0314059815f1fce16b407b83f502cf00fc14d878b106612aa0afc0b30a36049a073d091147d03160018445089a137c72d40b381ce536407381231fbe1494838816b1eee373c05980e702463f7c0628fe4816700f4077803f00ea1dac4198fe5016622dc7f4415385ea438c86c40e782463f7c7f380e71b9e101c98780c3155e08741dd8f96826b446c6e74123a92e46ba08ccddd2342396a073c0032235034e01f90cd026a423c7bb829b0af63d0a062c00307ee10147f080d31b9d02762958e5a80ff09d476e405385363d0a023c39f09023fcc6ee403f99da3b1a00ac123009a064472d400f8892128a001c0cb008e003c72d80fb007e003c72d80fb1b9e03fc7ea80031fd2011c7bb8fe50886014c00a8fd280a7016c04682a5186900560078e5b01f6373c02d80ff1faa000c7f480471eee06a47f285ab08fa005436386c30d9203946939681065e3d0c7ee808b06d257ea007cec7008e3ddc00780cb032207ca023cec7001e000c7f480150af63d0c0d7804700a608141144053819603340678bdf1cb602240808dcf007204147ea8fe500063fa423e844301ca378c7cb8d8701ce09d43b182ab054a1dbc7f58fd3224602741d68fe2808f04147ea80cb019a033c5ef8e5b0202373c2218fe500a601546f18f971fbe361c13a9193241d003e00180150d923f940078f430a961c5438c856b008e396c0c88f771d8e04040828fd500fe014c02a8de31f2e0a847ef8275089a29b203fc0151d8e044c0954047802a3b1c08991a0801f3f940018fe908fa005406583311fba0cd40da8fd3001e396c07d80ff01fa373c7ea8f771c2616ac1b487ab171600fe0a28502801f00541988fdd066a0acc7e980031fd206d47f2847d01ca003c7ea810502063ddc6e785ab00b60314b7081671fc1003e00a83351fa602341988fdd0566000c7f481b51fca03941668271007e373c0808f770b56003c1b481db1d8e051402390a2807f3f940018fe908fa005436386c30d92110c0728d2700d6016c01c96ff1cf242346f18fe3089a2e547ef400f80063fa47f284430f59000e00a8fe500063f7c007803f1b9e59243b0876b225a1e044028833147e3f8426a84e91fce3c8414d8f43023a3b1c03f8f77018315ec29385451cbe3f8a03fc5ad15c639447f1403f801e000c7ef84431fca040c07d8101007e3f5472d8f771fc2022422684e91e4201740d287951d8e3fac023807f0ee21e1414d80bfa8663d0a03fc0150d863f94693920f032209b41388f4320823f4a007c00f02023ddc01f8fe109aa13a47f381491e4100fe0018fdf01f6396c7f2844d147e0a24405400f828a0054007811924d9003e0018fdf1fca373c0078fe1019e032c066878917be396c22684a4801f13542748e6880073f94001847f08f61b547f54003802a3f94001803f1fce135426c8fe11e4202fc0078dcf219a423c03f400f817e3f8422180e50206040420c8fd51eee069400782ab02be3faa05fc145002a3b1c08991d6807f13ec05f8dcf007e05347348f77223e3b1a05fc4fb002a1b0c36480c7009602fc27a83a520a502fe00a86c30d920464274958502a63b1a01fc4fb000600546e7803f017e3c8408c91af244902fe7f284fb007e3ddc05f878b1066464205fc07f002900fe00a8443019e032c0668bdf1cb637743b0912d0f0200fc790807f85360cc47a1403f802a1b1c2218fe5019e0464274926d1fc2078c47f89752b06391c1cb8fe3065e522c11f4003802a1b1c36186c908863f9406780cd018e349c7ee80031cb601fc7bb81011dce373c7ea82a9017e06b40d88f431e4213a47f087551bba1d8489688ff12ea0e5c7f18db5172a111401f40bf9b9e00e40448015088603944eb8de3040a442a03fcfdd088603940e681a700fe373c0818fd507160aa405f8fe709aa13647f08f21001e051492740bf80fe373c0818fd506d20aa40d380031cb6110c7f280cb0b5a02fc0a281491d8e48bc79040bf81121e9c4ae894d21ae234a03fc1a70006396c044801508863f94072805b007202cc7f387790ec2218c1598191066a3d0a001c4431fca039407d80ff01fa373c7ea8f7706d2069c0598fe700fe000c12f40b389aa02cc7f0407f8b5a05348b28778802b3f9400a825d1cb603047ef807f1a4e11fc23d84791fd63f847f184e109ce11849bd407f84ba396c03f8fe7017e373c07e8f77029a3f942d6927101823f7c12e8e5b01fa3ddc05f8dcf002a3f940638d2700763b1c7cb83271fd60e3c7f081351e4213ac2718b3c871f03042874327800a0024001807f1fce02fc6e7825d1cb603f47bb814d1fca16b407f8fd5002a110c1559105287a20b4790915109d20f7c7f0425f80b6474c19340c180fe3f9c05f8dcf04ba396c07e8f77029a3f942d680ff1faa00542218a190ece1dac3d58833220a3fac25f80c117160d9c1b48fdd0e56) (ReplayFast.packedGroup 6 0x265434f40f78686046438380f30ad61cdc3a180d101ee46a4084811b1baa481c05281110a86195c09c86e5122904e62b583432a361d0c39b88ed0e8a046438380f301a203dc05191a90212046c0a78dd5240e029408881f10cae0c6c11495a315ee1884235841b030250cc1418a2b146e297c9fa8a64826b2b4c310411f97b2075c636411b8ad603cc2ca411981e615ac39b874301a203dc1a191a90146098c2ca80e282230d0c95a86c9111612f2079c1090686195c2b58545085a044407981190e3503ce1a186bd027a57549d3833d1b12028c0794119885a042404b81190b32375208cc111086204242a280970ad60d0c32b8119215e00d4753887a82330d0c15091b7014a099401a4111821210c42168545012e0d0c32b802f003a0bf488e95d5067a36246ea80a329360a82084c56b0a9a151c90940f78cae50da079c3430cae0a74150955104ca3a9a073c2150dd9034e27e85c31c2d031618f80c1846a0002023d623008d02fe80c927d22aa160c79f40b38ada544a04ecac1013a2c840598b77018a0d1406095bf043a0bac32c80bf05320a84a8c861f00022fac02283171b7601c452840c5816618645bb8ac1018a48243f640c597722ddc04e8b211582310c17a821d18be0314ac78c45068e31240ef92dc818b310cadf87648183186405940bf95822ddcadf80bf14a20bd40608beb00e25032060c61f016502fe5bb95bf292602cc18b80008167030c623409d83f62b04326821b013a0b5c623409d96ee2b0410d864d209a1f94436861910ca310a03ec4091f5101766d68f33049e3cda029c6490df60bd4b1a8ac6807f0dbc55d823516e1005656491b316fd004e24b872b2b5d003e45991d30fad00060008ec68007023c23c844720bd000600080031e42043c0078fdf01663f9ca398dcf080e0172000c0031e42003c7ef80b31fce00042d2803f0ece210ca398dcf080e144405980031e4200040098fe109d2043ca4284570d45000e7f280031b9e00540888f43001e3f7c01f924d2c91000e00a80030002003c8a181631eee3f9407b8fdf018a014c0888f430b4a059a029c00f1fbe02cc7f384031fc900560078fdf01663f9c001801507ea101c09a4015825e014c7a1807d002a329c6e740159eee02cc035817f002901f60298f43007e000c14d908f0ece01748a58dce80bb00fc08c4053801e3f7c0298fe900ba049c0b18dcf1fca11f404e405d80a602cc2e0800080a7024c02e80131fc2003c7ef80030926070c728811f01c63f8c29382a3011e049c0298f77034a3f9423c80f72a6d014e0078fdf000216940b18fe515da373a009c0531cb601f40098f2080fb02cc09783db001e3f7c000803f09e2160c2c7811f1e86039c7f240539fca02cc7f3800f1fbe0fe400085a508f6031407693a50945003e7f280bf1fc202cc7f3803f000611ec1fe8053105a20a48b180c11fc6034c72d8ddd1b9e01f48a181631e423ddc0d2800e81a7118426f4053817e3f8402980b31fce0ff423d8055000216940698dcf01e6128c22283d681a702fc7f080b31fce000c8a1816309363dda029c0b31fce0ff423d8003074e516c7f180c1105a014c6e796a702c60f2c7bb92b302360aba029c0010b4a03cc029811b094503060598fe707fa5a7205fd1af007e000c084810f02223c847a181ab017e396c20691610f1620cc02996a71b9d014e7f2800309be02cc7f380010b4a03cc2048052817f043c79081111e8600fc05f83f5081e24ec6e740bf821e3c840888f43035604240598fe7007e4584847876703223ddc8498dcf1bba10247f240b38002145c093409d8002169401f813880a71114230843d0945011e27b84ee8027043c8d040019fca057c7f380531fbe015400085ad1eee41bc7908fe502be3f9c00085ad1eee03047f480531fbe02cc1fa803f00263f8420d8dcf01a64334293908f05363d0c2a28fe3210a011c222809c8013125c071400180a63f7c7f280b3001202fc790800108f610347f040bf80aa41ba000c0531fbe01540098fe1000206ac05f411b8892396a009c0531fbe1034059400182be3f9c7f280b307ea00fc000800f0ec2004c2948dce80274534004c0531fbe057c7f38fe501660fd401f80031eee0024207807d1fc23c8423d81a5001e20a424d400fa25a1e041ef801322c100267f28f7701ee03047f480531fbe01540af8fe701660fd401f8dcf0012396c08d8ddd02fe1dac0e388330d563f8c23c800e801303dc01f80030122442426f844508c23f8c0478479094620b44159163102e1de4b0480091f2e109c890828726863f544ca825f1fb903067f2847d02be3f9c2d3857100a63f7c02a80b301823ddc8378f21035a069c0b58dce834f0fd40d341ad836600fc3c08851053615f47a185270af5069e079847d0b4e472a060c15f0ae2014c7ef80b30182387a0b5c40f09e1046ea91864e81833f940af8fe70b4e02cc1fa800300fa373c45b81a901ee00fc416882f0b22458c3d58ddd00f258245c58e5b05a23e5c8908fd480a7057c7f38fe501660fd401f800300a63fa42d3847d01823ddc08d8f2100fa373c09cd6490ed620cc06288b8823706a407b847d0b4e00fc0d3811b0afa149c09c8f4305361e2c419816a827300fc08880c5031e128c0e0882d23aa3f743c2834d0271069e07b8855105e05ae06284a28183))) (q (ReplayFast.packedGroup 6 0x3645528ab1044a04c4108890111fa085453f826d045a2a4418b80d704262502116d52b21ba3a3c4f681532a7a06cc24582b50459084e108873d0d9a0f6448183190c8a081c556413181b22ac4552871d14fe04c41a381e9152208ec1124131842a0bd418187e710c21f7c3f590450db20844480821313f60e84093830f0622366413081311b0a183430c8aa9007a2aac44785751b1e08e4b7f42138422084c4948a9084271594108873d21ba3a3c71d865d059a190c34f4211955e036455890fb113e035c41a8aa4841f00ec4998b8e84170bec5fc41f9a936063a0fad25d1719071e11a81c683e70e8448641c784760b1c00041b986860a320dacd810e6e19c48d58dd511d106be7eb8dbc835b1a04a2f41ab9dde1bd478741a7843a0b4c3a5825683230efc325821d282a1e420c3c62b0b0e3e6a0bfc50d15e505ae10e8a088273013490241378e764f2209ac56d10b1046624f845b26a240da07bc2c926d503ce52d8c3f0a0a2fea01fc03f0001034634b85ba81430d649e340538b7a16dc014404d80a60132005c56b0016195c2354053801642da026c0f3001615ac32b80530142201c02687430e6e014c010801f0e7a1d140a794bf01e61c340fd8059123a1fec179954d0ea6430447582fe81430284aa84053801601340c3804d0e861cdc3a2870d026d002e005856b2546014c079804d0cae1d0c2b5800b100e033ca1b80510e1a46a40fd83b70e6e03443a2873d0e0e05ac9019053217e44740c68269209e053c03494bf2a9a5932029c0f3009a195c2b5800b100e1cdc3a295828017013434a800b07b61d0c07987370e8a1cf43868707086a10c409b801f079a188402c891d2cb61fec36186c70c2e58b4889400b809a1d0c0fd83b701e61d1439e869d0d2a03dc02b83cd0c42002c0a78053063623ac68d811905a63e8a07bc0f70ea201642b592a301ef03dc026869d01e61d0c2b5873701a21d1439e870d0cae04d48d48807019e480c0c6816b006a082c09c416b809a1cdc3a1856b0e1a03cc3a281350cae201c06686950e7a00cc1d283cb075618847108b32827315ac3868707026a46a440380cf2406063425a81fb01a2414c01a85d51e9204e485f8fa50406374c0a78069153e2b8453c8add04222a3209cc56b2b06201a07bc04d01e61d0c2b5873701a21d1438686570f5e11c421a80f700b104de02c81358ad6034407bc599086a10c448e90531385013607982250099014e0a78a8d15ba014c53c404d81ee04e409a843100b22474026810900b2596c32b81370c65059e10e821f14cd013607b8139026a01642cb80f301ee04e4026856b0cae04d402c8431123a04249ff9145165e2c6437c8571175a057c2b093cf22f60874a9d8a66809b01342b5865701ee04e409a80590862247408493ff085a03cc0b395510322391c19f8b9905fa0154025816b02fe0c6c75a417f8c32165c34791450c6d05ae34b8e4702fe041c0b54191acfe195c34f856b01ee04e409a80590862247408493ff01e60644ac18dcc8323195c2b5804d2aa203dc09c813500b210c448e810927fe10840798167067e2e641e6805505e6195c2b595510d3e4a7c16685711d6a55441db86570636186437a968f17e6321458681a70bd606ac43793d1107646545ac416b89d249b491f8e292641013607b8139026a016407984610f5e01342c184d909d207ec119841f01ae2c34aa7404d81e6195c07b81390f5e04d40b5856b00b210c448e810927fe013407f8dcd24f20cfc1798191002219d49ea8177195628a20c8c431123a06420d5d5e70b3a2e9a0d3cb1118c6303a026c0f30cae03dc09c87af026a05ac2b580590862247408493ff02ce1a7c7238b99014201340bf8191a28a07c20bfc0110cea378c9ea817713ed05ae07b8139026a166402c413581e604d40b3c6570ad6496a0afcbad03ae2cba09ac56b2072195c2b5847101e603dc09c880701fe1a7c09a860302be15241098c0282bf195c2b5847108d6014407b80f30272201c07f869f026a180c0fa818d0bfe186c2f680b501fa03943d7854302be1c6c0b3812b19a633140b58d231a56321c13783ff2ded05ae12581f9054e08f43d987db05c20b7467d8c891a7234ec0e788be82cf34646418d091a26278c682415f8e260cac7ec41398cae15ac21a92550e620e8c1d7926b0c7a13240c586c505b215240508ca2826b195c2388807023703fcaf1411997aa110413941098e261af419e40f781ee10d402c85990cae04241a0871301ee10d402c965b01e610c42168957012a09ac00f802f041e046439394c6823304ac07186570ad61a7c77380ff2aa20edc1ea861b258a187c0fd814f06363324aa683ee821303dc21a856b021252242b5865701ee10d407981090e360164216951b0842451435e95d50672362408c88a31385046632e91ef0c3607ec35e87fb003e00bc0958339068e04444568c051eca17743268b42822323ac65e41098a8a016207bc6570ad603dc38d832d240103de32b94370d764ad40c680f30ad6152436680950cae201c23580cd019e03fc05080f71af209a409a803481ef195c34f826b00660f5430d859723dd03ce32b856b0686042407991a901ee1c6c09e811105420a6405180190d3d044607986570ad60d0c07b871b021204441439436822304f435e834321ea195c14e910f0146) (q (ReplayFast.packedGroup 6 0x2be017803125720dbc1bf837713e1018e00e80212b3a050a02ac055075a1d049eb86cd06ce018c4e78379070625f41b7838b049e36946c58309036202bc02793890c0e467413682930dde36542b681ff05462d745ac8f7d16b502be4878da11b3a001c225846d1b46100c5ab406380aa243c1d693d7062e018c1c1836f042a0c143f387a3022a073404c804f2712181c0cf855318ad018e9eb8317075a072c02a890f0e821b7c3668367068204b40168031004212dc1f683b1252213cc17983010fce1e8c1ef80990832018c6f2819d033e068c06a8391015e0d5c2d280e503b637843d4824f0f0a0a6c6c540d586820ddc06a40af86820e4409b8f2a80c7018c2a792b50e2a02a40578227023510660c181c3033a063c46481fa87bf4f5c18b81cb0e820a1419881c313164f1a142ce93234a3a62096d3d7062e1b7c02a834103960fccad68dff01be13cc8549043067a0ce41bb836f1bc246741278d8c822b327c2368a2081ab03fc19c96931bfe0a148b840558dbe4f5c18b8f49074a035406780df09260154a4b814309e642a48218ef106de0dfc1c18ea521d211a409640559afa015408a43ad8dbe4f5c18b86cd075a11041d2841907be475a20cd3d7062e57bc6c98ed11d9e102420c4441a7ae0c5caf781271b263b4476584010833072c0a6814b1d3a39cca4b9210875b4f5c18b844108320eb40e5812727ae364c768814d02963a7473983832422526c1b74419ad4a4e749b083a11d8a001c20c82751d61110622083b9810a020c06783b88883243c6eb81cb088256b40938ec91b263b447678ecd1da6052c2d38e7315da57242968e8c888300c4a2d8d931da205340a58e9d242239ca21ec1d3104110c62b1821d085b192c1e28454885712d424695c288370bd436d87eb10e64d2c18985f7095a04bc87f44199d9e001c7658cb71d91103e20384091f810fbea3282f687bf043c784959487a30a840248982879b0e8c06043cba936461a1deceb91d82100c75f43af868a5a321d6ce351ba2101c2008fec87571d0436688130cb2393c17583a980a61a7a1d1c2c7293a0e321cdc99507210e3e83f80e30e5e0af434f438b9b2e26447f8436f9cee463c128824f1d610d6654e81d715a90a361468a8680ff094403f434d935a3b9218ac31524810cd66fc8db7080e3e32196cd371e9237e2195c6f50b1a00a48dc432788ce4352185c4ed14610bfe37a8de284470f0411142e58fd24d7a170c5cd0b110b5eb1980d285a30ef40e542cf8b9a1e4410e9326804b0b3c01286510396195c50883bf044a1854168846325360f3c4c08fbe85a30b3c0e58615044a0b4428a894717e500960e582cf05a21b3430c8a17044a185436f80250a2a28744a386f90dae26745f98a17121e3d0494d8f4907e628546ef92911ad6284c17984af0f1d0b462b68569149228445098a1504be20e443690370c32285a167c0d30396087416783cf1492049c7748eb90dea0e8477f8d9d08123bf2167c6cd0ada1cfc42c42c9843a0c141f283d10fcd072e16886cd0396283c32682cf145e087c1648a430ca2035caa7855327fd0b460618a44859f0b3c1688a4501ae072c50786190c9a29042e680d31136553c0c9c1930735072e16782d1148a1cf436680d90592290c32880d7060e4bac52085530b9a072c51c864b1d0d072e52382c914860c1c52086d701ae013451d8a3d0396287a168c2cf221a287a164c2d105920364523865f05ad0b4616882c90e7a1b341ec855301b2291c1708a2f0c8a035c44388c12a16287a170c2d105d60d1432c82c901a6287c4c782d78c322902168ca0f01ae1ccc51d42cf843a034a164ca4501a60b2406c8a46859319142e7821d12c90abe434821d0fc10a8e28585050139055e6f180d39272055c069862913fe27f432586190a4228120abca0901a6386c4fe40d382ae1c3438380d3141227fc996835109fd055e0ab80d314124c0c4fa89ff024e4cb4b5f813509fd034e36680d3140615b439f88590546282c37c82ae8547034c7a68a0281a7034c0ab8a0b13f24fd44fb40d382ae27e430f813101a627fa0abc0c314121d041518a0b02ae27d41a286ef13ee28044ff82c90c8a1a3450342c98dfa41d2159c61f0261055e0618a090546282c36e86cd04da0d6c3e68341259a19fc026841302ae3862151c6f905460abe4fa864d0e0a1fa44e989f685471be40618a090dde28041518a070c8a173c3a989f7111a12bc4ff42a3818628241a288cf040e40f2069c3c104e6281c46b867114023abc257857101a50a5e37e8940851b075c53e4289a06a4362143c4fd0ac239ac1de92ae827304e466e400d81aa0032141c5d30b0909c62b184ca84df2ca494242638a165342109c7470425098649680d88227044ca42425f8aae4c2a117c22f22b909763a3829684af195c215423f85960b9211ec565258508b632b89b68427032c7ab41e98ac209d413b8f6883ab1584629413181b22ac40988a9111fa240406b8a7f03d22a9486c953d02a61f7c87981cf03aa41143fe888f2a160dac24582b50e664152098c211125204c4554821114fe43643ef87e510da035c30c8aab0b9a4d2c109822d06161792116c2110e821b341a286591c6e2a9c2578aa484271934322864b14d62ab423b8aa2826329fc4fd80d9156204c42b08487013227943688a6a8263) (ReplayFast.packedGroup 6 0x22c1d689df2596075c3cf89bd218220dc3458e62875b021c1a181970d9a15a41d688590156159c4d34287830e250c2b080ab032e1cd4366818d25d615ac4978937127a0a1c30f8934873b208c9564087810e06340cb86cd073a0d0c39e861d12a6256437c837f81160224325881e810f021c1ce81970ac24b2c3cd87a5208a0dfc1dc86f924a10ee632a86cd04ce1cf41ec830705161b5c1dc86c725ee4b7429f8347267218f21dcd2db0cba542c49b4087873a195437c8197010e0d0c2a383ad1336192c2b3808f011222544118459078a02721d6c5692a250e761ce837f06861be40cb83ad133e159cb46856913aa4b2c3d29250875b0d0c37c81970d9a0eb41e1864707710f0e7b3899a8773065c04580892d1a15a440f809c875b4c1444287a525950e761bf86f9031a022c044896712a6191c40f895886ff0d0c0cb856b2a35065e0c6896b06fe2764965879b21960e740cb89c8873b06344b5837f13b24b2c02689a30f461584047808d0c5a192c4f588b50df2235c4f9437f93720e744e4818713e61be41bf439d811602240cb884f0f4a38244dc41978116023c95f89b8831b065c0c6836f8a2a005a0eac08b06dd06360c689eb260a220c0ea89b884fb0224046827c831b06344958089011a26e40ea87d3185506360cb8747011202341a286551372099c1ce8e37021232940c691a119850e76045808f01122724168d2bf109e1e9470441d5811602243d18e08832f023c045819705a207544e489b907034afc42787a506df022470441d592520dbc1c088dd07021554047808b03aa14d47a785710dbe4b344de41d58116213c3d281d48703005c27d8e4486df24a404488e1090e24fa168c19713b226fc00b84fb1c8a02720cbc381032e0dbc0cb85610156209c2b582d112522372168c561002e13ec04580891c121e7c41b84cd0a3224a416888d8832f005c27d808b01120e740fd83ad03a64d8c0cb43ad8116022429e8942873b0274044848712790e2ea5c861905150e0609289f30df226e41bfc08b0112207c026864b13450dbe49488e486af412c55d8317176a531458d434d8a4a35fc6ab43358cae1a7a131c26310be40da18bcbb503ae30b2171c3a50a3d011e13386550dc60d0c6f58adf0c760d8c7239287008e2c2216dc915053108161028df908060cd2159c6e306861ceca52835b0b2e16842cf933b12920b8c2ae81e3026d08161028db2854742fc700833a8527467c150428591ae1a9201fc31b007e01a211bc4b11bea101452542059bf2102419a41ff953e075c56b41e18076172a0edca9f15c2398456b41b1979e400a0cfc24d1f8105261fe8e988237331c38d4009837a002205fc20504061a2485740af8b520faa053cbad03a6185202ad2d713a5005e02a93d7062e052409380a70c3202bc5618a8321b21f943ef886d002e29bc32687b6802f4f5c5418ac30b9a242448286df062e034c1b3826d06861bbc32d8abf0dfa4d2c20d839d096608dc11c861f02620f0c175801701661f7415182db1dc902be053861f078204c2053d3d7062e052409380d3014e3bfc0578505056502bea0b8a6f0686196c05982a30565029e9eb831702921b7c36683b70c3202bcae480bf0236029c5618a8321b21734a0b87e514de21b462b85e708ce38ca053c31701a6029c0cf411bab9212d49bf93e11e7e3d2493690bd0235067e542941705ea29c48a383430cb614040598aca814f5724257823d282e32740538a6704ce2a2a057c61927ae0c5c36f8b2901a6052409389cf06f20e0405783a5081a0fccad68457212d02be05784f50d920ce20a4c1490c3e4f5c18b812720322a0c55983cf0c1e192c66793b0833b4c94a024149a7ae0c5c06981270c3e04c41e7860f1035050e9c886af04e1015630c8054822b0f3c1ea805112bd03767e48fc307ee3f3a06ac3c1059102beae4889109e1015630f8054814f0d0419e87010675018e25a904280ab01541248e89058e41ea02ac6df27ae0c5c1d68055024e018c05780dd025a0354027912127ae0c5c36f81270d9a1b2425c8e81022a0e041a280a70196178c0a189cf039504569eb83170e820454908916b072104569eb8317024e1b3427885e30396273c07e811481bb02bc9eb83170dbe049c031836f06fe0ddc06e95850d9205242788543067105261b793d706ee0dfc18b95c90671037607f801d05d6029a057d3d7062e1b7c0938063234602bc1bf838306ee03740a4802f003a27c43e34149ab0a052425a8ea529e6479a0a4d585096a410c752411b89724eba06ec2eb044902be9eb83170dbe049c03186cd06de02bc096814902360374278411ba7ae1b7c18b812723464f5c0968317044a526c1a1829d1e2e49b482b83330235052636f93d7062e1b3408a81e0825b1964112411b939e0a140e541158702417206ec6df0e824f5c18b80d5097248448b58391068a089206ad49b2b0902be093836f019602bca4d8142815f0dbc00384f50d923a0405785e3039502be1c5824f1b3a367c6d283c91b45018eb5295ef273a021404183a10196040400e9585028612d482180630f3a072a031c34d04963a6c76081491ce101569eb8317024e0ee402a93d700c602bc01883ee815f4f5c18b921122d63c5a031c31700c657244878741015e050c908916b01ba037c1f983b106824f1c70c86971da9))))) (q (q (q (ReplayFast.packedGroup 6 0x1c740cd8bc5165a087c1128acd034e0b4c03e912a8563193410f955e84fb0e1c4c9420d8dba0832055c6dd0156083600b86f50c2502ae10680ab0dba0ac413e82bf0ce237bc0e48eae857f083415f86cd05820d0c19342d19f0e1bd469b42c18e3a083405581fb056209f4506819b05820f0416882c915950b4638e819b078213f416881d705922a5a168cf850dea3e3a160c1fb05ad0afe38e820d01560ac413e82bf141a037c0cd82c103f60b4474983c105af30f48c68abe85a3196478a847485831c7410680ab056209f415f8a0d019618640cd83f50e6a40bca4b91af2d4e229a15fc1c103865482158c091012e41a44e090f5138e1c642b08969254109f638e820d03360fd46c0827c85471bd4489427d8156375413e82b111d20a8a158c6590e6a1b74066838e85473754071868701460afc15d80490d2509f66ea86590c6e2f7c47482bb05420be482b847481571b74afc8b530f9623cc055931b141a45d4071420d84fa0a8c195820c854709f4145c23107550a1e02283d084fb0d0c2b7968c841b419c38e851d0a2a083212bc32910ca095c1df8c2084af39344328c5a84631bd400b420d831a1b7410681fb09f61cd4118809d149e2dd45db88df21e61e4455f423183360f040fd818d0dba083427d84cd044620f410e87e921b22a12106c0170f05076628290ee83ab141411141cb8fbe1bfc20d419b831a030c06c81cb0c3e186c95d820d0335072e0c680c301b2187c6308acf015a23148c641c798b240fc5e441b18136537a0cdc069159e0c6c0608b86815b46e4289858d0159065e11a9209043a1d6a0c6c18d1881065631a846c831b063459b8ad10c3e03545fe418d98822cdc632831d05821a8437586ff106a227a0b5c29321f904660ec809c8177335463e814b196902e60c7801d054502c604481fb0162298c37d86450e0a1fa40b58304811305ac0448a4d0162298c64d8a56811315b405c8089146e1d1c08c8859024e02ea08cc0b114c6286c45283050fca21b416b40bb82d632f205cc0b114c6191410a86fb1282295a058c0b9143602ec52680b114be157c0448a372576299451586f9070a0e4a062c64b0abe046205dc0b1011228dc06980b914364aec0269247145607ec32682308173034c0448a37060e01a4515831f038d02c60b58089146e02c42b6865108ee182c11280b7863e342a058c651011228dc3a28a2b016201a48ff80c501a502c65158a4d0c36034c0c881ca81571964051936c811302dc53186450162296c37e855b0ea620dc04480ab1499022604480b114b61bf405b8a630c8a156c3a9883706ce095c27d90f914ad022e38287a50172553a044c367016e298c32280b114b61bf42ad87051006022c0d88373055202242228a5f0f4a295c4a080b9a9be087481540b794ae02c452d86fd095e1ccc50d830700d21734aba8a2a816302c4532818706ce023e191808e8163013452686f90c96159c3a9883701572c1c52b408f824e07bc0d88ea0811b4b74133834723b21b3a045ca3703620db2044ca4d14c6295c0b58c9a810f0ac412d40478186065c043818d11f2011c48c80890c320a2c13e950f293d0226043818d008e193448c4087810e011c0cb80b1017602dc05c8089122e1864478828b0f22087411a86db0b9a1f9443687bd10ee42b412a85f707f64732044c087008e022c04481d1032a1e7c86094a30609021e044808d0f9d011e168804703f602ac0cb8735010e1b340c683430e3615bc047808b011238241c0879f273e24fa047c09d12b224f4965879f2182545410a91e2808f065c16880470aa61cd436683d8808f065c1688735010e0634045808f011a066c3cf87a10f36430444090cb03aa4afc29a85370ae21abc757865d0a2a3d34023862f1369075604390d9127d066e043808b011207540cd8e09135107560c6808b01120a1a0cdc08b01120dfc0cd81d503a223721bfc1970a46022c0478089033607341bf95690a690dfe42490c103aa24243c8893c85a3021c045808f01120dfc4e682d113790dfe1d6808706fe02744df83818116023c1c0437f8716021ca55839d0686021c32a8197016626641bf89a8873b0e2c04394ab07720e742ad808b011e0224325837f24a222bc45a87a5219620940cd853508b207340e88571077e23742e38976873b022c04780890792192c95f83c5073a212a1dcc3c3109e1e941a1808b011238241dc43c38116023c95f8343077319540cb80b3132d0e2e0cb873f010e52ac047808d0716220c42683c30772156c31643c9831a25621dcc087032e1b34047808d0c5a154c2b3885913310e2e0cb808707720e2c1e1c08b011e271495f89b48717023c046838a8773065c047808d109a0e2c04381970d9a27142ad88b50686192c1a8899e875b0634043808b011e02241d689cd12da075c3fb84af13790eb6043808b011e0eb4965879b21963d3c9fa893e875b021c0c6808b011e02244ad8f4f109e1e94143ce0912b1021e0c6808b01120a1c04389591c463822043c3ad0ac202ac0cb80870e6a0a1c366818d0116023c96581d70f3e1e8c86088012a2a0dcc1b68215059a0d1ca90834325d60a8429d85391ea23cc21d6c087030e0a1c045808921b21f9c3d18e090139021e1438087032e06344b683b913be1cfc1d643b99c464b2a143c1970e7a021c143818d12da) (q (ReplayFast.packedGroup 6 0x2fdc2bc90f90216210428840d981660e5406c8c0a81af084430c80b316be035c5d280d918162ffc0c28130829f221c38288c1029d061617a8349043a0fb206bc0b316be02cc5f681fb0422005c27d80d70e6653bc5858be105121bbc5fb40b3830a0b841438211002e02cc1a386f5047502ce059828704fe0b840cc813101ae1d5c36082ff1182084417587411e1a197419a42ff81ae0f1a143c131033202cc2f6828705ea0bfc3f688752b1e579c40e42ffa4120a1e059827f231a2d8212dc5ed0799066606c80b3181e061613f80d70c8a0612059c131016603645b286db05c21e443f287df10ee1fac40e8a7b21a5061644a886d215604c2059c21103320b840599525024b49fc10340b3842204c40c280b3042a1cf4170826d03321b3406b92eb0686099c092864b173a01342b6949b174202fc0379485174608a45fc88350922013c16687bb205a001a092c2110e7a066436682e125d6061410a886510d604920c2c13105c203642f68287030a096a143c0b305c209fc2f680d7030a3cec5ce41858422066400b9525068a0bac6ed828704920bfa059c131030a0e8c059418586860b82059c13104221cf436b827f0332084436680d712621d5c3258b57016618745ae8b5916b6075c41a85730ffa217446085b11cea0dcc390818507390e8e11a815285c3084413f80d705c2122213fc27f0aa60844366873d07b225e40268b048327064c44d427f8262527c43887d51006154c0cc8211104e159c13f855b173a01345d043958c3208420ccc44d07460e5435387170e2a0844a8d865117ce03645888c0f0262173c0cc43a3872a0e8c1d7865717390ebe1d1871504221c5ca8d865117c60ebc32f8910875f0e8c38a82110e2e546c2268b03043e43745ab43a3874604c432180d70ead0e8e222898c872b084430c8211002e04c438a83af044a1bd438b870907461a6c9548394889b1c5c10887152d19110e00b851503f50f1e41a8bee8423030c10843078aca44a2108cbf104222fec09883c716c60bd406b84af1c4e01a418390651819084610883c7961e035c3998bf084230844606804d17ca2fc41e388cd2cf60ace43794c910e108460268be50c960c1c03480d70ace225443690ab042105e689395cb1e8e574c0bc40478862110c02380d90566005c27d83c10c1a085433e8652856703641e080c318d23bcc56e821d0c19011e218844d0566011a226c0c30c3e31a41fa844303f602c43a48add0e3a0874138830518661f9c3d1883b18a643e40c18e3f0335110e21880c318a2005c28c809d0886295406c8ac516f61e44a7f843c8887030c4948c50886310c45bd80c318a22b141d68619189510c60fd84430862187c06c83c10592113427e8ad4889b0f0432594b1228e085417a917b23c62dba221c4310dfe030c6348bd5172e075c39b90d9106a1f7c3fe836d068e1fcc3da806918c217346004431818610c46348bd503ae2e5c17a96351cc64254977859703062dca220c21d28e21d5a218c7350d9a07ec21887e50fd2430443687050b6a1bf435483c50156179410e8653120e2ae2218d0d9060a0874545441985f644da1fdce270dfe0b3a106c73b06b61ed410681e30dc60d6cb4b83410e764b3439789490011083610686e3063e184a1f7c6fd0a650d761ad925f0ce2011a08ad0570229084e312835d06b617f4b4b82130b250fb60eb87e287d71ed4937833122050f26026813900b24e1c3718cb083ff0f240ff43df85da59421e4c06903ea08d40eb8b548787142427e8c3e877336a46cd871f1b4d0d3e02289e485bf0b14756889c832f0cccb48414faa163924245834905ea200c3f4875d06d60db4a8a90b301ea06a41c5406f952a2d2c0378bbf07724b445dd406f829e2a541dc83c317762d2c11a821d0db609b42e68955075a065c9048bc100de1eec3f6887504a6434ca7d82ab069e198c16f43c395f6087c1dc8bbb098e2a521dcc0c30c322efa1d6c5cd0db648243f6887521a65334a7d414f8c3e2e7a01fc14f007d049606b8792817302e409281fb013a2efc0eb83ad18a23d741b687fd11ae30fc37e8c1e875b02e45df8125013a075c26187fd178d04964dd8c51238e2df205cd2bb04da011e39d86e3068252944d7835b024a25242d0818f200e02e2007c047001d08ae023822a8757011c8e9410b808e042a09fc047027d0e7602387948717011ca084387808e50f21c2c04721d50e06023941c86ff011c9c54329808e2742193c0470efd0c56023905485bf011c16f42d7808e22ea0bbd3d502ee02c2138c3c5043a192c21886b10d6617a4a7e8270857f40d41814257977613f45e540c18dbe12dc27a40ab8156089430c87d101822b3405580c114e217341588a848183030438e820d0156574c89395cb03361cd436e8257057e1a6c1c78103035d0afe39a86dd0d361bd41c7810317e5095e06080ab041a572c38e819b04ae0fd439a902f07e600cc0108819057e1bd47208f9f045e371a15fd06709aa242a12bc0c1041a02ac38e819b07ea1cd436e86190d2e1a6c11295d32b96449c1c780ff02062f5c81783f3121e0ec423686392b0e095a060c0ab0fa20afc060864d2b0e2192060c71d015629c43e88225057e17340cd861911522bac90480c10db6065c11a88750dea17dc2008f9e85831cd436e86cd06290afe30c820d0156) (ReplayFast.packedGroup 6 0xa6406188eb1a32453c688405b8262002cb3283f500b608941368005006e01cc00583f5026235246998d46806f002c1fa813101ad0016387871108d604c43898037000a00f43498d431aca34a46b18ce3199a14ac23c82a702960e1c67f407f80160fd4098807f01af350c8d68d2880ff04c4b32800b07ea0a24039d1ad1a5a34cc697405b8262002cb3283f50d9a010c0138073051201fc699805b1a5e0534751921d1aa901fe00583f5004e01dc3b487dd0ec244c43c08ce71a2e34b40a5829b23a251d467a8d3b06663572039c00b07ea04c4b328043004e01dc3b091311a8631e46b28d291a22358c6718479054e46b4a3a814b05ae239c039405b80160fd40989665004e01dc3b588330ec244c436682891a6634bc68c8ce9054e46b4a3a820f029601cc13692e311d5003e27480788017016c00580b3001e10042048d6e80b7002c059800f02621c1c387869f016a595a007c00b016604c4383870f0d3e32541fe8403192202d4647400b8016325c02d8c910166003c64783f71929003e0058c9700f2003c26c8c7e801f035c1e7800b00fe003c92581310e0e009c301833480ff17b40988c8b00f21c1c387805120ee1a7c64a83d51926125c33d8603021e11e417c8c8719060e2c0d081a517be3202007c3cf088a002c9258c7b0262322c389870f19060a8481582a7054a0aac6438c89193219bc7d2400b8016003c02d8d67074a1e5c66a405b89aa01e2007c00b0166101403c84d51af5002e059800b00b602cc1e782e0801702cc005800f00b71014b67400f85c202ca005c00b1ae204c46a280f10e1e1c441bd80790e0e1b3434f8d6f001e149426c814519ca016c2388d6d00a211e41ea803323ea34ac12794390702356c0d2899501fa3402007c00f1ada016e1d3879719a1003e03c85b91a0216946b781310e1e35140789497088a016c2b8842108f241e43dc882d105620a41cb8785102e0eac2128d5b0a4e07240c784d9235e33cc67289e10535002e387871106f602cc03c81310e0e0ffc6bd800b0b720cd4681807f0f7235d4019839709020be468c800f028e1364674400f9a0604c46a49665088a016c03c82510e9a003c3b087691abe20143ee89950596109c16e86870c4609ac69e407f874e1e5c669400b81660ffc6bd844500f204c4366852509b205146a48ce9001635d41d3907720ae32bc03f8d18801702cc1ff81311a921c1c387869f028a108424080d70c06002c69781a10701002e03c84970cee002c2d1407381e201ca03cc13f191a04fc0c08c7f00f2325c3668161063d04fe0c0807902621c1c387869f0d6e1b3435d805b2cca0bfc0a0819904220fd41ff840506460f3ca4b80b5088a13bc6b98d450a4a45ac23e85a51ab604fc25342118d9a02cc1088411063e355a108c0b302621adc35d84ef082e0b9c6a88d4f1a820e6401e85cb04a2093c68591f700010666366831f1aa9050609887070e1e1a7c0c082ff00f205046bd851b09ba0584108414182621c1c387869f03020bfc455814100f21adc35d81990166146c277931d05de45040f19114833304c4383870f0d3e060417f80790d6e1aec2028323016a13bc0b081988647359c26e82e085ff1adc35d8ce909f2510c05980b5080a338a177c15519a904fe41482a9027d0b866b08d6507fe323a144c1311a92322c05e8d46830304bc09887070e1e1a7c35b86cd0d7613e4a2186010c410546098917c80f31adc35d84fb00f204bc279410f8262054203cc131021e01e40a8d66501f2322a087cce919a6043c0c091d702a106060aa8d5482a304c438887130d9a1c3c8c394e31aaa3464aa882a10646134c475407980f231fcb688c7d024e04c40aa8151222901e603c840901660a242d382e1105a20bc8b187ab05de0514b24818105fe0d5c0b2815519b10d5e65c815919690bfe0d48b8a83031c4438987070e1e338408d8d4f02a20602177c409016613ec09886b70d7613cc27782e71a82331cb25810f230e00f40c28d0a85cf1b3418f42898d9a33ac144831f1ab10a266ac815519ad01e6366836700f20c6c6ac407986ce1c1c38884fb0b7e1b342d3809d05c220b48b196d10512102404e81fb00f2592416442e18b4e11f425484a707ea102420184452c7d0a260a28507011d009e14480271906093c682402784a2009a144c131191634241268d2484230664059418584a2235205bc1311a1203c43668075028a02da021c185191e010c64141cf9c722a320c2c03d007634420b1c163198d04f60a28147196a0f2c66d4131830a073c2f686b90d9a04f417382ef044a22ac34b813106ee0e0c144950307e2038c108810b19f2346466d8d0f1a42341423f9132851306141bb86bd2a3241ea098c13d044a1b340984287849a000213fc10503e1084638986cd02820c7c84f41cf827a073c3668225063e04c20e7c6cd0c4204f40c2822511560b9ca4e87110d9a146c70e8697018601a44758d051a32348468e81f50be216b42d38d1319f2347c1f48ee6830b04f40c241999aaa0ffc6a841858d9a089418d81319a16042e06188ea81b307ec36686a311d631dc67b835681af1b3431040b38422035c1b7839501b202cc5d2810b06922d7a085c0b316be02cc5d28bed01b2261406b85a504221b9c36c90d9165654f43ef87e721e6073c822883b0ffa43c4870872306d6))) (q (ReplayFast.packedGroup 6 0x4cd400180050e1e1c4c00c8225009208a410190a702d24794013800e8033030c002803b0072000c0ba80188077003c061800500061adc35d84fb082a44d401cc00302621c4c366870f242a049c1508110801f000c09887130e1e00e490d800e80735974001400f800601140018005001e05a40ae8175018600e40988cbd198a09d400340398166000c35b86cd0d762c9c1e08ccd0096486427a400f8186001400181310e261b3438783a1273a0a840078110804f000c03d800502ba05d409887130e0e1b340bd88ab073500660b48cd4801f000c0b48126800b001400186b70d76105420e800f09ea41b4663400f8006107420a87110d6e1c4c383870f0d761dec08d4005800a000c38886cd0e1e02cc1a68d550032354405a8601001e353c4878d5709aa11ac0b88d59182a16ac67e40199aaa02cc00c83f71a9d006600187110e1e012c1e783d5074e0114238400580061c443838005083a00646a888f509aa008488b85c4803304c40018005083a02cc6a08d5501f21694388870f00c211ec1fb8d4f0cda41cc02583d5088a3a7c67e83a7094e11c44148fff07563532002cd5500061c4438385c921da355c2df8101092e006469a800f1aa20ff400280b30002186c07b400f800602d420a8d4f0017100c0594005800604040988d411aaa03e42d2847b07fa12a441881630fba48e48e88d0a800704c438887070e1e01e400580030c36003c0e480050a2655bc2c5869f083e0b2c0098d6904ba4a9c24c400582621c1c387869f00f2003c0e480050016186c38886bb092e1cac009948d240610e49f0805a801f1af4002871306710016002800f20ee01e42a2848f0386024c001800b02621adc383870f083e144c72988e92a520e3a007c079000a151424781310e221c4c387800f05420a4c17c949b08763a9caa8400f80f2001400186b70d76114c03c80050a8a108400583f50ae21b3427d85131ca61c74061819b001e14c4593400f8016144c002842100f215c42a283f51ca61c740cd86cd018613ec29880b8800b003c001800b07ea04c403980390076009c021966500ee1dac419807f04da00f405d83e3000a344a01ec073001600f401c800f0076009c02183f50262599403b876b106601fc03c81c30e0e1c3c34f82c5092e000c20f8bdf04da003c013800b00f2136428d80d3000a04f467c403b807a00e403c81c3044a467403c81310d721c1c387869f0032041c1138079001604c4383870f0d3e125c388919d08e6003c30d86cd23de083401f4039807a1c4438780b7001e009c1db803d04b204c4383870f0d3e197401c80c300e900e6098800b00e6003c013800307ea00e46a28d2b1a260a9c01d91b104da001201cc131001623a403c81c3007a1c1c387869f058a125c0399665082e1c4435c803917be01442e4804d064900e6007802700160fd405d83e3007200ec65040bb801e009c00583f50262351c6968d17195a0a9c01d827523610146098800b11d2188c03c81c3007a1c1c387869f0032105c007802700e60fd4388805112de0f5c2e48397180e149c05d8d7503c2345a05dc481025101ce01e80790386024c001800b07ea1ae43878c91192612041cf80730c4618e416c80e5192a46142228449088e31ec647805107ae3c5463e4073801e096409887110e0e1c3c03983b70d3e19740618075004e02de17c919d08e24a0203ac6cd10fe2b72039c6cd001e324c388870f191e01cc013846b192a030c2238aba80e7000c6488131191646741128c7b04da03ac955844b1712325201ec07900161ae430d86bd0e261c3c31f803700260cda01bc1310e0e1c3c34f400f80161c1c387861b23fd0016366810a8007002c09887130e0e1b3438780050c361a7c00191f70492320c14c810a8007001409887130e0e00f400183912da1000e002800b0822325c64a803d190216b438887070b9204c46458c87054e017c087870f0d3e186c01b8c8f07ea01e4009800f291a31fc85b83e7034a000c649938500b70c84084403d82621c1c387800b0d3e186c01b807909261c4435c81bd007a0b2c0098bdf2d360b64aa8805b1b06078c862822501b1016e00296c906f2323201ec00502621c4c38386cd2da20e34b69831e806f1034005400580160fd403c81310e0e1c3c34f96650c36104420683e7000a359c6a58d7b007a00dc68e8151030a02f43b48d770fba02dc16e8013210234fc3da82de806f04c46a5800b0c360fd4383870f044a080413691ad1a610016005840d000a00f402183bb199900160058131081a104430d96650e0e1c3c007805b0ec21e040028225293608041368037290a04c405d8cc519a63d146604005800a002c1f381310e0e1c3c34f865d0c3601e42b887130d9a01cc05b801321021ed416f8074816f04c4383870f0d3e197403c85710e261b34338863500eb0a644758c27163101ce002800f00f232f466d814b053658dc677405b80160fd40988075028a052c05d8cdf0796061405b400582621c1c387869f0cba002c20684110c36599400783f50e221c4c366846b01ae00148fb824900e6010c14c882d22c6030c47580b6800b04c4005966507ea016c4169163000a01d403b814501760f2c0134005800a010a06bc00b00f215c438886cd03f6426cb3983b480e7002c098840d0c361c1c387869f07ea1c4c36691f70492) (q (ReplayFast.packedGroup 6 0x2c9a0f0c0c3167107660618b00838f030c5a041bd81862d120d0c0c31719066e0618bd88333030c61b4193818631b20c6c0c3173506160618c548303030c579417b81862aea0b1c0c318e9036e0618a9e81ab030c563403d8186036c00e8c51095e011c63a803d02e20bd436c94bf21b208f43ef85df0d6900f6061803d02c631a201ec0c302e2011c06d80d5007a31d436c801d0ae6403491b4175818627720b1c0c301aa024c4ee80db007a05c417a804702c505c60618b9682d7030c6288047297e25020b1d4bf21b5036e061926718a203541a28047297e1d1432c80890ad630cc4ee94ba81ab030c6288047168252fc3994047818603545ea8add008e31a406d89dd124a553206dc0c301aa2f545cb82cf00d2084c06d40478b4a011a0a4c09b01660efc06240d581862e5c62890d90fce20ec06a8c69030e007487c825f09f6030c39c8187078a30cc01f8a2681ab0d9c2d2843081930114831816a80fb15cc03e407580ea2d22057c56d019101f63a8801c80bb06ec7858758807300e409e809d03f6035201cc4fb002e13f40378619027a08740fd822500722c8c1d68ae8807319341698f630f761ff401c894f00f900461128d8107ea1b7439a86990a3a18646548f491152243c1f982c1005a00c41d882f30cfe04c4071801d01ca1bf40b1805f029211b453b8dd91e2a063c10280ff1b5e00447d58de109d20874153824f015e3724241805c8293186409e81fb044a05240b8821d02ea13f4589908882eb2c54ac44171845e3f0c702824b2dca40120a4c3f5029208d423241638c3222a411293df115208940b181671f32100c7ce4163827a0eb412b8c11166a13f4591415782ae09ec7b441618cae1d1404441578e0609e4a6f879f0f464304400830503d20dca014c5b70b7a00a417b40938cb615b40494151847a12bc0a6d0f1003905261df90de828f405c808852d1ec1050e42381491d29037606e81431f820fe47e3414387fa100c7de414182d24d8209fc233083e02ca09ec5150656419a090c12102ad04d657885c88007000c1e4413180060faa094c00305b5046e0018b1c8223000c57a410f80060d52032c00300c904260018926820f000c94a40f980064a3a07bc00321a903ce00191e881e3000c8df40db8006036a06cc0031111035e00183508193000c30540bd8006190205dc0031b6102e60019252816f000c17440ab80060f62049c0032131022e00192908113000c38d407f80061b2a03dd54f2762059a03ccf751e5a14b47b840778ad6007203acae722922daa039c0f50629016e17a83490fc5014628580b28077000c1038db0804f192c37c922305ca4942012c00300a1007601280c3003a2b3c0558a8516da49f49d8401d804a030c10e801d004e01a4ac390aa804f009c30d80b2804f0074061922d01aa30fa00ec21d0076009400e80270a4602ac30c818d0df2016c5c1814f2a560a54800405b8156063437c8025059e46f43ab403b804a030c01d8bc9169a18645e282cf152d0096326802500b600ec5758afd015618640c68b2d074629c202dc0c30c9a2cc2012c0270e86030c013803f004a192c6124025804e00fc039802500b618643258b6907463082039c03b0c962eba02dc003004e00742918a850c962ad4028cf5306a10096055818c803b007406180270112034c01d8a330156063437c861f0c32009452c8fc50b9a064a021c3c101650076021801d03360324a348abe80870074059861f003a066c01d8bc916562e1a00ec145003a0fd401d80c3179203cc9168c3f03a24d143c68e6e803b05140938043004e1cfc1fa803b00a201c400e86190a0a01bc61d80ab246a069c4088b1f007e304a028c145024e010c013873f07ea2afc28283c104463bfc3e8803f079d00766d2939d01060214a7288bd1d320074065961a80871454013c0270156063437c80510fd2010c0fd87048087014487987fd0fbe1fac82280270156063402186450c9a192c02d82f506921b64724950b25fa42cc1b6836b280e122c0d982b501ea006418a83a30ccd016e0218b81170a2bac5b481d706da0dcc1a382cd0686099c96e8433042d014686c8305043a2a12021c03b00de00ec01396850c3e02cc06a8a96804f00ec0218bc3004e2f22021c04301863162021c0c3118a00ec02192ef18c219143a981c723d620dc1548c3f160e022a021c0c3118a30fc0288b310e661ab4021405193962e1c9fa81b5031900fe0018134807b000c2a98559118a196c305403b8076030c5c3922d187e0bd401f8c5900862cc401e80b303361be441a88750c360bdc56791c900d1010e326821f06061fa401e94b5033500f61e1803c807f00ec61f8b8705ea48b401f8b310c9a087c18195550fca0f0443680b310ca186c034403f80762e1c3a283450cb20bac86c87e50fce21b441d8143184a11dc19a92e118c100ee00b85151252187c059801709f600ec5c0803f013900ee0fd80430c3e02cc00b84fb0076187c0598a85157e0bd41e081d88087005c30f80b309f6293c512803f85ea00f61e09146807710f43c690f3268a43645ba40398436573201bc5db005e09a417d841904122112013c31d00dd00663fc8857064e0dfc02f82d4801f03d40d48314800b0f149114003806e000c3878713000a006411280490452080c853800f0d7604c414991690d6e) (ReplayFast.packedGroup 6 0x29402b846c8053025401e85cf0c8a0d0c0498009009a007437e805303f6000c0148347240e0b340478089095e0c6c05d82f323c6416c3af819b0db2082205dc343067a4914a79874e812b0024043834321ea000c21980290012025436486c30d8e0bf408981df0b76439cac180b7059649dc050c31b02ed02561a1804d248607e419e40938166013400e800300a60d1c0048095007a4de403485cd0126028404382150bce21bc41d825e8143002404e806f03ae0db43fe82af01a9024e1a385cd01260f042f0809d00de075c3f182f5040d024e37e81fb0ea648a441b83c10126027204ac053068e188c04a400380a60d1c0048267007a1bec001804d04d600743228089095e028405d80b28143099c01e8645014102ee1e08c9c8113022404e40ab8402066413881848007099c0ba8003059a00f402983470147002437d8269009e1d4c82d8837160e01ba050c00904ce000c140803d0df609940298029068e186c18d8241000207fc0fa8f6b23d6087406d400384ce00f437d8053068e002400180b3014205d42e78269101a013a050c053000602cc1338347012b013400e826b001200f437d86450ea6430441b8093013a0f049ae4093898a02268f5806e809f0b948ee82228007099c01e832f04b2014c1a186450b9e013c026800304d6258c32e89690459013e30d824904ce02540298343068e002432c826901261cdc07983630d3e013c83f821500260222049c03d0c8a1bec3ab81da811300f432286fb068e0c6c0008de303ea47ac06d4053868619643a1803f020e0b6c00e805304ce0222029c053012619641a180f105320284a4d8c2281430d0c105409380a619641a18743007e037c1b18e1504b2099c197803d0d3e19742bf887f0c360b52029c6590686041c00e8743007e00a4004805301be07140e081c90636170404980a1028e47f48d7866d02ed02862e0851305a9024e32c8343020e1d0c01f843f08760be421b405380a61d0c11f8092811300f437e808880a70d0c1b180a321ea3752014c009037600a4abd873701e6028402985b72465028e37195f88143002413f40938686002432c8743007e041c16d801d0552024c01e8089811208740bd858101a9024e32c8343020e1d0c01f8389293610da044c1752a9d00a601481bb001219641a193290c6e07c473280fd00ba431410a804f807a173c32286fb03f63a1a014c7430cb20ea405540098052024c00482d5005219641a280f905d602246ed829d009e08a4a4d80be81130bac3a286590d3e1974004825910fe2c9401e402980120d1417587450cb200a416a80890ade1a7c32e86210cde17fc25a803d06ca04a2014c02900120d141758659022a008417c88d107be43a405d403b868a1964064834e80530024014927f05d61d1432c803b01461a7c310867b0cf2038c0ee80a080771d141a28659011215ac175829d13ca0be434f846d032a56e2014c00901660d143a28659016214946bf81f30112049c6d2807101aa07541e082151dfe279423383ce8013002401e8345024a0422009c0fb07a100261a282eb0e8a1964009869f0cba00247fe80e707bd00263a282eb0026196434f8009092e013401d87d9005100ee0098009068a00ec06b90968077004c02681e70053007401d817080130bac3a286590d3e186c311927f06be3c5c01482c523de002437190d08053186c1a282eb0e8a196434f927f0c460d7c6ed829d009e0be485f401385ee0bac3a280290cc20c7c17580290c46186c00981372891004e311861b005205cc00985c705d61d1432c927f06be3ab405d834505d6196473381970add00a632e83450cb2186c17586230052078c73381c704b21254376821513ca146c8ef402982e606ec1bc87450cb2188c30d834524fe073c83f808900523892073c25901cd05ce311861b1e2e05cc0e7c20d289105ce11d8f170e8a196417586230c3619741a281cf01be125404480291cce07b412c817302de4a0a0e7cf1705d619640e3c3451cce08348f7417186a6058c101834505d619640e38200807700ec25781710dfa0d1417586590c3601a47138353031a071e2b9924882e31bf42938203034209ec71381638c3601a201dc2eb0e8a196406a803b10ce1a7c30d88730cba01a440e82068077035410e927f281600ec01e414f843a080201ec14f007a00740268174829f011c14482d70e0a1fa486c8170807b011c0b18527029e0a44107803d0426075c0b8803d0426011c9e7816282d7075c0ab414f829e0a840a781c7043e05aa0a7c211095e155c023803d0426058c144817106921b640e7944b029e22bc17a8ba90bde54c20e7c34301ae05d2061c0c3039d07fe06181fe811f030c0474177818605da058c0c30161076e06181da85cb030c18b417f818605fa0fac0c303e9047e061811e80d3030c03442e181864f0216fc0c309750b76061927485b7030c2ac42d78186499a16ac0c311990aa60619246854b030c91642a18186553214dc0c323d90a5606190a48527030c825429181863db2144c0c3297d09ee061937284f3030c57f426b81862312134c0c30521097606189a484af030c4ed42518186306a117c0c316e1089e0618b1a8447030c5da4217818630b2109c0c317a908460618c50841f030c634420981862d52103c0c316f9080e0618ad68403030c57041e98186)))) (q (q (ReplayFast.packedGroup 6 0x460008737011200c430f80b30026089400688a900a60d840028035007200b434b90c72b960cb4008902f02be025a008c0130c3e02cc36e80890f06004409f403594ea2a2456183c100a900c6000861f0166004c112800d11521b7402983470112001439b80570cba19c434b872b006a0f6c05a939b058200c401082f3008e1bdc3c190b5025e48440ae8205005a0d6414685d10db60c44b2f85f2808f1bd426e851d03de020c0904035801a000436e805306c6015c33880470e56016430f8013068e00740448005006a1bd403c9311016608940f795ef035e057c7c340798dea02cc11286fd011e08dc3d78e591ebe01e2047c0b3175a2cbc0af85610a3a0a8c8ee826f135500d600680010dba014c1b180570ce2011c30f80b30026022439b86f70f06025400086dd01121e0c39b86f700a6015c39583b72316000402986710c3e02cc0098225068e007437e8089000a2fcc5d68167006a0bd4aa084fd228d015e39b80010dba1cb42b8861f0166014c1b1834700260224006800500ae2eb40b38b2f02be15841b6880110c216bc2d884fb0a160ff420184a1093a1bdc3c1809b0146525c0c7808f05a21ebc0b48142811f000404487370c3e014c1b08013218e023a051cf8b02de04fa04dc34706da1ffc3f786db205e0b041798331021a0c443be8f2f04722e4202bc73700021b74396861f0166004c112800d1152014c1b083630112015c817890f09260f8426a84e90582039437b878306620cbc0a2809b0f5e05bc0b493208137375c04d840f1b8636b46d582ad1b9612145c8409b9f9e403c6e340578002187c0598013044a0034454913f0dea015c04bc0b30e6e2fcc94f808fa92a1a7a02bd13f0dea0372000c00d0c42025c029808f0e560014135800d00d20d8400e86fd0112004c163810b0636089402b8faf1f6a0004208841509d207fc7db8dbd1e363dac0a590c71eb63d147d1409780a6023c395800d00d202240098097081a0b1c02b4097801a1882047c737246619c401e800504d6023a03fc3bf0165014e39b8e3d0026025c029807f0dc6102c33f8e1901361c643488d810026003430f86f5044a02cc05180a501ba0fcc78a83bc814b02cc7a483cf056e49845f940a38c3e02cc38c8d810d220224009800d000a2eb459781d701463d241e782b708e2201c07d87f505a1028e0098005011207ec30f80b30dea1b8c3c1801d0dfa003404a90a100224adc4d5860f085d025611987af02de05a43ce407f811219c404a405388261b8c04b807f05fa022400980050e6e026c30f869904c2419c93681ef024e1354029887c813700f400281fb011f004c047407f8e6e1cbc805865d000a0cfc03f8259099e07ec37b830d0079025e00681c308261b8c02340958f9a0c6a044c01306b900d65d691eb165d006e1df809b0189004e00990690369004e3718013006a478a009c0f3000a1cdc2b787b501e600142b7859b0cfe02241a18659001a1cdc1b1800301c6375430f8013016602441e7801a81230fcc48783b10261011e0c79043023a011a047c10b1db502261a190f480a70894059861116524f5430a81ae809f049c7744047a17a01fa016c0391f55006e1518232801b1fcc1ad87f3001a1864001400d8c365c2c30c82250036042c7d186771f76003414987f3068e264c2f680050e3a02cc016806b008a392c4748fb5008e11fc170866b28161fe443887bf04aa3e9c0278bcd05363eba027c0451c9634347b581a3034a3ce478d811704d2013c72884491f6500b630c810b001a089400d8005016618647da81af05c218246f1401b8c3619dc39b967f1b02006c30c800d000a09e43f9801d0dfa02cc166834704fa37544c58293021642241df808e803702cc0068005003600b404b90692376007430c8257007a09741e9849f1cd900363f98089057a014c13e8993000a186404882ed068607ec87a80e3091e00342368969007902463f9808900a619dc39b809106ea572cb3f88a1057502463f9835b0c36186407b800503f61fcc04482bd0166264c17895cb020608940858edb007a35e49bc81ad08ba08dc197811a8113195c33b93cc80a7195c33b87370d3e02443f98993057a03fc2ae400592a204f40028053044e087c4dd813d030e094401e8645052e0072029c13d00a649ca002c9bb027a061c00e803d084604f401e80ad2372001432e859c80af0894085831b227d001601e82150166061c8dc801d0cba00144a8829b11b600a610f8226800b02cc8dc865d007a19641a180d9053621fc12c958c8007014c1a380090052015c14280030dfe0292001c053068e002400186f9029e0252001c0530012000c02b937900d200141a1865905320b3401481fb068e023c0fd817d0111015e1a186590006001414c82cd0052014c1a3803d02ea028a002c02900a60d1c10a8005050a00f40ba86fb0012015a049c49f01650016014800300a60d1c0498009042a025400280a58c96094411182e518e1025637c86ad0336047c3f14005a6f201a42e6821503f6001416f9222800b4de403485cd042a07ec0048095044600140374095a6f201a436b85cd042a07ec32c92230e0a2ea416e865d25b61b1c8ec409380a6002410a8029068e00f4144817500ad023e82d822280af07ec0278c9b011100a604a8029006b0d0c87a804d29360be405f8139006a) (q (ReplayFast.packedGroup 6 0x169400b801503de049c18c8ea0802b000c28e86df000218645bf8ac9189e00543c885cd03960b3a004c0170df201bc0eb800900360874012805b15d1009660f94ca8037005c00486f900de05ac53740098012006c01286451589009600b806f03ae354c541401b802e002403781d700364d1c90487fc803746345bd40098006005c32c806f03ae1864012861f06862de400486d716ce006c1338037011a2fe436380d080131be403f80930c9649449a780091006026410a8373059a3a42012c01700de075c9a393cf1aa61ff432590f30f22006c5594017800608c40018025004e049c00b85150c3e027401681d31d42425c01d8027024e013401c80311b3100ee0018027024e005c27d81aa805b000c3a08025004e01340698a530682096c51140258006187c0168003002e009c09384fb0356000c0138127002e013401c8d990dbe025c0128ee909a23d2477880e11d6a043c1434039abde02140418ee91dde033c01080ad07e63baa018c097004a3d24027402d800600c430f802c8063110c001402d8682000c000802d004e049c1128eb5163200c400b84fb005200e44ce864329d900e6001801709f64d1442e80a7175a4c1c03b928b29d900b60018027024e0d14727865900760bac11d93292a4a00e46cc802d212e0174777924b012e013a026c6190005011e02182c8807b2a3c02191b48053361400140279252000a012cd9901463baa00ec61f0005004e0378119061500469878002801301fc2af80268007000400980090006011c012803d0c8a0a240088003005200740628011007a191445a88610e0a1e94026805522ee4fbc0eb805280ab0044a76806e809b00f432280110e0a1fa402690d90411013601e864500221c143d2917703ae0134029c57100b201e40c187c3040d013600888af208a26c403482070c3601f2014c04d01e10076012803d0c8a0a24008801c8007000c0c18025007a19141448011068600a406b80c50e0a00742b987e925be0fba014c5cf0c8a1c143a9801d0fd24b7c63580c880070044012803d0c8a000c1a1833905e60a2486d402580065a541a1826708522d1c96e833b0ce61b2436182fd00aa00a401281b7037e015c05d8433016e0282012cb470ce65a5416c8dd5004a4312014c67304ce0d0c918808706fa0bb405e802900a5015600192dd0226021c68a40298152008447b402584ce443c17e8343067610a4065809f2bfa0154829401da7620632009c001002600a432b80af003a01d432681bd03b22cac058802480eb195c000801100ea06f40c29129241a1ccc1db803d0dfa037203ac01122ed00a60008011052600a403a8207031a05fc1e286f9085a1ac4911407580220bd48bb81bd030a087c2164029845e06640148e3a8027004c149801300ea0044061407580021be405540138026007403a834102c201dc008898680eb01d432681e880eb004c1a0816100ee007486c84af0dfa1f7c3f3883b04be010c1478162803b00440c0864d0002063437c87532182036a009c0110026068410481810002063437c816a8027000400890d90fce43cc3d187fd01b2037c00980eb0336064c073816b03622ef402382890332060c03a801c81d7000486c90f30ffa0364008957681bf061437c80de81b306f40ec818903c1004e000801303361be43994013a1b21f9c3d190c1000200440738077002606c406c839281cf1bf439940b18a2e02c206fc01103d201bc0b5809c81bb01dc03a846a81b705fc18240d98df2064a06ac2f50db21df2064c88d045d03160c991770341030e085954e817f03b40758ee281770be447b40b387ba02ca056c3f7016502961fe80b281470ffc059409b880202ca04bc4050165025620380b280e301c405940918a0a02ca047c3f90165022620480b280fb13f4059401d8a9e007203cc551003901d621a801c80af062c00e405588720072029c53f003901362b4801c808f12d400e40398516002201ac3b3085500c60938cc8805b1c2c11f401b8ae201f2009c2170022088c17281570df200040cc4011852a0134152400d95920544547400180360044000804d0112004c0068621005a00d40188bb1075a2d2201acb17075a2b9a018c011001a004c0448001009a00b410e801b016600143a582d3034e1eec3fe885d04a601d411a968900aa30a4617840711dd00b600d80b3000a00040268011077e192c10e81910bd6465c43887e90881006e000804d0026022400680050c3e0a4c112806904d2042c18d85cd1a1a3a1a008c01b00220004026808900260014016861f14d22a640a48a92805b022406d401b80260004026801b000a0224134829302160c6c1128d0d0185006e0088001009a004c00680050e6e1b7430f859b016602440168a67150e006c540402d816617341588a7314da522c28e826313e90046000804d00260034034861f156e29d454480b3077e0152000c013001a0014018802d000a0034009808900a60d1c0188011003a087401a8001007100d610e84fb16a20bd415f8bba80030014006808900a60d1c00080310e961ff400882d306e2147414f4011800a00340098031005a00440358053068e087401a81a700732cd457781d7219100d6009808900021b7439b86f70f0600140068031005a00440ae805306c205a40bc8b512d1223a45e8402d803a1bf43138fc514e9) (ReplayFast.packedGroup 6 0x1f7c86c403d895a01a400985cd05ea1b5c2f686f90092106c2fb886710f21d741878313068e04bc01e803f003a57a4856945f00ad012617a80490b9a08d400e804300820854159944d0102015c043805880931c0c260819d060101061619514807f0074021805c807b1e1c02d8b47008100ee3288b4725b60d0c133803901261b1436386bf234e04a201ccff9168e4b6c133809d0d8e32ca019c36d00660daa01bd3cf00664f4201ac145001900ce0d28072801f1d743f788c70ffe43841b6800f06d500be2e682f506921b5c06a830f118606a43f687f10fde43cc43b87ff0f2217dc1b5806100e5000e110800280570574001402982b2000a013c155000500860b480028027013c001400d80aa000a002c029000a0084009826d024e0074112802b0012003404886f90aca0744017802704ee09d4a6e4027804e3b02017c56503a20dcc9a287fc805709b4112801d0042004c09382d300e2086c75996a51b2100a60108013024e07ec01b802b005e09b40538028805f09b411282191d3500ae136822503f601fc65d8e9b02d62eb2014c26d044a32fc7ad4021803a00240698565008d004e02e801301a600562b2801d008d004e02e801503f6004c10c801d0072010ca5840138006005401b812700ba01fc0098052802b017413680150aca00740488081013252c200ac219003a0c143f3883b00ba024487c8024802714040278eaa8023000c027813e8007000c00880290042049c0fd8015008e004a008c06f002100860938037010a3a82003c52f0092001c114400b921e48f4235400783ee00cc017802b003e033406580cf01ca00ec0108103000201341f98083028a01e41238011028205741a5803d20a600fc003806d00f6002c05285ad006900fe00293010e32586c03b4035805e007c0958035007e3be201ace7f1dc23b2c1b48309006901ee7428ed11e0a11ec1c2406d9d56002c0528f8b1f023c647bc815b2496092c7b7403d807a409c81480ad204500f601e9025011e408201ec00b014a407a010c0cf006601341f98020807700cc067803b009a0fca01dc10100435a8c09f401b9f9e026c7e34017815200ec010801d028205940b6801700da25c42e08f151dbe02ac09f4017807600840b68017007600840b6807b003600f203dc01d0246008200dc001003500f601e8021007605b400e81230002025201ec021007605b40b28be9002f013400b864303f6000432c8651202601ea00bc021003a1c5c05780b10076050432b812d02ca005c171869b0cb204ec6e9803d0146026c6e240b1803a010c00440af84920b1c7448336812b0084676809481570134ad64095803a00ec0108141027e0194054815502ca01348ff80090086380c7c68f291fde03bc78a943907e6024c810401b803a00ec010814100ca02a409f804d00363c541f9401b807601348ff814102ca04fc249849501260eec00b80951c1636dc6fe8e0f1c1a1c7c2d4801a8153049c0104095812a500200bce03033e3fba009c0170025021e00b80868147005c0af40a1802e04d2001d3110005027e0608002813b005cabd4099802e1a0a04bc0170371024e00b885a811b005c0f54085802e5aba040c017165d01fe00b96b080fb005cae54079802e560a03bc017138501d600b945880df1464001406d8e7e000a034c6df0005019639e800280c7005c47d405d802e01ba02dc0171765016600b8a9280af005c54e4055802e0c62029c0171531014600b8a9a809f1bd4001404b802e29a2020c01715f100d600b8b4e8043000c30f8007800600ec0d580351e06026c6d18021165205747418bcd1d5206940228007253e3b8c030803f1d9e0a9c9258ebf04961ec4059891e807f012cb518132806b008401a8da3009a00fc0708ef11d7e01041268ecf2d4647ca020c017000600841d2804d2b5a3c4401d86f3205e00d46d1803f016a3c4c016871f10b63bd201ac3a50695008600181ab1dfa02540478da31e06090c0228ecf00423b8c30c890f08da183c1258ebf00920be4001803b03563bf404a8da3010605747418081019e032c0638145011e3c0c1218ecf00423b8c1538045000e02fc37986f10dea51941f98f130bda1ec475f8225293608a44c1834300ca02dc088806d006a018c2378b911d2d00860018efd007606ac04a8da3008a001c020808f1e06090c767805f2d4a4784720815d0d2e3aa40108e831e26069407482b50c32005c003890f07e656b464f846f2b9609b4846403f800606ac04a809b1dfa3d24781403d9ef636dc1278f828077000c98881271ddd00e60488051013900de00b81ee8063028c7e4402d95920036001800d15b2187c03e803c801b003401640278a2a000a011c56d20d600c4235400d8006007401380d30a46003401186191bbe00c6022890f027d003600183b7001900b655e8ac90c960f141834027802e000c5648aa1028a049c0e8802715b207bc2809030804f000c30f8ac900860244001873f0c1a00fc58c401b83f6027402182c915b1002600481fb0ab6009200ac003002e361460e40098012027400d8014804b053400140158006005c6c280150631006e004809d002e000c03786f91f8a0094325801b16ce2acc30c83a3182d009637c91770eae2a0a00dc017000615b428a806f12e6115c0e68571279e2ba41a1968c8013002400b806f03ae))) (q (q (ReplayFast.packedGroup 4 0x4f1400186db0b9a21d446085f307b608f40348013095a4bfc277400d80861734000802d043a0102003c34921b2054c3ef90f3208a1fac3fe950b1c924bf41b5836d0006122c15581b301ea08ac00c8cf10ccd000e00e865f001e00340078003000e01ac0098011079e01ac008924b010e059c00d80890061001e2f6801d0cba197c007871d000e003654585cd005e2dea003c90f00ca194431c863d0d3e1b1c15c80970079000e00e865d0bda197c0078003001a002400380331515001e487806500261c7432886390c7a1a7c2ec8283057256b4013802b00ea0ee2001c01700060854007865f0e3a19740038a8a802f087400140078072059a001c003003a17b432f800f000e524c38e80172496019c0218b7a802f473c112865d0075001e0098006800700d400786630cca003400e80690026007c01080030056011475d80171ee63c7c72a80e90651005e0528016803f17b46e380371b820914744808f003e02e46df403d8ca20194034808b0d3e01f41f940379b7617c46e0403380862582017c04307c9003e33186650dae1be417a85cd1832004c034803d069200bc02f8235001e4bf40978037006615c43fe8897095a13ca01ec03d07f6306432f871d0cba015c0258063007500f602e8069002630642e6865f0df2197401e85f10836) (ReplayFast.packedGroup 2 0x1416481051d2229d2007c06508ae162c2b690ed12e64c6c32b81e50052579407184f5013e27bcb2d8bf4801b017400a8003009a0142001c009000600740194003800200b400186d70df200342e6801d0086175c54085651f8a09cc5338a8b106a21d42fa81fd010e099c92583bb1dad003600e8043001a)) (q (ReplayFast.packedGroup 1 0x1400081fb0012001e0238003001200b40038a88800b0194001804d0012010c32b856d002601a44b984570046492c012858b0aae002c007808d0142) (ReplayFast.packedGroup 0 0x740068003000a0004004804d2d42001a002c00d009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42283 : (runProg 6 (evenMask 217) (s42283,get4 s42283 0) p42283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h10 h14 h26 h28 h30 h50 h64 h78 h84 h90 h91 h93 h104 h106 h107 h114 h116 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,Z7675,(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R Z4760 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z5689,Z1827,Z1827⟩,⟨(R u116 Z2645 116),Z6856,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3806,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1103,(R (R Z5091 u84 84) u91 91),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5970,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2862,(R Z7047 u10 10),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z365 71),(R Z4143 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z5245,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2255,Z6322,Z2255,Z2255⟩,⟨(R u62 Z3182 62),(R Z7149 u10 10),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z598,Z4486,Z598,Z598⟩,⟨Z1644,(R Z5481 u91 91),Z1644,Z1644⟩,⟨(R Z2427 u43 43),Z6706,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3422,Z7437,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3674,(R Z7771 u104 104),(R u65 Z23 65)⟩,⟨(R u50 (R u26 Z884 26) 50),(R Z4802 u91 91),(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨Z1871,Z5727,Z1871,Z1871⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R Z6892 u10 10),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩⟩,⟨⟨Z286,Z3860,Z286,Z286⟩,⟨Z1128,(R Z5126 u84 84),Z1128,Z1128⟩,⟨Z2048,Z6046,Z2048,Z2048⟩,⟨(R u57 Z2938 57),(R (R Z7072 u10 10) u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z436,(R Z4214 u106 106),Z436,Z436⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5270 u106 106),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2286,Z6398,Z2286,Z2286⟩,⟨(R Z3232 u64 64),(R Z7217 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z705,Z4545,Z705,Z705⟩,⟨(R u1 Z1674 1),Z5590,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2446 107),(R Z6742 u10 10),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3455,Z7506,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3727,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4844,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1922,(R Z5767 u106 106),Z1922,Z1922⟩,⟨(R Z2771 u125 125),Z6931,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z3882,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R (R Z5150 u84 84) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2141,(R Z6118 u10 10),Z2141,Z2141⟩,⟨(R u121 Z2956 121),(R Z7091 u10 10),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4342 u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5308,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2332,(R Z6494 u28 28),Z2332,Z2332⟩,⟨(R u126 Z3303 126),Z7320,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4624,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u50 Z1726 50),(R Z5616 u106 106),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R Z2502 u104 104),Z6799,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3517,(R Z7541 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u29 29),Z4896,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1957,Z5833,Z1957,Z1957⟩,⟨Z2838,Z6986,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z332 71),Z4019,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u56 56),(R Z5192 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2226 107),(R Z6194 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z3055 121),(R Z7121 u10 10),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z582,Z4450,Z582,Z582⟩,⟨(R u93 Z1594 93),(R Z5450 u91 91),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6602,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3351,(R Z7354 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z794,Z4695,Z794,Z794⟩,⟨Z1788,Z5658,Z1788,Z1788⟩,⟨(R u50 Z2579 50),Z6828,(R u50 Z2579 50),(R u50 Z2579 50)⟩,⟨Z3564,(R Z7590 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R Z7723 u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4766 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,Z5700,Z1836,Z1836⟩,⟨(R u116 Z2649 116),Z6865,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3821,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R (R Z5097 u84 84) u91 91),Z1110,Z1110⟩,⟨(R u7 Z1996 7),Z5982,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2866,(R Z7052 u10 10),Z2866,Z2866⟩⟩,⟨⟨Z387,(R (R Z4151 u84 84) u106 106),Z387,Z387⟩,⟨Z1358,Z5251,Z1358,Z1358⟩,⟨Z2259,Z6358,Z2259,Z2259⟩,⟨(R u126 Z3201 126),(R Z7159 u10 10),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u93 Z637 93),Z4495,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1652,(R Z5489 u91 91),Z1652,Z1652⟩,⟨Z2431,Z6730,Z2431,Z2431⟩,⟨Z3428,(R (R Z7448 u28 28) u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R Z7787 u104 104),(R u65 Z28 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4809 u91 91),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1897,Z5733,Z1897,Z1897⟩,⟨Z2741,(R (R Z6896 u10 10) u104 104),Z2741,Z2741⟩⟩,⟨⟨(R Z295 u78 78),Z3864,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1137 7),(R Z5131 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),Z6070,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2942 57),(R (R Z7077 u10 10) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4239,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u93 Z1476 93),(R Z5276 u106 106),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2297,Z6418,Z2297,Z2297⟩,⟨Z3255,(R Z7267 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z714 7),(R Z4559 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z5596,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,(R Z6747 u10 10),Z2461,Z2461⟩,⟨Z3471,(R Z7517 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z969 u91 91),(R Z4849 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,(R Z5773 u106 106),Z1928,Z1928⟩,⟨(R u62 Z2781 62),Z6948,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3903 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R Z5156 u84 84) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2160 u10 10) u58 58),(R (R Z6131 u10 10) u28 28),(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,⟨(R u121 Z2963 121),(R Z7099 u10 10),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z553,(R Z4356 u91 91),Z553,Z553⟩,⟨Z1560,(R Z5432 u91 91),Z1560,Z1560⟩,⟨(R Z2342 u125 125),(R Z6514 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3317,Z7328,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z751 71),Z4643,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,Z5630,Z1734,Z1734⟩,⟨(R Z2506 u104 104),Z6803,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3524,Z7548,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1067 93),(R Z5060 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1969,Z5848,Z1969,Z1969⟩,⟨(R Z2849 u56 56),(R (R Z6996 u28 28) u104 104),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4031,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R (R Z5212 u91 91) u106 106),Z1222,Z1222⟩,⟨(R u107 Z2233 107),(R Z6214 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7129 u10 10) u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z586,Z4462,Z586,Z586⟩,⟨Z1614,(R Z5456 u91 91),Z1614,Z1614⟩,⟨(R u126 Z2377 126),Z6618,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3357,(R Z7391 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z804,Z4707,Z804,Z804⟩,⟨(R u107 Z1796 107),(R Z5664 u106 106),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R u50 Z2585 50) u58 58),Z6833,(R (R u50 Z2585 50) u58 58),(R (R u50 Z2585 50) u58 58)⟩,⟨Z3570,(R Z7594 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R Z7742 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4773,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1852 116),Z5707,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2657,(R Z6884 u10 10),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R Z5115 u84 84),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z6002,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7057 u10 10),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4172 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z5257,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2267 u43 43),Z6370,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3205 126),(R (R Z7164 u10 10) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u14 Z654 14),Z4510,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1656,(R Z5499 u91 91),Z1656,Z1656⟩,⟨Z2435,(R Z6734 u10 10),Z2435,Z2435⟩,⟨Z3437,(R Z7469 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,(R Z7808 u104 104),(R u65 Z32 65)⟩,⟨Z922,(R Z4828 u106 106),Z922,Z922⟩,⟨Z1902,Z5745,Z1902,Z1902⟩,⟨Z2757,Z6906,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z302 7),Z3874,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R Z5137 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2093 57),Z6090,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2946 57),(R Z7082 u10 10),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z499,(R Z4321 u91 91),Z499,Z499⟩,⟨(R u93 Z1485 93),Z5290,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2316,Z6434,Z2316,Z2316⟩,⟨(R Z3260 u125 125),Z7301,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4571 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),Z5603,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2478 u64 64),(R Z6783 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3500,(R Z7524 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3750,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R Z4861 u106 106),Z982,Z982⟩,⟨Z1940,(R Z5784 u106 106),Z1940,Z1940⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6953,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3990 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1187,(R Z5171 u84 84),Z1187,Z1187⟩,⟨(R u107 Z2217 107),(R Z6142 u10 10),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z3019 57),(R Z7103 u10 10),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z573,Z4424,Z573,Z573⟩,⟨(R Z1574 u29 29),(R Z5438 u91 91),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2347 u125 125),(R Z6542 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3322,Z7336,Z3322,Z3322⟩⟩,⟨⟨(R u14 Z770 14),Z4655,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R Z1760 u106 106),Z5643,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 Z2518 57),Z6810,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,(R Z7558 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z161,Z3783,Z161,Z161⟩,⟨Z1079,(R Z5065 u84 84),Z1079,Z1079⟩,⟨(R Z1974 u104 104),Z5865,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2853 120),(R Z7039 u10 10),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4123 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R Z5218 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2237 107),(R Z6254 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u116 Z3106 116),(R (R Z7133 u10 10) u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z590,Z4472,Z590,Z590⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5462 u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2401,Z6638,Z2401,Z2401⟩,⟨Z3375,Z7405,Z3375,Z3375⟩⟩,⟨⟨(R Z808 u78 78),Z4730,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u107 Z1808 107),(R Z5670 u106 106),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2632,(R Z6840 u28 28),Z2632,Z2632⟩,⟨Z3577,Z7608,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R (R Z7749 u28 28) u104 104),(R u65 Z19 65)⟩,⟨(R u26 Z875 26),Z4780,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1859,(R Z5713 u106 106),Z1859,Z1859⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6888 u10 10),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z247,Z3837,Z247,Z247⟩,⟨Z1124,(R Z5120 u84 84),Z1124,Z1124⟩,⟨(R Z2024 u104 104),Z6026,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u120 Z2913 120),(R Z7064 u10 10),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4203,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5264,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2276 107),(R Z6382 u104 104),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3209 126),Z7195,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u14 (R Z675 u10 10) 14) u30 30),Z4523,(R (R u14 (R Z675 u10 10) 14) u30 30),(R (R u14 (R Z675 u10 10) 14) u30 30)⟩,⟨(R u1 Z1663 1),(R Z5505 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2440 107),(R (R Z6738 u10 10) u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3449,Z7493,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,(R Z7834 u104 104),(R u1 Z36 1)⟩,⟨Z935,Z4838,Z935,Z935⟩,⟨Z1914,(R Z5761 u106 106),Z1914,Z1914⟩,⟨(R Z2766 u125 125),Z6924,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z3878,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R Z5144 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6110 u10 10),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2951 121),(R Z7087 u10 10),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4329 u91 91) u106 106),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5296,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2323,Z6466,Z2323,Z2323⟩,⟨(R u126 Z3293 126),(R Z7310 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4583 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u50 Z1718 50),(R Z5610 u106 106),(R u50 Z1718 50),(R u50 Z1718 50)⟩,⟨Z2487,Z6789,Z2487,Z2487⟩,⟨Z3506,(R Z7528 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z87,Z3757,Z87,Z87⟩,⟨Z1023,Z4878,Z1023,Z1023⟩,⟨Z1949,Z5821,Z1949,Z1949⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6958,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4007,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,(R Z5177 u84 84),Z1203,Z1203⟩,⟨(R u107 Z2222 107),Z6174,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z3031 57),(R (R Z7113 u10 10) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z578,(R Z4431 u106 106),Z578,Z578⟩,⟨(R u93 Z1582 93),(R (R Z5444 u91 91) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 Z2356 62),(R Z6558 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3333,Z7342,Z3333,Z3333⟩⟩,⟨⟨Z777,Z4667,Z777,Z777⟩,⟨(R (R Z1764 u106 106) u114 114),Z5652,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u121 Z2550 121),Z6814,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3546,Z7582,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z166,Z3792,Z166,Z166⟩,⟨Z1092,(R Z5071 u84 84),Z1092,Z1092⟩,⟨(R u7 Z1981 7),Z5923,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2857 120),(R (R Z7043 u10 10) u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4139 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5236,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u107 Z2241 107),Z6294,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7145 u10 10),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z594,(R Z4476 u106 106),Z594,Z594⟩,⟨Z1638,(R (R Z5468 u91 91) u106 106),Z1638,Z1638⟩,⟨Z2415,Z6670,Z2415,Z2415⟩,⟨Z3385,Z7416,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),(R Z4755 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,Z5683,Z1820,Z1820⟩,⟨(R u116 Z2640 116),Z6848,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3613,Z7637,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7707 u104 104),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z4761 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,Z5691,Z1829,Z1829⟩,⟨(R u116 Z2646 116),(R Z6858 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z191 u84 84),Z3808,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1104,(R (R (R Z5092 u84 84) u91 91) u106 106),Z1104,Z1104⟩,⟨(R u7 Z1992 7),Z5974,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,(R (R Z7048 u10 10) u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z366 71),(R Z4144 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z5247,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨Z2256,(R Z6330 u104 104),Z2256,Z2256⟩,⟨(R u62 Z3191 62),(R (R Z7153 u10 10) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,Z4487,Z599,Z599⟩,⟨Z1649,(R Z5483 u91 91),Z1649,Z1649⟩,⟨(R u107 Z2428 107),(R Z6713 u10 10),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3424,(R Z7439 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3675,Z7772,(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4803 u91 91) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,Z5728,Z1879,Z1879⟩,⟨Z2719,(R Z6893 u10 10),Z2719,Z2719⟩⟩,⟨⟨Z289,Z3861,Z289,Z289⟩,⟨Z1129,(R Z5127 u84 84),Z1129,Z1129⟩,⟨Z2052,Z6050,Z2052,Z2052⟩,⟨(R u57 Z2939 57),(R Z7073 u10 10),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4215 u106 106),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5272 u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2287,Z6402,Z2287,Z2287⟩,⟨(R Z3233 u64 64),Z7240,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4547,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1675 1),Z5591,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2451,(R (R Z6743 u10 10) u104 104),Z2451,Z2451⟩,⟨Z3456,(R Z7512 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),Z4845,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,(R Z5769 u106 106),Z1923,Z1923⟩,⟨Z2772,Z6935,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z316 7),Z3883,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R (R Z5152 u84 84) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2147,(R Z6122 u10 10),Z2147,Z2147⟩,⟨(R u121 Z2957 121),(R Z7092 u10 10),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4343 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5309,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2334,Z6502,Z2334,Z2334⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7322 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4631,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u50 Z1728 50),Z5625,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨Z2503,Z6800,Z2503,Z2503⟩,⟨Z3519,Z7542,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1051 93),Z4899,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1959,Z5834,Z1959,Z1959⟩,⟨Z2842,(R Z6987 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z333 71),Z4022,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R Z5209 u91 91),Z1210,Z1210⟩,⟨(R u107 Z2228 107),Z6202,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7123 u10 10) u104 104),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z583,Z4451,Z583,Z583⟩,⟨(R u93 Z1595 93),(R Z5452 u91 91),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u62 Z2365 62),Z6606,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3352,(R Z7383 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z801,Z4702,Z801,Z801⟩,⟨(R Z1790 u43 43),Z5659,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R u50 Z2581 50) u52 52) u58 58),(R Z6829 u28 28),(R (R (R u50 Z2581 50) u52 52) u58 58),(R (R (R u50 Z2581 50) u52 52) u58 58)⟩,⟨Z3566,(R Z7591 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z7726 u104 104),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z4767 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1846,Z5701,Z1846,Z1846⟩,⟨Z2651,(R Z6874 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3822,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R (R Z5098 u84 84) u91 91),Z1112,Z1112⟩,⟨(R u7 Z1997 7),Z5986,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2868,(R Z7054 u10 10),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z398 1),(R Z4162 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1359,Z5253,Z1359,Z1359⟩,⟨Z2260,(R Z6362 u28 28),Z2260,Z2260⟩,⟨(R u126 Z3202 126),(R Z7160 u10 10),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u93 Z641 93),Z4500,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1653,(R Z5490 u91 91),Z1653,Z1653⟩,⟨(R u107 Z2432 107),(R Z6731 u10 10),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3430,Z7461,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R Z7798 u104 104),(R u65 Z29 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4811 u91 91),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1898,Z5734,Z1898,Z1898⟩,⟨Z2743,(R Z6897 u10 10),Z2743,Z2743⟩⟩,⟨⟨Z296,Z3866,Z296,Z296⟩,⟨(R u7 Z1139 7),(R Z5133 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2056 u56 56),Z6074,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2943 57),(R Z7078 u10 10),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4247,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u93 Z1479 93),Z5285,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2304,Z6422,Z2304,Z2304⟩,⟨Z3257,(R Z7283 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z716 7),(R Z4562 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z5597,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z6750,Z2463,Z2463⟩,⟨Z3472,Z7518,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,Z4854,Z971,Z971⟩,⟨Z1931,(R Z5779 u106 106),Z1931,Z1931⟩,⟨(R u62 (R u50 Z2789 50) 62),(R Z6949 u28 28),(R u62 (R u50 Z2789 50) 62),(R u62 (R u50 Z2789 50) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z3955,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5165 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u10 10) u58 58),(R Z6134 u10 10),(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7100 u10 10),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z555,(R Z4362 u91 91),Z555,Z555⟩,⟨Z1563,(R (R Z5433 u91 91) u106 106),Z1563,Z1563⟩,⟨(R Z2344 u125 125),Z6518,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3318,Z7331,Z3318,Z3318⟩⟩,⟨⟨Z754,Z4644,Z754,Z754⟩,⟨Z1739,Z5633,Z1739,Z1739⟩,⟨Z2507,Z6805,Z2507,Z2507⟩,⟨Z3525,Z7549,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨Z1072,(R Z5061 u84 84),Z1072,Z1072⟩,⟨(R Z1971 u104 104),Z5849,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2850 u56 56),Z7012,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4034,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),(R Z5214 u91 91),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2234 107),Z6222,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7130 u10 10) u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z587,Z4463,Z587,Z587⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5457 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2382 126),Z6626,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3359,(R Z7401 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z805 u78 78),Z4715,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u107 Z1799 107),(R Z5665 u106 106),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R u50 Z2586 50) u52 52) u58 58),(R Z6834 u104 104),(R (R (R u50 Z2586 50) u52 52) u58 58),(R (R (R u50 Z2586 50) u52 52) u58 58)⟩,⟨Z3572,(R Z7596 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R (R Z7743 u28 28) u104 104),(R u1 Z16 1)⟩,⟨Z859,(R Z4774 u106 106),Z859,Z859⟩,⟨Z1853,(R Z5709 u106 106),Z1853,Z1853⟩,⟨Z2658,(R Z6885 u10 10),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1119,(R Z5116 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z6006,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2908 120),(R Z7060 u10 10),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4176 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R Z5258 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2273 107),Z6374,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3206 126),(R (R Z7166 u10 10) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u14 Z667 14),Z4511,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1657,(R Z5501 u91 91),Z1657,Z1657⟩,⟨Z2437,(R Z6735 u10 10),Z2437,Z2437⟩,⟨Z3443,Z7470,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R Z7818 u104 104),(R u65 Z33 65)⟩,⟨Z924,Z4830,Z924,Z924⟩,⟨Z1903,Z5748,Z1903,Z1903⟩,⟨Z2758,Z6918,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z304 7),Z3875,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R (R Z5138 u84 84) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2102 57),Z6098,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),(R Z7084 u10 10),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z514,(R Z4322 u91 91),Z514,Z514⟩,⟨(R u93 Z1487 93),Z5291,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2318,Z6438,Z2318,Z2318⟩,⟨(R Z3261 u125 125),Z7307,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4574 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5604,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2480 u64 64),Z6785,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3501,(R Z7525 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3753,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4863 u106 106),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1945,(R Z5785 u106 106),Z1945,Z1945⟩,⟨(R u126 Z2806 126),(R Z6954 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z325 71),Z3997,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,(R Z5173 u84 84),Z1193,Z1193⟩,⟨(R u107 Z2219 107),(R (R Z6150 u10 10) u104 104),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z3020 57),(R Z7104 u10 10),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z574,Z4427,Z574,Z574⟩,⟨(R Z1577 u29 29),(R Z5439 u91 91),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2348,(R Z6546 u28 28),Z2348,Z2348⟩,⟨Z3325,Z7337,Z3325,Z3325⟩⟩,⟨⟨(R u14 Z771 14),Z4658,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R Z1761 u114 114),Z5645,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 Z2544 121),Z6811,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3533,(R Z7568 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z162,Z3784,Z162,Z162⟩,⟨Z1082,(R Z5066 u84 84),Z1082,Z1082⟩,⟨Z1975,Z5868,Z1975,Z1975⟩,⟨(R u120 Z2854 120),(R Z7040 u10 10),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4130 u84 84) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R Z5220 u91 91),Z1235,Z1235⟩,⟨(R u107 Z2238 107),Z6266,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u116 Z3115 116),(R (R Z7134 u10 10) u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z591,(R Z4473 u106 106),Z591,Z591⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5463 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2404,Z6642,Z2404,Z2404⟩,⟨Z3380,Z7407,Z3380,Z3380⟩⟩,⟨⟨Z809,Z4731,Z809,Z809⟩,⟨Z1814,(R Z5671 u106 106),Z1814,Z1814⟩,⟨(R Z2634 u52 52),(R Z6841 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3579,(R Z7613 u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R (R Z7754 u28 28) u104 104),(R u65 Z20 65)⟩,⟨(R u50 Z877 50),Z4782,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R u116 Z1860 116),(R Z5715 u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6889 u10 10),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u14 Z267 14),Z3854,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1125,(R Z5122 u84 84),Z1125,Z1125⟩,⟨Z2031,(R Z6030 u10 10),Z2031,Z2031⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7068 u10 10),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4205,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5266,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2277 107),(R Z6383 u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7205 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4527,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u1 Z1666 1),(R Z5508 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2441,(R Z6739 u10 10),Z2441,Z2441⟩,⟨Z3451,Z7494,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R Z7845 u104 104),(R u1 Z38 1)⟩,⟨Z938,(R Z4839 u106 106),Z938,Z938⟩,⟨Z1919,(R Z5763 u106 106),Z1919,Z1919⟩,⟨(R Z2767 u125 125),Z6925,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z3879,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1161 71),(R Z5146 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),(R Z6111 u10 10),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2952 121),(R Z7088 u10 10),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4330 u91 91) u106 106),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5297,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2325,Z6470,Z2325,Z2325⟩,⟨(R u126 Z3294 126),(R Z7315 u104 104),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4586 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u50 Z1720 50),(R Z5612 u106 106),(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2490,Z6793,Z2490,Z2490⟩,⟨Z3509,(R Z7530 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1044 u29 29),Z4881,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1950,Z5828,Z1950,Z1950⟩,⟨(R u126 Z2818 126),(R Z6961 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4010 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1204 u56 56),(R Z5185 u84 84),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u107 Z2223 107),Z6178,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z3033 57),(R Z7114 u10 10),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z579,Z4439,Z579,Z579⟩,⟨(R u93 Z1583 93),(R Z5446 u91 91),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6574,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3337,Z7347,Z3337,Z3337⟩⟩,⟨⟨Z783,Z4668,Z783,Z783⟩,⟨Z1765,(R Z5653 u106 106),Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z6818,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3547,Z7584,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z185,Z3801,Z185,Z185⟩,⟨Z1095,(R Z5072 u84 84),Z1095,Z1095⟩,⟨(R u7 Z1984 7),Z5954,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2858 120),(R Z7044 u10 10),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4140 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5237 u106 106),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2242,Z6302,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7146 u10 10),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z595,Z4482,Z595,Z595⟩,⟨Z1640,(R (R Z5469 u91 91) u106 106),Z1640,Z1640⟩,⟨Z2417,(R Z6674 u104 104),Z2417,Z2417⟩,⟨Z3386,(R Z7418 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),(R Z4756 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z5685,Z1822,Z1822⟩,⟨(R u116 Z2642 116),Z6849,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3614,Z7661,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7708,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4763 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,Z5692,Z1831,Z1831⟩,⟨(R u116 Z2647 116),Z6859,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z192 u84 84),Z3809,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1105,(R (R Z5094 u84 84) u91 91),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5975,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,(R Z7049 u10 10),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4149 u84 84) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R Z5248 u106 106),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2257,Z6350,Z2257,Z2257⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7154 u10 10),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u14 Z603 14),Z4493,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1650,(R Z5484 u91 91),Z1650,Z1650⟩,⟨Z2429,Z6717,Z2429,Z2429⟩,⟨Z3425,(R Z7445 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,(R Z7777 u104 104),(R u65 Z26 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4805 u91 91),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1893,Z5730,Z1893,Z1893⟩,⟨Z2735,(R Z6894 u10 10),Z2735,Z2735⟩⟩,⟨⟨Z292,Z3862,Z292,Z292⟩,⟨(R u7 Z1132 7),(R (R Z5128 u84 84) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),Z6054,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2940 57),(R Z7074 u10 10),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4226,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u93 Z1474 93),(R Z5273 u106 106),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R Z2294 u106 106),Z6406,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3234 u64 64),Z7241,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4548,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z5593,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z6744 u10 10),Z2454,Z2454⟩,⟨Z3458,Z7515,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4847,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1924,(R Z5770 u106 106),Z1924,Z1924⟩,⟨(R u62 (R u50 Z2777 50) 62),Z6946,(R u62 (R u50 Z2777 50) 62),(R u62 (R u50 Z2777 50) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z3885,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z5153 u84 84) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2157 u58 58),(R Z6126 u10 10),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2961 121),(R Z7096 u10 10),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z546,(R Z4351 u91 91),Z546,Z546⟩,⟨(R u126 Z1541 126),Z5312,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,Z6506,Z2336,Z2336⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7326,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4635,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u50 Z1729 50),Z5627,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2504 u104 104),(R Z6801 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3521,Z7543,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1054 93),Z4903,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1960,Z5837,Z1960,Z1960⟩,⟨Z2843,(R Z6993 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z334,Z4023,Z334,Z334⟩,⟨(R u120 Z1212 120),(R Z5210 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2230 107),Z6206,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7124 u10 10),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z584,Z4454,Z584,Z584⟩,⟨(R Z1604 u91 91),(R Z5453 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6610 u104 104),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3353,Z7384,Z3353,Z3353⟩⟩,⟨⟨Z802,Z4703,Z802,Z802⟩,⟨(R Z1791 u43 43),Z5661,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R u50 Z2582 50) u52 52) u58 58),Z6831,(R (R (R u50 Z2582 50) u52 52) u58 58),(R (R (R u50 Z2582 50) u52 52) u58 58)⟩,⟨Z3568,(R (R Z7592 u28 28) u104 104),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R Z7737 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z4769 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1847 116),Z5703,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2655,(R Z6875 u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,(R (R Z5100 u84 84) u91 91),Z1113,Z1113⟩,⟨(R u71 Z2016 71),(R Z5990 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2869,(R Z7055 u10 10),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z405 1),(R Z4170 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1362 u28 28),Z5254,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2261,(R Z6363 u28 28),Z2261,Z2261⟩,⟨(R u126 Z3203 126),(R Z7162 u10 10),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4506,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1654,(R Z5492 u91 91),Z1654,Z1654⟩,⟨(R u107 Z2433 107),(R Z6732 u10 10),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3433,(R Z7463 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,Z7799,(R u65 Z30 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4812 u91 91),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1899,Z5736,Z1899,Z1899⟩,⟨Z2744,(R Z6898 u10 10),Z2744,Z2744⟩⟩,⟨⟨(R Z297 u78 78),Z3868,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1141 7),(R Z5134 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R u57 Z2944 57),(R Z7079 u10 10),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4318 u91 91),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u93 Z1481 93),Z5287,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2310,Z6426,Z2310,Z2310⟩,⟨(R Z3258 u125 125),Z7293,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4563 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z5598 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z6765,Z2472,Z2472⟩,⟨Z3475,(R Z7522 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,Z4857,Z973,Z973⟩,⟨Z1937,(R Z5781 u106 106),Z1937,Z1937⟩,⟨(R u62 (R u50 Z2790 50) 62),Z6950,(R u62 (R u50 Z2790 50) 62),(R u62 (R u50 Z2790 50) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3978 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5167 u84 84),Z1182,Z1182⟩,⟨(R (R Z2162 u10 10) u58 58),(R Z6138 u10 10),(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7101 u10 10),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z564,Z4421,Z564,Z564⟩,⟨Z1571,(R Z5435 u91 91),Z1571,Z1571⟩,⟨(R Z2345 u125 125),(R Z6534 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3319,Z7332,Z3319,Z3319⟩⟩,⟨⟨Z758,Z4647,Z758,Z758⟩,⟨Z1751,Z5634,Z1751,Z1751⟩,⟨(R u57 (R u50 Z2509 50) 57),Z6807,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3527,Z7554,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z153,Z3780,Z153,Z153⟩,⟨Z1076,(R Z5062 u84 84),Z1076,Z1076⟩,⟨(R Z1972 u104 104),Z5852,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2851,(R Z7037 u10 10),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z338 7),Z4042,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1224 120),(R Z5215 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2235 107),Z6230,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7131 u10 10) u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z588,Z4467,Z588,Z588⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5459 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),Z6630,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,Z7403,Z3372,Z3372⟩⟩,⟨⟨(R Z806 u78 78),Z4718,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u107 Z1802 107),(R Z5667 u106 106),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2613,Z6835,Z2613,Z2613⟩,⟨Z3574,Z7605,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R Z7744 u28 28),(R u1 Z17 1)⟩,⟨Z864,Z4776,Z864,Z864⟩,⟨(R u116 Z1854 116),(R Z5710 u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2659,(R Z6886 u10 10),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R Z5117 u84 84) u106 106),Z1121,Z1121⟩,⟨(R u71 Z2022 71),(R Z6010 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7061 u10 10),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4182 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1366 u28 28),Z5261,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2274 107),Z6375,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3207 126),(R Z7169 u10 10),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u14 (R Z673 u10 10) 14) u30 30),Z4512,(R (R u14 (R Z673 u10 10) 14) u30 30),(R (R u14 (R Z673 u10 10) 14) u30 30)⟩,⟨Z1658,(R Z5502 u91 91),Z1658,Z1658⟩,⟨(R u107 Z2438 107),(R Z6736 u10 10),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3445,(R Z7479 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z7820,(R u65 Z34 65)⟩,⟨Z926,Z4833,Z926,Z926⟩,⟨Z1905,Z5749,Z1905,Z1905⟩,⟨Z2761,Z6919,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z306 7),Z3876,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5140 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6102 u10 10),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z7085 u10 10) u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4323 u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 Z1490 93),Z5293,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2319,(R Z6454 u28 28),Z2319,Z2319⟩,⟨(R u126 Z3291 126),Z7308,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4575 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5606,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2481,Z6786,Z2481,Z2481⟩,⟨Z3503,(R (R Z7526 u28 28) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4864 u106 106),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1946,(R Z5788 u106 106),Z1946,Z1946⟩,⟨(R u126 Z2807 126),Z6955,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z326 71),Z3998,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1194,(R Z5174 u84 84),Z1194,Z1194⟩,⟨(R u107 Z2220 107),(R Z6154 u10 10),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z3022 57),(R Z7107 u10 10),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z575,(R Z4429 u106 106),Z575,Z575⟩,⟨(R Z1579 u29 29),(R Z5441 u91 91),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u62 Z2351 62),(R (R Z6550 u28 28) u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3326,(R Z7338 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u14 Z772 14),Z4659,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5648,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u121 Z2547 121),Z6812,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,(R Z7578 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z163,Z3786,Z163,Z163⟩,⟨Z1088,(R Z5068 u84 84),Z1088,Z1088⟩,⟨(R Z1976 u104 104),Z5871,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2855 120),(R Z7041 u10 10),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4131 u84 84) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5221 u91 91),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2239 107),Z6270,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u116 Z3117 116),(R (R Z7140 u10 10) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z592,(R Z4474 u106 106),Z592,Z592⟩,⟨Z1634,(R (R Z5465 u91 91) u106 106),Z1634,Z1634⟩,⟨Z2409,(R Z6654 u104 104),Z2409,Z2409⟩,⟨Z3382,Z7408,Z3382,Z3382⟩⟩,⟨⟨(R Z810 u78 78),(R Z4751 u84 84),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1818,Z5680,Z1818,Z1818⟩,⟨(R Z2635 u52 52),(R (R Z6843 u28 28) u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3609,Z7614,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R (R Z7759 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R u50 (R u26 Z879 26) 50),Z4783,(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,⟨(R u116 Z1864 116),(R Z5716 u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2700 116),(R Z6890 u10 10),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z270,Z3858,Z270,Z270⟩,⟨Z1126,(R Z5123 u84 84),Z1126,Z1126⟩,⟨Z2035,(R Z6031 u10 10),Z2035,Z2035⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7069 u10 10),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4207,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u90 90) u91 91),Z5267,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u107 Z2278 107),Z6386,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3211,Z7209,Z3211,Z3211⟩⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),Z4535,(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,⟨(R u1 Z1668 1),Z5587,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2443,(R Z6740 u10 10),Z2443,Z2443⟩,⟨Z3452,(R Z7496 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,Z4841,Z940,Z940⟩,⟨Z1920,(R Z5764 u106 106),Z1920,Z1920⟩,⟨(R Z2769 u125 125),Z6926,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z312 7),Z3880,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1163 71),(R Z5147 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R Z6114 u10 10),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2953 121),(R Z7089 u10 10),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z520,(R (R Z4331 u91 91) u106 106),Z520,Z520⟩,⟨(R (R u93 Z1498 93) u125 125),Z5303,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2326,(R Z6474 u104 104),Z2326,Z2326⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7316,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4587 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,(R Z5613 u106 106),Z1723,Z1723⟩,⟨Z2493,(R Z6796 u28 28),Z2493,Z2493⟩,⟨Z3512,Z7539,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z4884,Z1046,Z1046⟩,⟨Z1955,Z5830,Z1955,Z1955⟩,⟨Z2825,Z6965,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R Z4011 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),(R Z5188 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2224 107),Z6182,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z3045 121),(R Z7117 u10 10),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z580,Z4441,Z580,Z580⟩,⟨Z1588,(R Z5447 u91 91),Z1588,Z1588⟩,⟨(R u62 Z2360 62),Z6578,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3339,(R Z7348 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z790,Z4670,Z790,Z790⟩,⟨Z1771,Z5655,Z1771,Z1771⟩,⟨(R Z2556 u114 114),Z6823,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3550,(R Z7588 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3803,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1101 u30 30),(R (R Z5089 u84 84) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1986 7),(R Z5958 u10 10),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2859 120),(R Z7045 u10 10),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4141 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5239,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2253,(R Z6310 u28 28),Z2253,Z2253⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7147 u10 10) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z596,Z4484,Z596,Z596⟩,⟨Z1642,(R (R Z5471 u91 91) u106 106),Z1642,Z1642⟩,⟨(R Z2423 u43 43),(R Z6678 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3388,Z7428,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),(R Z4757 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,Z5686,Z1823,Z1823⟩,⟨(R u116 Z2643 116),(R Z6851 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3615,Z7663,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R Z7718 u104 104),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4764 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,Z5698,Z1833,Z1833⟩,⟨(R u116 Z2648 116),(R Z6864 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z194,Z3818,Z194,Z194⟩,⟨Z1108,(R (R Z5095 u84 84) u91 91),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5978,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2865,(R Z7050 u10 10),Z2865,Z2865⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4150 u84 84) u106 106),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1352,Z5250,Z1352,Z1352⟩,⟨Z2258,Z6354,Z2258,Z2258⟩,⟨(R u126 Z3200 126),(R (R Z7158 u10 10) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4494,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1651,(R Z5486 u91 91),Z1651,Z1651⟩,⟨Z2430,(R Z6726 u104 104),Z2430,Z2430⟩,⟨Z3427,(R Z7446 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3679,Z7778,(R u65 Z27 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4806 u91 91),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1894,Z5731,Z1894,Z1894⟩,⟨Z2740,(R Z6895 u10 10),Z2740,Z2740⟩⟩,⟨⟨(R Z294 u78 78),Z3863,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1135 7),(R Z5130 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u56 56),(R Z6062 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2941 57),(R Z7075 u10 10),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),Z4235,(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R u93 Z1475 93),(R Z5275 u106 106),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2295,(R Z6410 u28 28),Z2295,Z2295⟩,⟨Z3254,(R Z7243 u104 104),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z713 7),Z4551,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z5594,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,(R Z6745 u10 10),Z2459,Z2459⟩,⟨Z3469,Z7516,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z4848,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1925,(R Z5772 u106 106),Z1925,Z1925⟩,⟨(R u62 Z2780 62),Z6947,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z318 71),Z3886,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R Z5155 u84 84) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2159 u10 10) u58 58),(R (R Z6130 u10 10) u28 28),(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R u121 Z2962 121),(R (R Z7097 u10 10) u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z551,(R Z4354 u91 91),Z551,Z551⟩,⟨Z1553,(R Z5431 u91 91),Z1553,Z1553⟩,⟨Z2339,Z6510,Z2339,Z2339⟩,⟨(R u126 Z3306 126),(R Z7327 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4636,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u50 Z1732 50),Z5628,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R Z2505 u104 104),Z6802,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3522,(R Z7547 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1058 93),(R (R Z5058 u84 84) u91 91),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1968,Z5845,Z1968,Z1968⟩,⟨(R Z2848 u56 56),(R Z6995 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4030,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1217 120),(R Z5211 u91 91),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2232 107),Z6210,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3071,(R Z7127 u10 10),Z3071,Z3071⟩⟩,⟨⟨Z585,Z4455,Z585,Z585⟩,⟨Z1606,(R (R Z5454 u91 91) u106 106),Z1606,Z1606⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6614,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3355,Z7387,Z3355,Z3355⟩⟩,⟨⟨Z803,Z4704,Z803,Z803⟩,⟨(R u107 Z1793 107),Z5662,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R u50 Z2584 50) u52 52) u58 58),Z6832,(R (R (R u50 Z2584 50) u52 52) u58 58),(R (R (R u50 Z2584 50) u52 52) u58 58)⟩,⟨Z3569,(R Z7593 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R Z7741 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z4772,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1848,Z5704,Z1848,Z1848⟩,⟨Z2656,(R Z6877 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R Z5101 u84 84) u91 91),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z5998,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2877,(R Z7056 u10 10),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z415 65),(R Z4171 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),Z5256,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2262,Z6366,Z2262,Z2262⟩,⟨(R u126 Z3204 126),(R (R Z7163 u10 10) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z647 u78 78),Z4508,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1655,(R Z5493 u91 91),Z1655,Z1655⟩,⟨(R u107 Z2434 107),(R Z6733 u10 10),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3434,Z7464,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R Z7803 u104 104),(R u65 Z31 65)⟩,⟨Z917,Z4826,Z917,Z917⟩,⟨Z1900,Z5743,Z1900,Z1900⟩,⟨Z2745,(R Z6900 u10 10),Z2745,Z2745⟩⟩,⟨⟨(R Z298 u78 78),Z3873,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1143 7),(R Z5136 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R Z6082 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),(R Z7081 u10 10),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,(R Z4319 u91 91),Z493,Z493⟩,⟨(R u93 Z1484 93),Z5288,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2313,(R Z6430 u104 104),Z2313,Z2313⟩,⟨(R Z3259 u125 125),Z7299,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4570 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z5600,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2477 u64 64),Z6767,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3498,(R Z7523 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,(R Z4860 u106 106),Z976,Z976⟩,⟨Z1939,(R Z5782 u106 106),Z1939,Z1939⟩,⟨(R u62 Z2792 62),Z6952,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3980 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1183,(R Z5170 u84 84),Z1183,Z1183⟩,⟨(R u107 Z2216 107),(R Z6139 u10 10),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3018,(R (R Z7102 u10 10) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4422,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1572,(R Z5436 u91 91),Z1572,Z1572⟩,⟨(R Z2346 u125 125),(R Z6538 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3321,Z7335,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z761 14),Z4654,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R (R Z1759 u106 106) u114 114),Z5636,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u57 (R u50 Z2512 50) 57),(R Z6808 u28 28),(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,⟨Z3530,(R Z7557 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z160,Z3782,Z160,Z160⟩,⟨Z1077,(R (R Z5063 u84 84) u106 106),Z1077,Z1077⟩,⟨(R Z1973 u104 104),Z5864,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 Z2852 120),(R Z7038 u10 10),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4046,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1228 120),(R Z5217 u91 91),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2236 107),Z6238,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z7132 u10 10) u28 28) u104 104),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z589,Z4469,Z589,Z589⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5460 u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6634 u104 104),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3373,Z7404,Z3373,Z3373⟩⟩,⟨⟨(R Z807 u78 78),Z4719,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u107 Z1805 107),(R Z5668 u106 106),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2626,Z6838,Z2626,Z2626⟩,⟨Z3575,(R Z7607 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R Z7745 u28 28),(R u1 Z18 1)⟩,⟨(R u50 (R u26 Z873 26) 50),Z4779,(R u50 (R u26 Z873 26) 50),(R u50 (R u26 Z873 26) 50)⟩,⟨(R u116 Z1858 116),(R Z5712 u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2665,(R Z6887 u10 10),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1123,(R Z5119 u84 84),Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z6014,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z7063 u10 10) u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4195 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1439,Z5263,Z1439,Z1439⟩,⟨(R u107 Z2275 107),Z6378,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3208 126),(R Z7192 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u14 (R Z674 u10 10) 14),(R Z4515 u106 106),(R u14 (R Z674 u10 10) 14),(R u14 (R Z674 u10 10) 14)⟩,⟨Z1659,(R Z5504 u91 91),Z1659,Z1659⟩,⟨(R u107 Z2439 107),(R Z6737 u10 10),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3446,(R Z7491 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3710,(R Z7823 u104 104),Z35⟩,⟨Z932,Z4836,Z932,Z932⟩,⟨Z1911,Z5752,Z1911,Z1911⟩,⟨Z2764,Z6920,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z308 7),Z3877,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),(R Z5143 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6103 u10 10),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2949 121),(R Z7086 u10 10),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4327 u91 91),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5294,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2320,Z6462,Z2320,Z2320⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7309,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4582 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R Z5609 u106 106),Z1712,Z1712⟩,⟨Z2484,(R Z6788 u104 104),Z2484,Z2484⟩,⟨Z3505,(R Z7527 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4866 u106 106),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1948,Z5819,Z1948,Z1948⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6956,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4002,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1196,(R Z5176 u84 84),Z1196,Z1196⟩,⟨(R u107 Z2221 107),(R Z6158 u10 10),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 Z3029 57),(R Z7110 u10 10),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z577,(R Z4430 u106 106),Z577,Z577⟩,⟨(R u93 Z1581 93),(R Z5443 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 Z2354 62),(R Z6554 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3328,Z7339,Z3328,Z3328⟩⟩,⟨⟨(R u14 Z774 14),Z4666,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5649,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u121 Z2548 121),(R Z6813 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,Z7581,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z164,Z3789,Z164,Z164⟩,⟨Z1089,(R Z5069 u84 84),Z1089,Z1089⟩,⟨Z1977,Z5899,Z1977,Z1977⟩,⟨(R u120 Z2856 120),(R Z7042 u10 10),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4138 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5235,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u107 Z2240 107),(R Z6274 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3120,(R Z7141 u10 10),Z3120,Z3120⟩⟩,⟨⟨Z593,(R Z4475 u106 106),Z593,Z593⟩,⟨Z1637,(R (R Z5466 u91 91) u106 106),Z1637,Z1637⟩,⟨Z2411,Z6658,Z2411,Z2411⟩,⟨Z3384,(R Z7413 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z811,(R (R Z4753 u84 84) u91 91),Z811,Z811⟩,⟨Z1819,Z5682,Z1819,Z1819⟩,⟨(R Z2637 u52 52),(R Z6844 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3610,(R Z7623 u104 104),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,Z7769,(R u65 Z22 65)⟩,⟨(R u50 (R u26 Z882 26) 50),(R Z4801 u91 91),(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,⟨(R Z1866 u104 104),Z5725,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6891 u10 10) u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z285,Z3859,Z285,Z285⟩,⟨Z1127,(R Z5125 u84 84),Z1127,Z1127⟩,⟨Z2041,Z6042,Z2041,Z2041⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z7071 u10 10),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4211,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5269 u106 106),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2285,Z6390,Z2285,Z2285⟩,⟨Z3231,Z7211,Z3231,Z3231⟩⟩,⟨⟨(R (R u14 (R Z678 u10 10) 14) u30 30),Z4539,(R (R u14 (R Z678 u10 10) 14) u30 30),(R (R u14 (R Z678 u10 10) 14) u30 30)⟩,⟨(R u1 Z1672 1),(R Z5588 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2444 107),(R Z6741 u10 10),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3454,Z7497,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,Z4842,Z943,Z943⟩,⟨Z1921,(R Z5766 u106 106),Z1921,Z1921⟩,⟨(R Z2770 u125 125),(R Z6927 u104 104),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z3881,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R (R Z5149 u84 84) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2138,(R Z6115 u10 10),Z2138,Z2138⟩,⟨(R u121 Z2955 121),(R (R Z7090 u10 10) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4339 u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5305,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2330,Z6478,Z2330,Z2330⟩,⟨(R u126 Z3302 126),Z7319,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4623,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u50 Z1724 50),(R Z5615 u106 106),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R Z2501 u104 104),Z6798,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3515,Z7540,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1047 u29 29),Z4887,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1956,Z5831,Z1956,Z1956⟩,⟨Z2836,Z6976,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z331 71),Z4018,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),(R Z5189 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2225 107),Z6190,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7118 u10 10) u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z581,Z4442,Z581,Z581⟩,⟨Z1589,(R Z5449 u91 91),Z1589,Z1589⟩,⟨(R u62 Z2362 62),(R Z6582 u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3341,Z7349,Z3341,Z3341⟩⟩,⟨⟨Z791,Z4671,Z791,Z791⟩,⟨(R Z1787 u43 43),Z5656,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u50 Z2566 50),(R Z6824 u104 104),(R u50 Z2566 50),(R u50 Z2566 50)⟩,⟨Z3563,(R Z7589 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z189,Z3805,Z189,Z189⟩,⟨(R Z1102 u30 30),(R (R Z5090 u84 84) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1987 7),Z5962,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2860 120),(R Z7046 u10 10),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4142 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5243,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2254,Z6318,Z2254,Z2254⟩,⟨(R u62 Z3181 62),(R Z7148 u10 10),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z597,Z4485,Z597,Z597⟩,⟨Z1643,(R (R Z5472 u91 91) u106 106),Z1643,Z1643⟩,⟨(R Z2426 u43 43),(R Z6686 u104 104),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3390,Z7436,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4758 u84 84) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1825,Z5688,Z1825,Z1825⟩,⟨(R u116 Z2644 116),Z6852,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3616,(R Z7673 u104 104),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42283 ok42283)
