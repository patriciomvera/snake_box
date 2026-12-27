import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s41101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 999883785980543002) (lf 57349)) (node (lf 14966579355) (lf 1035937872303685643) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744801) (lf 9150566939844758159404) (lf 141300197744801) (lf 141300197744801)) (node (lf 13134604257418382426180) (lf 7010438362724686807048) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 9740205152083120300038) (lf 3391869) (lf 855785095410728998) (lf 9740205152083120300038)) (node (lf 125355399856260) (lf 6862963500321660567580) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 837769592020877366) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735119) (lf 8191291192222633558024) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731940489) (lf 109955994943499) (lf 7674737351848366751806) (lf 9731940489)) (node (lf 4228243495) (lf 1026906485403975708) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 8412697184591615311930) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007675) (lf 7305766414088694906892) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707987) (lf 837769590141796363) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184567) (lf 1008926169741606952) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869853) (lf 1117012562409111638) (lf 6241869853) (lf 6241869853)) (node (lf 3440925) (lf 6125057705276382412822) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204357) (lf 3277145) (lf 8191210140623480274976) (lf 1204357)) (node (lf 106113677910173) (lf 8456421387) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 1026920777309929524) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 720650713075810312) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9887580933094851559428) (lf 100064618266635) (lf 7674737338654227218470) (lf 9887580933094851559428)) (node (lf 1035927981061849222) (lf 1116978477548339228) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044945627757707400) (lf 8043681236124437119030) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 974931) (lf 7231790286609372577804) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 94561490010123) (lf 936856480538820676) (lf 14161191059)) (node (lf 368657) (lf 102258474123304) (lf 368657) (lf 368657)) (node (lf 1728707) (lf 8265042170506912530496) (lf 1728707) (lf 1728707)) (node (lf 3162371) (lf 8191291194421656813580) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 864793387331960843) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276699) (lf 900814488306352172) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658223678075989245982) (lf 9150612001129799385178) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162411) (lf 7674701301061115166742) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 127554086961184) (lf 2483101701)) (node (lf 2617548835) (lf 1035951068658057312) (lf 2617548835) (lf 2617548835)) (node (lf 15369576645) (lf 1035933474257109044) (lf 15369576645) (lf 15369576645)) (node (lf 131407143297191) (lf 747672310840082440) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253963) (lf 819740897712504843) (lf 882809992917844030) (lf 253963)) (node (lf 102815948431523) (lf 837755301054070812) (lf 102815948431523) (lf 102815948431523)) (node (lf 13624713357) (lf 981884782781349942) (lf 13624713357) (lf 13624713357)) (node (lf 958517) (lf 7453178237092054122508) (lf 958517) (lf 958517))) (node (node (lf 1237015) (lf 1116987274916986924) (lf 8781650087062056714310) (lf 1237015)) (node (lf 29140480991253) (lf 1026920777309929512) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 8412724209487914467392) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 828753600833699860) (lf 3260681) (lf 3260681))) (node (node (lf 10478164982626875768844) (lf 900825487919087680) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 35738356244535) (lf 819749698637578284) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332555800609) (lf 74774643146760) (lf 53332555800609) (lf 53332555800609)) (node (lf 3424565) (lf 936831191771381782) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 999900283352629284) (lf 13221798021)) (node (lf 29139809902627) (lf 136347898544139) (lf 29139809902627) (lf 29139809902627)) (node (lf 98531217821735768159698950) (lf 1008926169741606964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093896) (lf 8191210127429340741640) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695879) (lf 85770967695388) (lf 127556637884486) (lf 1695879)) (node (lf 95119232770189) (lf 1008892084881113116) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 9150449853951027707962) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 828753600296828940) (lf 2039929) (lf 2039929))) (node (node (lf 12416376969) (lf 119856096297012) (lf 12416376969) (lf 12416376969)) (node (lf 101717107859607) (lf 1035933474257109032) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278171) (lf 8412697192288196706376) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195157) (lf 7674755343157132083220) (lf 3195157) (lf 3195157))) (node (node (lf 2214846491) (lf 1116998269764829248) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372719) (lf 900814489246040108) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589553824) (lf 7453115184498247565320) (lf 140752589553824) (lf 140752589553824)) (node (lf 3350935) (lf 828755800259641370) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3244363) (lf 8191093047033168429088) (lf 548869)) (node (lf 8191210140627843104918) (lf 109960223506504) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620231151776) (lf 9150593961442522431532) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13134604257418382180388) (lf 675614716802023432) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 900799099506311300) (lf 3506557) (lf 936849888703545382) (lf 900799099506311300)) (node (lf 56628003282983) (lf 8412490002516081475612) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912455614661) (lf 8486340043499488362550) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503584176538181550126) (lf 127552476348424) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14026940553) (lf 119852807553035) (lf 909831584239665214) (lf 14026940553)) (node (lf 12819226795) (lf 819749693805658152) (lf 12819226795) (lf 12819226795)) (node (lf 15101206729) (lf 8412724206189379584058) (lf 15101206729) (lf 15101206729)) (node (lf 893021) (lf 882782498684698636) (lf 893021) (lf 893021))) (node (node (lf 87421711769747) (lf 900819990360948790) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 119855223881768) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 1117015860944044118) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 1044925283570057238) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204359) (lf 3440987) (lf 882793493800976416) (lf 1204359)) (node (lf 123708011454623) (lf 1008926172627337306) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 864793387331960884) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 7231862342004387381256) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 95117487743109) (lf 123154362793995) (lf 936839987864404006) (lf 95117487743109)) (node (lf 22542605918217) (lf 7379517370382741323804) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486230763019452426) (lf 9150485880549023481910) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 811059) (lf 666609716570521612) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 864785690750451723) (lf 999906875724726340) (lf 12013756563)) (node (lf 11215908652483279650832) (lf 119852807651368) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 14161584277) (lf 900825487046672448) (lf 14161584277) (lf 14161584277)) (node (lf 3252619) (lf 8781650055176219508748) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 981886982408585274) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844221082) (lf 1026915279751774252) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1008928926708908190) (lf 1117012562812010586) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 8781505945485701529622) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 7305658340891777351716) (lf 4630618117)) (node (lf 6644097059) (lf 123154363039840) (lf 6644097059) (lf 6644097059)) (node (lf 1613957) (lf 981894675969933364) (lf 1613957) (lf 1613957)) (node (lf 8781695141208057757862) (lf 855785093397463048) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647215) (lf 900805692213133323) (lf 104465953390654) (lf 647215)) (node (lf 12550791339) (lf 8265006121918684200988) (lf 12550791339) (lf 12550791339)) (node (lf 13960298636) (lf 8486529194683838267446) (lf 13960298636) (lf 13960298636)) (node (lf 8121147479) (lf 7674566187574735667212) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777044238822162438) (lf 100059182432267) (lf 999913472794493008) (lf 10256777044238822162438)) (node (lf 1387172460461588500) (lf 900822184887795752) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 103367511432038389123694614) (lf 9150611986836148224064) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195149) (lf 7453250299084138692628) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186389) (lf 981890280943468608) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356211743) (lf 8264979109117012951084) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517664) (lf 127554355683364) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408183) (lf 127553415872534) (lf 3408183) (lf 3408183)))) (node (node (node (lf 319495) (lf 3539315) (lf 8191210142822503530532) (lf 319495)) (node (lf 55528357437477) (lf 819740897712603164) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 119855223881780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15235375275) (lf 882780299661443080) (lf 15235375275) (lf 15235375275))) (node (node (lf 7600842271574581133446) (lf 94567328481320) (lf 127556906319946) (lf 7600842271574581133446)) (node (lf 95119165653132) (lf 85770363387932) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966989007) (lf 8265042167208377647162) (lf 14966989007) (lf 14966989007)) (node (lf 206716307144792) (lf 8191102043237306908684) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12416458889) (lf 123154631229492) (lf 12416458889) (lf 12416458889)) (node (lf 105015642841239) (lf 981894675969933352) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357961242) (lf 8412724213885960978504) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 8781587009179482718228) (lf 3211543) (lf 3211543))) (node (node (lf 2080595991) (lf 109956934729735) (lf 2080595991) (lf 2080595991)) (node (lf 7084410014100092207262) (lf 8486403088396713525292) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504023779) (lf 5534689829625983565832) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 8191120065332397817882) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286731) (lf 3244369) (lf 747685504979615776) (lf 286731)) (node (lf 53330676293649) (lf 123154362794070) (lf 53330676293649) (lf 53330676293649)) (node (lf 4765294659) (lf 1026915281496997932) (lf 4765294659) (lf 4765294659)) (node (lf 127558718603460) (lf 7305604282303086018568) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 352267) (lf 3408255) (lf 1071957877524906022) (lf 352267)) (node (lf 88859811084653856798556166) (lf 837755296490618908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 864791189785149494) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976913) (lf 5534689831825006821388) (lf 7449976913) (lf 7449976913))) (node (node (lf 1543675923) (lf 125353654517800) (lf 127556100227134) (lf 1543675923)) (node (lf 16040583343) (lf 94563771711528) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 8486529196882861523002) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 69826438225983) (lf 891789697939456012) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120407060603027) (lf 1008906378532012043) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751532957843482) (lf 123153758814248) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909938767) (lf 125352782102614) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195173) (lf 8191102048734865047574) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3244383) (lf 8191246169420499304480) (lf 1335435)) (node (lf 106113677893777) (lf 1117012563415990362) (lf 106113677893777) (lf 106113677893777)) (node (lf 1459221259681833026) (lf 1035930175722176564) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 135805324288199) (lf 738665111585325064) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293049477) (lf 85764591550471) (lf 1044957170481479718) (lf 95118293049477)) (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 1026920777310191670) (lf 1695947) (lf 1695947)) (node (lf 2023635) (lf 7010438364923710062604) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465171) (lf 981879282806915083) (lf 936857580050448454) (lf 29139004465171)) (node (lf 3557187603) (lf 136347495333928) (lf 3557187603) (lf 3557187603)) (node (lf 14094467220) (lf 1035933474257289280) (lf 14094467220) (lf 14094467220)) (node (lf 3350935) (lf 8191029990041315360788) (lf 3350935) (lf 3350935))) (node (node (lf 51129237069837) (lf 1026922976333217803) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953559227) (lf 6863008545114027376684) (lf 12953559227) (lf 12953559227)) (node (lf 122610177917086) (lf 9150621011627589025888) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457325) (lf 8191237156723686408214) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3424615) (lf 7305676355290286866468) (lf 10000343173)) (node (lf 15235063971) (lf 125352782102539) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 1117002666804314164) (lf 47833655337027) (lf 47833655337027)) (node (lf 136904835916005) (lf 101164197281800) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302673) (lf 981870490002604060) (lf 891820490707484740) (lf 1302673)) (node (lf 3020251173) (lf 864776898818342940) (lf 3020251173) (lf 3020251173)) (node (lf 5436465227) (lf 1035927978309894198) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 6272631652368769122316) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282224791) (lf 105557411659787) (lf 127558247759960) (lf 12282224791)) (node (lf 65424633159703) (lf 1026922976333217832) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769417) (lf 1116998269160849472) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 7305793440084505690132) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 1008911876090232843) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823216705591) (lf 7379562415175108132908) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490641) (lf 5460866824533992112136) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 6272613645666841002010) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 3424633) (lf 1044943976207532068) (lf 1368199)) (node (lf 55528894275589) (lf 85767678656540) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 123153758814260) (lf 1646665) (lf 1646665)) (node (lf 15168258218) (lf 7674737322161552801800) (lf 15168258218) (lf 15168258218))) (node (node (lf 139277) (lf 100059182333963) (lf 1071971072872398928) (lf 139277)) (node (lf 1433647) (lf 9150566931048665137180) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 900822188511789114) (lf 16040714443) (lf 16040714443)) (node (lf 141303956185273) (lf 7453250294686092181516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165137297544) (lf 126450682724363) (lf 101165137297544) (lf 101165137297544)) (node (lf 135802505322647) (lf 1117002666804314152) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 8486529204579442917448) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 7010456384819777716246) (lf 3326231) (lf 3326231))) (node (node (lf 6375596055) (lf 981894678989979720) (lf 6375596055) (lf 6375596055)) (node (lf 864796144030826654) (lf 1008900880974135340) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892579) (lf 7305577260705321746440) (lf 1892579) (lf 1892579)) (node (lf 3227973) (lf 127555698114586) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 127555698163744) (lf 548899)) (node (lf 87046201075363972919820304) (lf 126450683002891) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6644359235) (lf 864791188308672564) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 6051252706886319079432) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 3539327) (lf 1044939578295173158) (lf 1400971)) (node (lf 127005338427555) (lf 981870486713958428) (lf 127005338427555) (lf 127005338427555)) (node (lf 128106595131529) (lf 8486367065097252634678) (lf 128106595131529) (lf 128106595131529)) (node (lf 202317522370640) (lf 6124985642184786214924) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 5570224147) (lf 136348502523944) (lf 7674737355146901635140) (lf 5570224147)) (node (lf 532527) (lf 1035922479140667432) (lf 532527) (lf 532527)) (node (lf 5839151123) (lf 1035930177333149754) (lf 5839151123) (lf 5839151123)) (node (lf 17249018081) (lf 909804096448970764) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073868947) (lf 1116992772206690358) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559963) (lf 136347898544168) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418639) (lf 8412724223781565628506) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 101165136805910) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 3375457) (lf 8191291205416773091360) (lf 1597603)) (node (lf 15101075617) (lf 119855223881739) (lf 15101075617) (lf 15101075617)) (node (lf 1614019) (lf 105558888153140) (lf 1614019) (lf 1614019)) (node (lf 131407143526567) (lf 828753600028393480) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 6346382602072256233604) (lf 85770967089180) (lf 999900283755282474) (lf 6346382602072256233604)) (node (lf 10994520702000933650442) (lf 8043618171436002656284) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698537163) (lf 8265123229802647207990) (lf 14698537163) (lf 14698537163)) (node (lf 1728691) (lf 675616915825278988) (lf 1728691) (lf 1728691))) (node (node (lf 10537312389) (lf 1026915279751708683) (lf 999907975236354118) (lf 10537312389)) (node (lf 12282388627) (lf 900819985864507432) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 8412697187890150195264) (lf 52232775720983) (lf 52232775720983)) (node (lf 3383707) (lf 7305631310497920057364) (lf 3383707) (lf 3383707))) (node (node (lf 85837127537679366701088780) (lf 1116994970222805003) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559197) (lf 8043600165833586163756) (lf 12953559197) (lf 12953559197)) (node (lf 53332690051105) (lf 1035953267077333092) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260721) (lf 891795195497594902) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 855785095276511268) (lf 11074117765)) (node (lf 12013887651) (lf 126452897923174) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 125351037157428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020816129425608) (lf 7231979435594699227144) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433739) (lf 1035913683047514123) (lf 127556503666756) (lf 1433739)) (node (lf 3020201997) (lf 8486403079600620503068) (lf 3020201997) (lf 3020201997)) (node (lf 5302214727) (lf 8043645209526441345082) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 738667310608580620) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659209) (lf 9060401204) (lf 10134659209) (lf 10134659209)) (node (lf 101717107957911) (lf 105558888153128) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248956297288) (lf 1035937872303800392) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3260687) (lf 7674737328758622568468) (lf 3260687) (lf 3260687))) (node (node (lf 846764701413228684) (lf 1026926277485690944) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 96114251522628260181950494) (lf 8412580083304722071596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140752589668560) (lf 6124949611188743929864) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522875) (lf 8191093043734633545754) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 999889283538681892) (lf 9740061023700435124228)) (node (lf 125905692565637) (lf 1116978477548240924) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 126452293746740) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693613) (lf 7674755336560062316552) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957257) (lf 105557411561483) (lf 127558248497246) (lf 5435957257)) (node (lf 909359) (lf 9150593952646429409308) (lf 909359) (lf 909359)) (node (lf 1712209) (lf 1035930175722405946) (lf 1712209) (lf 1712209)) (node (lf 136905708339384) (lf 936849886958714892) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 32437673631771) (lf 136348770959412) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076626847213796245654) (lf 125351037157416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489244826) (lf 1035937873914544200) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277083) (lf 7305631311597431685142) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 1026930675263766600) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 94566456410156) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859747) (lf 5903633718300100444168) (lf 1859747) (lf 1859747)) (node (lf 3211591) (lf 7674737332057157451802) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3408201) (lf 8781650062872800903194) (lf 90117)) (node (lf 12819095703) (lf 1035937874786959432) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171361) (lf 981879285223211052) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134604257418382426148) (lf 7231799291609604079624) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 9731907717) (lf 3416479) (lf 882806693175001126) (lf 9731907717)) (node (lf 1026915284114751620) (lf 7084324429206577840156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 8043618185729653817398) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735087) (lf 1044949471886704648) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 109960491499560) (lf 891817185730150462) (lf 10805715085)) (node (lf 7449468967) (lf 9150620974244193681436) (lf 7449468967) (lf 7449468967)) (node (lf 14027448521) (lf 8486484160886587736122) (lf 14027448521) (lf 14027448521)) (node (lf 1007725) (lf 7453340366678639755276) (lf 1007725) (lf 1007725))) (node (node (lf 85231410240267290920763402) (lf 864791193073483830) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622839) (lf 1026940568519524392) (lf 16711622839) (lf 16711622839)) (node (lf 6510321693) (lf 119855223881814) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 7305649325995941199894) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335429) (lf 3342681) (lf 1044939577892519968) (lf 1335429)) (node (lf 123705863954589) (lf 9329164374) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624729795) (lf 1035927976698888244) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 1044923083607244808) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9887652990688889487364) (lf 102263641554955) (lf 891803991590617126) (lf 9887652990688889487364)) (node (lf 1035927981531652230) (lf 85770363109404) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044949476249747592) (lf 8265042165009354391606) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 974899) (lf 7305577262904345001996) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 819749693805658123) (lf 8191291225207982391364) (lf 10403111059)) (node (lf 532521) (lf 105557411659816) (lf 532521) (lf 532521)) (node (lf 1728659) (lf 8412616123096857378880) (lf 1728659) (lf 1728659)) (node (lf 3187075) (lf 999876089399148556) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539877081226) (lf 900822184887795723) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 94563771777068) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 1026940570264436826) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 855766398478565398) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 1071944679627096096) (lf 4630585349)) (node (lf 2885984291) (lf 1035951066443415563) (lf 2885984291) (lf 2885984291)) (node (lf 13490495621) (lf 1116998268757737524) (lf 13490495621) (lf 13490495621)) (node (lf 135805189808295) (lf 8191102041038283653128) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385035) (lf 837755301658050588) (lf 891817192172601406) (lf 385035)) (node (lf 11611234467) (lf 7379562406379015110684) (lf 11611234467) (lf 11611234467)) (node (lf 14027366541) (lf 8412724203990356328502) (lf 14027366541) (lf 14027366541)) (node (lf 2023543) (lf 8191048000041778364428) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 94567060717612) (lf 1071984267951456326) (lf 47832447049751)) (node (lf 1387172460461703204) (lf 1116992771199516712) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232641372183) (lf 9150593972437638709312) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 7305658332095684329492) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397525) (lf 105562176667712) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244527) (lf 7084387488397454164012) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332555735073) (lf 74775045799944) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473717) (lf 8191291199919214952470) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1105927) (lf 3359091) (lf 127555698196516) (lf 1105927)) (node (lf 29140078338083) (lf 136348771008632) (lf 29140078338083) (lf 29140078338083)) (node (lf 113812943986883) (lf 1026940568519524404) (lf 113812943986883) (lf 113812943986883)) (node (lf 136355080077512) (lf 1044939576281907208) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433759) (lf 85770362912779) (lf 1071965575314260038) (lf 1433759)) (node (lf 103915460059277) (lf 1026906483659030556) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 864793391492759610) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583256) (lf 7305658327697637818380) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805747849) (lf 123151745187847) (lf 10805747849) (lf 10805747849)) (node (lf 135802102669479) (lf 1116998268757737512) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905995) (lf 8486484168583169130568) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 936830092259754004) (lf 3227925) (lf 3227925))) (node (node (lf 2214846487) (lf 1116998268757737483) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372703) (lf 8043681230626878980140) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 7674476113383164837896) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 7453250302382673575962) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 828753601639006240) (lf 155655)) (node (lf 1318945) (lf 109960491941960) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119008) (lf 1008900882987483180) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108474425509) (lf 8191029983444245594120) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1138699) (lf 3539325) (lf 101166210547750) (lf 1138699)) (node (lf 56628540153895) (lf 9150359765465805717532) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595147973) (lf 9150422830154240180278) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911055) (lf 1071931485487562760) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 123154362794024) (lf 936853182003937342) (lf 14027071633)) (node (lf 16040452267) (lf 837764092583575592) (lf 16040452267) (lf 16040452267)) (node (lf 14027399313) (lf 8486511182484352008250) (lf 14027399313) (lf 14027399313)) (node (lf 1711434936395595868) (lf 8781532961585907662860) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 102815008792731) (lf 100064618528822) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 1026943867054456872) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001999) (lf 123153758814294) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244321) (lf 828753600967917590) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335431) (lf 3490139) (lf 8191237162221244547104) (lf 1335431)) (node (lf 10805813393) (lf 1026940568519524363) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 900822184887795764) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 7305649318299359805448) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95118293082253) (lf 126452897726475) (lf 999890383050309670) (lf 95118293082253)) (node (lf 2751782921) (lf 8043600157037493141532) (lf 2751782921) (lf 2751782921)) (node (lf 1486237360290619402) (lf 900819989488533558) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 679987) (lf 8191020978444014092300) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 94567060389932) (lf 127556502880324) (lf 14161240211)) (node (lf 1466419) (lf 123151745187880) (lf 1466419) (lf 1466419)) (node (lf 1720516) (lf 981890277923536960) (lf 1720516) (lf 1720516)) (node (lf 3285391) (lf 7305586274501646270484) (lf 3285391) (lf 3285391))) (node (node (lf 51129505521691) (lf 981886979388424203) (lf 51129505521691) (lf 51129505521691)) (node (lf 855787295844155546) (lf 1035922479140732972) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123160269373598) (lf 8486529217773582450784) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326251) (lf 7305793441184017317910) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 747687704002871332) (lf 2483200005)) (node (lf 11208532131) (lf 123153758814219) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 1008916274136809524) (lf 15369543813) (lf 15369543813)) (node (lf 9076843046387410583718) (lf 882806691161735176) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044590002182) (lf 85770967367708) (lf 999903583229689918) (lf 81605370723245044590002182)) (node (lf 12550758563) (lf 8412580074508629049372) (lf 12550758563) (lf 12550758563)) (node (lf 13557596300) (lf 9150611981338590085174) (lf 13557596300) (lf 13557596300)) (node (lf 8121147447) (lf 720652912099065868) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044239291965446) (lf 102263641554996) (lf 127557308186704) (lf 10256777044239291965446)) (node (lf 1499191) (lf 102260353220648) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 1026926276613275712) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 127555698065428) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 981890277923356683) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823350956087) (lf 8412553061706957799468) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600452128) (lf 12348989528) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424567) (lf 1071939182068957206) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3252619) (lf 7674737337554715590692) (lf 581639)) (node (lf 55528894308389) (lf 837755296490520604) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035937878814244998) (lf 1026943867054456884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15973761226) (lf 8191237149027105013768) (lf 15973761226) (lf 15973761226))) (node (node (lf 1187857) (lf 9060122664) (lf 114361558040656) (lf 1187857)) (node (lf 103365704237196) (lf 8265123215508996046876) (lf 103365704237196) (lf 103365704237196)) (node (lf 16040730831) (lf 8412616119798322495546) (lf 16040730831) (lf 16040730831)) (node (lf 141303956300009) (lf 828755799320117260) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 828750302433935496) (lf 125351036878859) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 100617327796375) (lf 1008916274136809512) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 8486511190180933402696) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227927) (lf 999880487445659668) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 109960223178824) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299327662) (lf 9150485875051465343020) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1876195) (lf 5903624711100845686792) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 909828290133966874) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 828755800662294560) (lf 548875)) (node (lf 10625612834976808796176) (lf 123151745466379) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033730115) (lf 9150620983040286703660) (lf 5033730115) (lf 5033730115)) (node (lf 127558718603428) (lf 7674539163777948139528) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 614411) (lf 3441023) (lf 7674701309857208188966) (lf 614411)) (node (lf 88859811120685952419553286) (lf 864776894657495068) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128106595147913) (lf 8043645207327418089526) (lf 128106595147913) (lf 128106595147913)) (node (lf 909421) (lf 5682263784414951669772) (lf 909421) (lf 909421))) (node (node (lf 1812111379) (lf 126452897726504) (lf 1071961172301512766) (lf 1812111379)) (node (lf 3154485289) (lf 981879282806915112) (lf 3154485289) (lf 3154485289)) (node (lf 1728595) (lf 9150611983537613340730) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529118) (lf 8191246158425383026700) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120409073885339) (lf 1026920779659116598) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104749883086422042) (lf 1117018059967332392) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451415) (lf 1117019159478976598) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 855785094336987158) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3277151) (lf 1044943975939096608) (lf 1597579)) (node (lf 123705863938193) (lf 1117012562409111563) (lf 123705863938193) (lf 123705863938193)) (node (lf 1459205866317692932) (lf 1116994970222805044) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 135805324288167) (lf 8191093033839028895752) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10537246853) (lf 85770966990876) (lf 909828291207708714) (lf 10537246853)) (node (lf 90067113590792198824411146) (lf 819740902544556060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504387) (lf 1035927976699150390) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 7305586270103599759372) (lf 2023603) (lf 2023603))) (node (node (lf 1243008891726479364) (lf 981879286095626284) (lf 8191291226307494019142) (lf 1243008891726479364)) (node (lf 3959873587) (lf 8456142888) (lf 3959873587) (lf 3959873587)) (node (lf 1605780) (lf 1116998268757917760) (lf 1605780) (lf 1605780)) (node (lf 3449251) (lf 7010456383720266088468) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 1035930177937129530) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107373) (lf 7084369473998944649260) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 1035951068054077536) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 8781532967083465801750) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 7453250307880231714852) (lf 11074084997)) (node (lf 11476983971) (lf 1117019160485757030) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 109959619084340) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608659657) (lf 999900281473581064) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433745) (lf 1008892084880637963) (lf 936856486981271620) (lf 1433745)) (node (lf 3020251149) (lf 8043681221830785957916) (lf 3020251149) (lf 3020251149)) (node (lf 5436465223) (lf 1116992771602710582) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 828752500785184780) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 105562444922932) (lf 130857453863000) (lf 100615985488019)) (node (lf 11437512784544503578662) (lf 1116994970222805032) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549291054346977352) (lf 981894675970048072) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3162383) (lf 7674728321559367811092) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 1026926274868150279) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823216705583) (lf 864785692227010604) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025113761) (lf 5534653800828964536328) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 7010483408616565243930) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1630343) (lf 3449251) (lf 909817290588504100) (lf 1630343)) (node (lf 88253503491431971867082756) (lf 981870486713860124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453701) (lf 1117018059967332404) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857051963562) (lf 891787498916200456) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5435957261) (lf 102263641554984) (lf 122058139484248) (lf 5435957261)) (node (lf 385067) (lf 981870489130188828) (lf 385067) (lf 385067)) (node (lf 14966972615) (lf 981886979388653626) (lf 14966972615) (lf 14966972615)) (node (lf 140754200477928) (lf 765688908372852748) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 101165808402568) (lf 136347495333895) (lf 101165808402568) (lf 101165808402568)) (node (lf 7010591510958326464662) (lf 109959619084328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 9150611991234194735176) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 7674539171474529533974) (lf 3162395) (lf 3162395))) (node (node (lf 6375858207) (lf 981894675969933323) (lf 6375858207) (lf 6375858207)) (node (lf 860289795624386718) (lf 1026915279752052780) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007363) (lf 7674512142180183867400) (lf 15504007363) (lf 15504007363)) (node (lf 3260741) (lf 855768597501820954) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 7305766425083811184672) (lf 77978150488493595035746308)) (node (lf 10625756967207516225552) (lf 126453166162006) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13356277955) (lf 900819985864507444) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 6125039683181291503624) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1663115) (lf 85770966892555) (lf 7305793449980110340134) (lf 1663115)) (node (lf 127005875298467) (lf 1008892084880834588) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035209) (lf 9150449851752004452406) (lf 128107132035209) (lf 128107132035209)) (node (lf 958515) (lf 6272559594774731063308) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 136347495235595) (lf 891820484265033796) (lf 10134659219)) (node (lf 4362444841) (lf 1116987273641295912) (lf 4362444841) (lf 4362444841)) (node (lf 6107586627) (lf 1116994970625966138) (lf 6107586627) (lf 6107586627)) (node (lf 17249018049) (lf 8191264172823892541452) (lf 17249018049) (lf 17249018049))) (node (node (lf 6862900449933387776138) (lf 1116992771199516683) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399648923) (lf 819749693805723692) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364418591) (lf 8486511200076538052698) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309863) (lf 999900282413105174) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 1044949473497317408) (lf 7158066364012550996100)) (node (lf 123708011454609) (lf 119856096591962) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369543875) (lf 981890277923356724) (lf 15369543875) (lf 15369543875)) (node (lf 127008828350631) (lf 7231871349203642138632) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 85765396856843) (lf 127555698245674) (lf 253969)) (node (lf 96218878664867) (lf 8264979100320919928860) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698504387) (lf 8412697182392592056374) (lf 14698504387) (lf 14698504387)) (node (lf 135255098540210) (lf 8781325796003048243212) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1286293) (lf 1035922481355735084) (lf 127556637098054) (lf 1286293)) (node (lf 12550824099) (lf 100061329932328) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 8486484164185122619456) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 7674566191972782178324) (lf 3178761) (lf 3178761))) (node (node (lf 10478164982626875818004) (lf 102263642112058) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12684992669) (lf 8264961094718503436332) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 1117018060370149476) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 8191246163922941165590) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 891813892295540772) (lf 13221601413)) (node (lf 15235113123) (lf 126452293746699) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 126450683002932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093924) (lf 7305766411889671651336) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695883) (lf 1116978477548142599) (lf 936857586492899398) (lf 1695883)) (node (lf 7315234853) (lf 9150485866255372320796) (lf 7315234853) (lf 7315234853)) (node (lf 6375989323) (lf 8265006138411358617658) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 8191093036038052151308) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376981) (lf 5771788299) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091751) (lf 981890277923356712) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 1117002666804428872) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 891794095985967124) (lf 3293455) (lf 3293455))) (node (node (lf 846763051944411276) (lf 1035933476472012864) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691405495) (lf 8486367059599694495788) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709957996704) (lf 6272523563778688778248) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244351) (lf 6272640667264605274138) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 127554355396644) (lf 9740205138888510980100)) (node (lf 94569074278532) (lf 85770363011100) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 136347898544180) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 909801897425715208) (lf 1957999) (lf 1957999))) (node (node (lf 270353) (lf 105562444922920) (lf 7305793463174249873470) (lf 270353)) (node (lf 3154468903) (lf 1008892086894460956) (lf 3154468903) (lf 3154468903)) (node (lf 5436465225) (lf 1116994970223034426) (lf 5436465225) (lf 5436465225)) (node (lf 140754200363192) (lf 101164465717260) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 32437539397651) (lf 9060728884) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076653869361651826838) (lf 126450683002920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489179290) (lf 1117002667207360584) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293467) (lf 7674566193072293806102) (lf 3293467) (lf 3293467))) (node (node (lf 14966595743) (lf 1026930672914726923) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421881) (lf 8265123224305089069100) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876069) (lf 6051207670890045292552) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 891797394520850458) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 7305649331493499338784) (lf 155653)) (node (lf 14966579351) (lf 1117002667811340360) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118368) (lf 8412724198492798189612) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134604253569890156580) (lf 7305586267904576503816) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 13490004101) (lf 3441021) (lf 891813892429758502) (lf 13490004101)) (node (lf 125355869642884) (lf 7379472334386467536924) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852041) (lf 8264979114614571089974) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291535) (lf 8781587002582412951560) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940557) (lf 9060401192) (lf 8191246185913173721150) (lf 14026940557)) (node (lf 7449600047) (lf 1116978477951549468) (lf 7449600047) (lf 7449600047)) (node (lf 15101206735) (lf 9150566947541339553850) (lf 15101206735) (lf 15101206735)) (node (lf 1007709) (lf 8191210129628363997196) (lf 1007709) (lf 1007709))) (node (node (lf 85232590831888008332066826) (lf 864791188308672523) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 1035947767908483112) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 1026943867054456918) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 738672808166719510) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597573) (lf 3359067) (lf 7305793446681575456800) (lf 1597573)) (node (lf 12953329823) (lf 1008926169741606919) (lf 12953329823) (lf 12953329823)) (node (lf 14161600707) (lf 1116992771199516724) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 6272631650169745866760) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9887652997286160605194) (lf 105562176487435) (lf 8191246172719034187814) (lf 9887652997286160605194)) (node (lf 8486322024707295297670) (lf 6863008536317934354460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249731208) (lf 8412616117599299239990) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1007715) (lf 7453151215494289850380) (lf 1007715) (lf 1007715))) (node (node (lf 12013723795) (lf 837764092583575563) (lf 1044949475913236548) (lf 12013723795)) (node (lf 335889) (lf 109955995041832) (lf 335889) (lf 335889)) (node (lf 14698569923) (lf 8486403099391829803072) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 127552744783884) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 102263641784378) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 981879282806980652) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195679) (lf 9150621008329054142554) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244331) (lf 8191210135125922136086) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 1071984265401319456) (lf 1409392645)) (node (lf 2886000675) (lf 1117015861950873696) (lf 2886000675) (lf 2886000675)) (node (lf 15369576645) (lf 105561572507700) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 1044926382142177288) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385055) (lf 837755296490422283) (lf 909831590682116158) (lf 385055)) (node (lf 12550774955) (lf 864776896133988380) (lf 12550774955) (lf 12550774955)) (node (lf 13960298692) (lf 9150593966940080570422) (lf 13960298692) (lf 13960298692)) (node (lf 8523817079) (lf 8781343810401557757964) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632915856606773254) (lf 94566456066059) (lf 999910174259609674) (lf 10256632915856606773254)) (node (lf 1387172460461703188) (lf 100064014286888) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 103367511432038939215151174) (lf 1008911878103760960) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326217) (lf 7674593213570546450452) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 105558888153099) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244511) (lf 7379535393577343860780) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332287299617) (lf 666609718516678668) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 8781587010278994346006) (lf 3522869) (lf 3522869)))) (node (node (node (lf 73735) (lf 3391859) (lf 7305766427282834440228) (lf 73735)) (node (lf 55528894275619) (lf 774704900767809564) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007083520195) (lf 1035947767908483124) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040878251) (lf 7305793433487435923464) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695903) (lf 94567060045864) (lf 936859785516154954) (lf 1695903)) (node (lf 103915460010125) (lf 1035913683047989276) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 900822185827434554) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161204) (lf 7453232280287582666764) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12416458901) (lf 123154362794036) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669463) (lf 105561572507688) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 9150566955237920948296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 8191291198819703324692) (lf 3277077) (lf 3277077))) (node (node (lf 4228128799) (lf 105562176995392) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309487) (lf 8265042159511796252716) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 630578720528236552) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 7674611231267590848538) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3178833) (lf 7305658338692754096160) (lf 548871)) (node (lf 35736342749213) (lf 119855827861590) (lf 35736342749213) (lf 35736342749213)) (node (lf 1153027620096901280) (lf 8486529189186280128556) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 125909316706469) (lf 1044917586049024008) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 106507) (lf 3359103) (lf 999900283486847014) (lf 106507)) (node (lf 56628540203047) (lf 774704906270769180) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 837769594705231926) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 1044957168468213768) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155217544) (lf 125353386082344) (lf 8191291221909447508030) (lf 936836693155217544)) (node (lf 12819226791) (lf 864785690750451752) (lf 12819226791) (lf 12819226791)) (node (lf 15101206673) (lf 9150593969139103825978) (lf 15101206673) (lf 15101206673)) (node (lf 2105533) (lf 7453376395475658784780) (lf 2105533) (lf 2105533))) (node (node (lf 120407194837147) (lf 100061329932299) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751532957909034) (lf 1035951066443415592) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701911) (lf 1035953265466703958) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 7305658333195195957270) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3539291) (lf 7674737335355692335136) (lf 1597575)) (node (lf 12953329821) (lf 1026940571136852058) (lf 12953329821) (lf 12953329821)) (node (lf 55530236715075) (lf 981886979388424244) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407277777095) (lf 7453223270889304653832) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10537279629) (lf 136348502523915) (lf 127554489614374) (lf 10537279629)) (node (lf 2751766537) (lf 8264961085922410414108) (lf 2751766537) (lf 2751766537)) (node (lf 12175256455500754599946) (lf 981884780365398070) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 111830139851395718072385586) (lf 1044916486805815308) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 94563771711499) (lf 7674755370644922777670) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 125351036878888) (lf 3691421747) (lf 3691421747)) (node (lf 1720468) (lf 1008911876090413120) (lf 1720468) (lf 1720468)) (node (lf 3293443) (lf 7674521155976508391444) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 981886982677020730) (lf 15944730714125) (lf 15944730714125)) (node (lf 846779546229620890) (lf 1116987273641361452) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008928926708908190) (lf 9150612004428334268512) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391789) (lf 7674728322658879438870) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 828755800930730020) (lf 4630683653)) (node (lf 11476967587) (lf 1035953265466703883) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 1026930672914726964) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266164902) (lf 891813890416492552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187979) (lf 85767678558219) (lf 127556101013566) (lf 1187979)) (node (lf 6862972516324592599178) (lf 8486367050803601473564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13960249484) (lf 1026920779055136822) (lf 13960249484) (lf 13960249484)) (node (lf 8523800679) (lf 8191075021639542636556) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279781031942) (lf 102258474123275) (lf 1071971067906162768) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 981886979388424232) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 9150620994035402981440) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 7305766418486741418004) (lf 3260685) (lf 3260685))) (node (node (lf 88521223348365) (lf 981890281211904064) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956079) (lf 9150422824656682041388) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738332016672) (lf 12349038680) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522871) (lf 1044957169407737878) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122439) (lf 3375481) (lf 891802892078989348) (lf 1122439)) (node (lf 29140078338053) (lf 864776894657396764) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035941177416278150) (lf 1035951066443415604) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15973761194) (lf 1044942874816839688) (lf 15973761194) (lf 15973761194))) (node (node (lf 1140957193) (lf 3489988619) (lf 999913478834339920) (lf 1140957193)) (node (lf 846771849111306380) (lf 8412697168098940895260) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893198023) (lf 8486403096093294919738) (lf 13893198023) (lf 13893198023)) (node (lf 141303956299961) (lf 7010528436916257636364) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 87970997764232) (lf 125353654517812) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015642742935) (lf 1026930672914726952) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584816600607743361050) (lf 9150593976835685220424) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277079) (lf 127553281654804) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 109956934729739) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299327646) (lf 900814491930394668) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789635) (lf 828743704423596040) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 936849887898239002) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 101165807894560) (lf 286739)) (node (lf 10625756950164884652048) (lf 125351037157387) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033746499) (lf 1116987274044571692) (lf 5033746499) (lf 5033746499)) (node (lf 125909249589412) (lf 693629115311538184) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1155211) (lf 3473791) (lf 855775194571587622) (lf 1155211)) (node (lf 88859811120685952352403462) (lf 900805692213329948) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035269) (lf 8265006136212335362102) (lf 128107132035269) (lf 128107132035269)) (node (lf 909393) (lf 5903624713299868942348) (lf 909393) (lf 909393))) (node (node (lf 5570207763) (lf 126450682626059) (lf 1044957172092092478) (lf 5570207763)) (node (lf 385069) (lf 1008900880973791272) (lf 385069) (lf 385069)) (node (lf 6107619411) (lf 1026922978078392378) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902529086) (lf 1044943974596919308) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120407194820755) (lf 1026920777309929483) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124557991190806554) (lf 125352782102568) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451407) (lf 126452293746774) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211559) (lf 891813891356016662) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3318163) (lf 8781541979780278698016) (lf 1335443)) (node (lf 123708011454621) (lf 1117012563684425818) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940559313576148996) (lf 102263037575220) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608413863) (lf 1044925282630533128) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11610988677) (lf 774704906874748956) (lf 936849888971980842) (lf 11610988677)) (node (lf 10994466657705893576714) (lf 7084387479601361141788) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663171) (lf 1116992771199778870) (lf 1663171) (lf 1663171)) (node (lf 1859795) (lf 7453160222693544607756) (lf 1859795) (lf 1859795))) (node (node (lf 1220755) (lf 1008900883591462956) (lf 1044949476047454278) (lf 1220755)) (node (lf 12550856883) (lf 837769590141796392) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 105561572687936) (lf 52232775721031) (lf 52232775721031)) (node (lf 3482023) (lf 7674539170375017906196) (lf 3482023) (lf 3482023))) (node (node (lf 51129505521685) (lf 1035930175722176523) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685107357) (lf 7379517379178834346028) (lf 12685107357) (lf 12685107357)) (node (lf 53332690051161) (lf 1117015861346893920) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178801) (lf 7453376400973216923670) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 765702102512386084) (lf 13221568645)) (node (lf 12013854883) (lf 1117019159478976523) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 119852807929908) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915977) (lf 127555697967112) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695889) (lf 1026906483658555399) (lf 107764488273988) (lf 1695889)) (node (lf 7315234859) (lf 8265042150715703230492) (lf 7315234859) (lf 7315234859)) (node (lf 6376005711) (lf 7379562422871689527354) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 7010501415318493364236) (lf 7986798647) (lf 7986798647))) (node (node (lf 819742003734659206) (lf 109960223064116) (lf 1071984269562069086) (lf 819742003734659206)) (node (lf 11437512784544503578646) (lf 102263037575208) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549304248956297302) (lf 1008916274136924232) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3211535) (lf 882786896731209748) (lf 3211535) (lf 3211535))) (node (node (lf 720662262378037388) (lf 1026926277217255488) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216705567) (lf 8043645201829859950636) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345490593) (lf 5903588682303826657288) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473723) (lf 7674566195271317061658) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122313) (lf 3473785) (lf 936838888352776228) (lf 1122313)) (node (lf 88255274414891845003001860) (lf 1008892084880736284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964805) (lf 125352782102580) (lf 48933166964805) (lf 48933166964805)) (node (lf 893029) (lf 8191246156226359771144) (lf 893029) (lf 893029))) (node (node (lf 2214731785) (lf 102258474024971) (lf 15570763864) (lf 2214731785)) (node (lf 385063) (lf 8412724189696705167388) (lf 385063) (lf 385063)) (node (lf 16040714439) (lf 1008908577555529786) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315186360) (lf 1044928581433901068) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101165808386184) (lf 136348502523956) (lf 101165808386184) (lf 101165808386184)) (node (lf 9076653869361651925158) (lf 119852807929896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1026930674659786824) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 693636811892932630) (lf 3195163) (lf 3195163))) (node (node (lf 10805829787) (lf 1008916276754251848) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 1035922479141011500) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 666607517547266056) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 8191210137324945391642) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 7674701306558673305632) (lf 1106053)) (node (lf 10625756967207516209168) (lf 136348502523990) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13624713411) (lf 981884780365135924) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 7305631303900850290696) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 9060024331) (lf 7674728331454972461094) (lf 1155085)) (node (lf 819750800901554310) (lf 1026906483658752028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044949476249747652) (lf 864791192469504054) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1007735) (lf 828743704692031500) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 9060728872) (lf 1044943978355015748) (lf 10403094675)) (node (lf 368681) (lf 94566456066088) (lf 368681) (lf 368681)) (node (lf 6107586579) (lf 900825484362317888) (lf 6107586579) (lf 6107586579)) (node (lf 17248821441) (lf 8781559983183671934988) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043492070650799079562) (lf 100064618856502) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103916399583387) (lf 837764092583641132) (lf 103916399583387) (lf 103916399583387)) (node (lf 105784551419033653416149022) (lf 9150593986731289870426) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326247) (lf 127555698081814) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3440993) (lf 8781587015776552484896) (lf 872488965)) (node (lf 8265006124671624773776) (lf 1026943869403299936) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369543875) (lf 1008911876090232884) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 7305658325498614562824) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385041) (lf 819740897712504839) (lf 8191210146121038413866) (lf 385041)) (node (lf 102816082665643) (lf 8412553052910864777244) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027415749) (lf 8486484158687564480566) (lf 14027415749) (lf 14027415749)) (node (lf 991349) (lf 6272586616372495335436) (lf 991349) (lf 991349))) (node (node (lf 1220741) (lf 1035922479140667403) (lf 1071965570348023878) (lf 1220741)) (node (lf 12550824083) (lf 981884780365135912) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470535) (lf 9150566950839874437184) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211529) (lf 7674584206371291693076) (lf 3211529) (lf 3211529))) (node (node (lf 10478164982626875817996) (lf 102263037575179) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 864795044787617948) (lf 8412535047308448284716) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690018337) (lf 1117019159881777254) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 1044943975268007958) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 936849888569327652) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 136347898544135) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 136347495612468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542600) (lf 7674701293364533772296) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302663) (lf 1116978478555529244) (lf 108863999901766) (lf 1302663)) (node (lf 11068532857727317475340) (lf 900805695837372444) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731147) (lf 8412580091001303466042) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 1044925282898968588) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805764233) (lf 119855827861556) (lf 10805764233) (lf 10805764233)) (node (lf 105015777091735) (lf 1008911876090232872) (lf 105015777091735) (lf 105015777091735)) (node (lf 52233044189259) (lf 109959619199048) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326223) (lf 8191246162823429537812) (lf 3326223) (lf 3326223))) (node (node (lf 846764701413179532) (lf 1035933474257109003) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691405487) (lf 9150449846254446313516) (lf 106115691405487) (lf 106115691405487)) (node (lf 140752589668512) (lf 828739306377019400) (lf 140752589668512) (lf 140752589668512)) (node (lf 3277119) (lf 828753601236353050) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 1044957170347261988) (lf 79791760605864921497911300)) (node (lf 125355869642914) (lf 774704901304713244) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964745) (lf 7084387493895012302902) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523735143) (lf 1044946173351772168) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 109955994943495) (lf 7674728344649111994430) (lf 5436088337)) (node (lf 4228243499) (lf 8486529180390187106332) (lf 4228243499) (lf 4228243499)) (node (lf 6510223433) (lf 102263037804602) (lf 6510223433) (lf 6510223433)) (node (lf 1040507) (lf 999900281742016524) (lf 1040507) (lf 1040507))) (node (node (lf 50031738724379) (lf 8456142859) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 136347495612456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410617757850) (lf 1026940568519524438) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375389) (lf 720658409657204758) (lf 3375389) (lf 3375389))) (node (node (lf 10671579287) (lf 1026930675532202056) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421857) (lf 8412697176895033917484) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930162520133) (lf 6124994647185017716744) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260743) (lf 1044943975536443418) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 7674584212968361459744) (lf 286725)) (node (lf 14966841503) (lf 1117002668079775816) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545760) (lf 8486511174787770613804) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 107598678076771388835266596) (lf 7674521149379438624776) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13490069641) (lf 3473789) (lf 909828290939273254) (lf 13490069641)) (node (lf 1368103) (lf 8043555121041219354652) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039095364) (lf 8412553067204515938358) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826438291503) (lf 999873890375893000) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805715081) (lf 119855827861544) (lf 1044943977952362558) (lf 10805715081)) (node (lf 11745452199) (lf 94561490010152) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573321) (lf 981886981804605498) (lf 123709085573321) (lf 123709085573321)) (node (lf 958573) (lf 7305793435686459179020) (lf 958573) (lf 958573))) (node (node (lf 85232590957989897410068490) (lf 900819990092513334) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136352328261814) (lf 1117012562409111592) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034775) (lf 1035951066443415638) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 8191093041535610290198) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1138823) (lf 3391835) (lf 7674728328156437577760) (lf 1138823)) (node (lf 15100813471) (lf 1008926169741606923) (lf 15100813471) (lf 15100813471)) (node (lf 15235342531) (lf 100064014286900) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 828752500516749320) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9887652997285959254020) (lf 9060401163) (lf 1044943976341749798) (lf 9887652997285959254020)) (node (lf 2751782949) (lf 7084369465202851627036) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 8486403093894271664182) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 7674512144379207122956) (lf 1007667) (lf 1007667))) (node (node (lf 14161207443) (lf 864785695515344940) (lf 8781587035567761784900) (lf 14161207443)) (node (lf 532497) (lf 5771788328) (lf 532497) (lf 532497)) (node (lf 14698569875) (lf 9150485886046581620800) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 1044957168736649228) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 102260353220619) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221098) (lf 1008900880973856812) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123160269373646) (lf 1035947769519194202) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260715) (lf 1044939577221431318) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 828753601907441700) (lf 2483134469)) (node (lf 3422871587) (lf 1117015860944044043) (lf 3422871587) (lf 3422871587)) (node (lf 1876165) (lf 109956934729780) (lf 1876165) (lf 1876165)) (node (lf 9076870068535266394278) (lf 7305676339897124077576) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647199) (lf 864776894657298443) (lf 936853188446388286) (lf 647199)) (node (lf 11745452195) (lf 8043645193033766928412) (lf 11745452195) (lf 11745452195)) (node (lf 114362766885004) (lf 1008906380545622070) (lf 114362766885004) (lf 114362766885004)) (node (lf 8121147495) (lf 7010483400919983849484) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777031044682629126) (lf 100064618266676) (lf 127556905533514) (lf 10256777031044682629126)) (node (lf 11363716796102272647188) (lf 864793387331960872) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038939215151126) (lf 8486529200181396406336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178765) (lf 747678907909849108) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 105562445103168) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956091) (lf 8043618180232095678508) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600517712) (lf 666609718919331852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 999881586957287446) (lf 3359031) (lf 3359031)))) (node (node (node (lf 188423) (lf 3424627) (lf 7674701308757696561188) (lf 188423)) (node (lf 29140078370853) (lf 85765396955164) (lf 29140078370853) (lf 29140078370853)) (node (lf 927851487757353094) (lf 1117012562409111604) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040681643) (lf 7674728314962298044424) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695919) (lf 94560953106443) (lf 111063023157322) (lf 1695919)) (node (lf 103365704237220) (lf 1116978477548617756) (lf 103365704237220) (lf 103365704237220)) (node (lf 14027448519) (lf 8043681238323460374586) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583256) (lf 747674509863337996) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416360585) (lf 123151745187851) (lf 12416360585) (lf 12416360585)) (node (lf 105015642841255) (lf 109956934729768) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961290) (lf 981894678385999944) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162391) (lf 1044949472692011028) (lf 3162391) (lf 3162391))) (node (node (lf 6375612447) (lf 105561572507659) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309471) (lf 8412616112101741101100) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806339) (lf 8190984947447971807240) (lf 6778806339) (lf 6778806339)) (node (lf 3440961) (lf 765696604954247194) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3211601) (lf 7674593220167616217120) (lf 155659)) (node (lf 53330676293661) (lf 119852807929867) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 9150611975841031946284) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 6272586614173472079880) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 221195) (lf 3383707) (lf 127555698212902) (lf 221195)) (node (lf 88858040197222780681601030) (lf 819740897712701468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035271) (lf 7379562420672666271798) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407076245678) (lf 1071984263790706696) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 125351036780555) (lf 999903577189843006) (lf 1204243)) (node (lf 16040452263) (lf 900814488306286632) (lf 16040452263) (lf 16040452263)) (node (lf 123709085524113) (lf 1008908579568877626) (lf 123709085524113) (lf 123709085524113)) (node (lf 2097340) (lf 7674737324360576057356) (lf 2097340) (lf 2097340))) (node (node (lf 102814874558611) (lf 1008906381149601846) (lf 102814874558611) (lf 102814874558611)) (node (lf 11585104751532957909018) (lf 1117015860944044072) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690001951) (lf 1117018059967332438) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326241) (lf 747680007421476886) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204363) (lf 3211615) (lf 891800693055733792) (lf 1204363)) (node (lf 15100813469) (lf 1035947767908483083) (lf 15100813469) (lf 15100813469)) (node (lf 55530236715013) (lf 1008908577555300404) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407277777063) (lf 7674584199774221926408) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11611021453) (lf 9060728843) (lf 1071947978161979430) (lf 11611021453)) (node (lf 1333088032240467976) (lf 8412535038512355262492) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14698537163) (lf 1008906378532274230) (lf 14698537163) (lf 14698537163)) (node (lf 2023651) (lf 8781316788803793485836) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 981879285827190828) (lf 1044946177512521798) (lf 1220629)) (node (lf 3959857203) (lf 126450682724392) (lf 3959857203) (lf 3959857203)) (node (lf 14094467220) (lf 1026926274868330560) (lf 14094467220) (lf 14094467220)) (node (lf 3318163) (lf 675621313871790100) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069845) (lf 1008908580172857402) (lf 51129237069845) (lf 51129237069845)) (node (lf 855786745484361882) (lf 94566456131628) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123160269275294) (lf 1026943868799320160) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440941) (lf 882787996242837526) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9463472261) (lf 3408231) (lf 7010528450110397169700) (lf 9463472261)) (node (lf 12013838499) (lf 1117018059967332363) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1035937872303685684) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 936849886690279432) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 981870486713761803) (lf 1071961177267748926) (lf 1187975)) (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 9150620988537844842550) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 8781370831999322030092) (lf 8523800663) (lf 8523800663))) (node (node (lf 12282159251) (lf 105562176487476) (lf 8781650092559614853200) (lf 12282159251)) (node (lf 34638307581975) (lf 1008908577555300392) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 1035933475868033088) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 8191210134026410508308) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638229) (lf 1008911878707740736) (lf 103914654638229) (lf 103914654638229)) (node (lf 69823350956063) (lf 837764097147093036) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944727638820388896) (lf 15570763899) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359035) (lf 1071984264730230806) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3408249) (lf 8191246171619522560036) (lf 1237127)) (node (lf 55528894341157) (lf 900805692213231644) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 1117015860944044084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973564586) (lf 7453376393276635529224) (lf 15973564586) (lf 15973564586))) (node (node (lf 2214731789) (lf 100064618266664) (lf 127557308973136) (lf 2214731789)) (node (lf 103365704188044) (lf 8486484144393913319452) (lf 103365704188044) (lf 103365704188044)) (node (lf 14966972619) (lf 9150485882748046737466) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456441) (lf 7305676342096147333132) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101165808402580) (lf 126452897726516) (lf 101165808402580) (lf 101165808402580)) (node (lf 135802505322663) (lf 1035937872303685672) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825607806998102042) (lf 1008916276150272072) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293463) (lf 6272586621870053474326) (lf 3293463) (lf 3293463))) (node (node (lf 4228112407) (lf 109960491614280) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299262110) (lf 981879282807259180) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789603) (lf 7010429355525432049672) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 999900282681540634) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 999900283084193824) (lf 548883)) (node (lf 10625756967207516225564) (lf 126452897726550) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5570617411) (lf 837769590141796404) (lf 5570617411) (lf 5570617411)) (node (lf 127558718357668) (lf 1044919785072312328) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1269899) (lf 3506559) (lf 8191210143922015158310) (lf 1269899)) (node (lf 100617059360931) (lf 85767678754844) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912455598217) (lf 8412580088802280210486) (lf 114912455598217) (lf 114912455598217)) (node (lf 893009) (lf 6051198665889813790732) (lf 893009) (lf 893009))) (node (node (lf 1812127763) (lf 136347495235591) (lf 1071984267414585406) (lf 1812127763)) (node (lf 4362461225) (lf 1026915279751708712) (lf 4362461225) (lf 4362461225)) (node (lf 5839151171) (lf 9150620990736868098106) (lf 5839151171) (lf 5839151171)) (node (lf 14093884496544902398014) (lf 8781541968785162420236) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120409073901723) (lf 1035927976698888203) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559979) (lf 1117019159478976552) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364451359) (lf 136347898544214) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227943) (lf 936849887629803542) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3342687) (lf 936836689329520672) (lf 1597587)) (node (lf 15100813457) (lf 119855828156506) (lf 15100813457) (lf 15100813457)) (node (lf 13490495683) (lf 900825483422728244) (lf 13490495683) (lf 13490495683)) (node (lf 131407143526599) (lf 6272640657369000624136) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11611119757) (lf 774704900767711243) (lf 101166478983210) (lf 11611119757)) (node (lf 10994520702001000833034) (lf 7379535384781250838556) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1794251) (lf 100064014549046) (lf 1794251) (lf 1794251)) (node (lf 1859763) (lf 7674521151578461880332) (lf 1859763) (lf 1859763))) (node (node (lf 10537312403) (lf 1008900880973791243) (lf 8781587036667273412678) (lf 10537312403)) (node (lf 12282388643) (lf 864791188308672552) (lf 12282388643) (lf 12282388643)) (node (lf 65427317923927) (lf 8265123235300205346880) (lf 65427317923927) (lf 65427317923927)) (node (lf 3547567) (lf 7010483405318030360596) (lf 3547567) (lf 3547567))) (node (node (lf 10477894764999764770828) (lf 1116994971229945914) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559213) (lf 819749695953223724) (lf 12953559213) (lf 12953559213)) (node (lf 53332690051153) (lf 9150621013826612281444) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244337) (lf 7674737329858134196246) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 1044928583044513828) (lf 10000375941)) (node (lf 15235080355) (lf 1117019160754192486) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 123151745466420) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899593) (lf 1071957875511640072) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1302667) (lf 1026906483658555403) (lf 999906881764573252) (lf 1302667)) (node (lf 59926403964965) (lf 8412616103305648078876) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449747535) (lf 864793388808405050) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 7305649320498383061004) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805764245) (lf 109960491499572) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957927) (lf 900825483422728232) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248486510664) (lf 1026930672914841672) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3244303) (lf 8781532965983954173972) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228692) (lf 1026926274868150283) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 96111964126363120197550110) (lf 8265006130714777223212) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345375905) (lf 6051162634893771505672) (lf 141302345375905) (lf 141302345375905)) (node (lf 3506491) (lf 7305649328194964455450) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 8191291207615796346916) (lf 40134926016521)) (node (lf 125905692565667) (lf 1026906483658653724) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 1117019159478976564) (lf 40136939708425) (lf 40136939708425)) (node (lf 892973) (lf 1044943974328483848) (lf 892973) (lf 892973))) (node (node (lf 139273) (lf 105562176487464) (lf 130854232637528) (lf 139273)) (node (lf 516143) (lf 8486511165991677591580) (lf 516143) (lf 516143)) (node (lf 16040845519) (lf 1026922976333447226) (lf 16040845519) (lf 16040845519)) (node (lf 140754200477880) (lf 909828289194442764) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1269787) (lf 136347495333899) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 123151745466408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489244874) (lf 9150620998433449492552) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244315) (lf 6125039690877872898070) (lf 3244315) (lf 3244315))) (node (node (lf 10805829783) (lf 1008916277022687304) (lf 10805829783) (lf 10805829783)) (node (lf 4362592289) (lf 1116987273641639980) (lf 4362592289) (lf 4362592289)) (node (lf 1859779) (lf 8191020976244990836744) (lf 1859779) (lf 1859779)) (node (lf 3162439) (lf 7674728324857902694426) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 855771896036704288) (lf 1138821)) (node (lf 10805829789) (lf 9060728918) (lf 10805829789) (lf 10805829789)) (node (lf 14161584323) (lf 1008906378532012084) (lf 14161584323) (lf 14161584323)) (node (lf 65427854647335) (lf 7674566185375712411656) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 80999653353768227677749252) (lf 94567060045835) (lf 882796792335859750) (lf 80999653353768227677749252)) (node (lf 1035923583015338118) (lf 1035913683047710748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 900819986804178998) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974947) (lf 7010429357724455305228) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 9329164328) (lf 7674755369545411149892) (lf 12013707411)) (node (lf 532525) (lf 100059182432296) (lf 532525) (lf 532525)) (node (lf 1794259) (lf 8043681241621995257920) (lf 1794259) (lf 1794259)) (node (lf 141303889002688) (lf 936825694213242892) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 8043618172539944263818) (lf 100064014286859) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276715) (lf 864785690750517292) (lf 105015911276715) (lf 105015911276715)) (node (lf 105785658228184424395685918) (lf 8486529214475047567450) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3408169) (lf 7305766419586253045782) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 999887084515426336) (lf 1409359877)) (node (lf 1335331) (lf 1026943867054456843) (lf 1335331) (lf 1335331)) (node (lf 1646789) (lf 1026926274868150324) (lf 1646789) (lf 1646789)) (node (lf 135805726941351) (lf 7674593206973476683784) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 819740903148535836) (lf 7305793452179133595690) (lf 647185)) (node (lf 11745468587) (lf 9150422815860589019164) (lf 11745468587) (lf 11745468587)) (node (lf 14027415693) (lf 9150566945342316298294) (lf 14027415693) (lf 14027415693)) (node (lf 958565) (lf 7010456379322219577356) (lf 958565) (lf 958565))) (node (node (lf 10537312389) (lf 1116987273641295883) (lf 1044957172628963398) (lf 10537312389)) (node (lf 837769598262853778) (lf 1008906378532012072) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232641470487) (lf 981890280339488832) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227913) (lf 8191093040436098662420) (lf 3227913) (lf 3227913))) (node (node (lf 10478164980977407000588) (lf 900825487650652224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 8486322023603420708908) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 891787500862357512) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 8781541974282720559126) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 101166076330020) (lf 13221666949)) (node (lf 1351717) (lf 136348502573176) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 8456421428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117020816129425608) (lf 855758701897170952) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433735) (lf 1116978477548142603) (lf 999907981276201030) (lf 1433735)) (node (lf 103915460059301) (lf 981870486714236956) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 8486367067296275890234) (lf 6375989319) (lf 6375989319)) (node (lf 136356019617974) (lf 6272640659568023879692) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12416458903) (lf 119852807651339) (lf 12416458903) (lf 12416458903)) (node (lf 135802505339063) (lf 1026926274868150312) (lf 135802505339063) (lf 135802505339063)) (node (lf 52233044189211) (lf 8265123239698251857992) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178773) (lf 8781541973183208931348) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 1116998268757737479) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 864785694911365164) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564843680) (lf 7305541231908302716936) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309887) (lf 747682206444732442) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740205152082650513412) (lf 3375485) (lf 828755801064947750) (lf 9740205152082650513412)) (node (lf 1026915284114751620) (lf 6715389547731715719196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 7379535399074901999670) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927727) (lf 936823495189987336) (lf 7449927727) (lf 7449927727))) (node (node (lf 663569) (lf 109960223064104) (lf 882809986475393086) (lf 663569)) (node (lf 7449468971) (lf 9150611967044938924060) (lf 7449468971) (lf 7449468971)) (node (lf 5436416017) (lf 8265123232001670463546) (lf 5436416017) (lf 5436416017)) (node (lf 1007707) (lf 127555697999884) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 9329164340) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526455) (lf 8456421416) (lf 12953526455) (lf 12953526455)) (node (lf 6510321755) (lf 1035947767908483158) (lf 6510321755) (lf 6510321755)) (node (lf 3391773) (lf 8191075027137100775446) (lf 3391773) (lf 3391773))) (node (node (lf 12819095707) (lf 1035937874518523976) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 8486484153190006341676) (lf 106115691389089) (lf 106115691389089)) (node (lf 59930162520101) (lf 828744803935240200) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293511) (lf 8191291202118238208026) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p41101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b8e03282a9008201e23dbc73f0f6d4b869228080a4f703d415582f524a3019493d88350f360a3c00a800724a149ee03287430ede49ea936d26d05254b7e3ac87dd90aa1f7292ac0cb24aa086a96ed2710eed496e00d80cb24b61c923d4c8350f511fc643587f0a5b70a0496cc24d05d520063f088008f271e4c06552d780b20b8496ac24d04f51d563aa80caa32f032c28091970ea54b4e94e8212a4c7092c93152d180ca03b404f807b259f1cfc3a552cd822e0512159c38b05654b2e2bf85150b0e15a2964c5871b5d4b1e04882b2a55f1af495752c591221f4644187d08ecf1d9c43d875f02654b0e03280f503c6084c0a292c1a4e21e2a3d3c8550f4d4afe40987e10ea1119e03984e70836119a95ec6c50b121f3295dc2390bc14ae643887e68e5b20d439652b78dca4ad6385886f11062202959c4470c294ac68ee85c8a55f1b1437252ad9122209e4418826a427194430947cfa4261f3a438c87310e11d6e3ad80caa5571b0419783448e2f1b3c2c68716a5530cbc1a152a783fe0fca952c33307a20e3a0e6c10303992236447888d244d4a8e35e832f071e1f3c447886d0dc94a8627580e88e630404398529f849609ea921c0d101ae490a94cc6c1065e4a623d1c2b50196496c3d147a190f61e823cbc86b0f2d4a763c5873f90d61cfa949c06905564a4a94dc067019649bc0a652998686480c1c75297911e1f3a94ac6c1068648943725293807e01e23a4c87d0e914606356870b2302218a948c7390e2d4a3e8b88842a5030244034824525020ad4946c795251721f43d1526da4da1e5a944c069250149ae0f081a9019602843c9c75310f61d1a398c095009e02e2397c80101961cc43ae47238f261e6c391872f0e761ffc93552878eae032a394c0cb0ea61d5c39187290e761fec935d26b00f94a16065845b0eae4a0e43587faa5030914148527f882a150c230527d822e1caa93dc079000a051293cc053234549de04d927589ca03a2939d26f01951cae39580caa4e321ac3b5526f8ed649b643587568e571cac3ac47bb8e5e1eea935c00908b5073604a81cd248549a643d8766a4cf019c02080f524cb01e4922c0cb248a1cea931c30d00e20d6c14e476d90aa1de2395c72b0eda0512926d24d0f2549860f48144a4bf194c140525d90f61e4a3bac87d0ee91fde43d87f6a4b721f43aa52598f0e085292bc0cb24ab49143c3419f812e067a929c76d10aa1e62928c14500f2493e3b3924d90f61cea925c87d0ec14926397879a850b1e6c065872f0eb509f613e80230509068e04b81a2a48f091414741a38246068a3dac32901961ed4922c87b0ea5490e02b80b8a48301c4186824b0539217e038830d04960a7a39ac73510bd48fe3648bf8a47b1b1438a923ba2e61b8a91cc073083611aa91bc025007209ea8c8c055232148d638a8739911a1ce443fc87f0e1548ce04b81a2a2eb13cc2d843ed8d8a45d21f5c3ed01c60faa918c0e507dd1f362a884fd23c11cde39b87cca407480c3e7522f84aa095c35d51ef877247ba916c28b1f1d48ae32a86f2a45304bc0b652278d8a1f028fcd1f90f9d489643787bf91061efa911c51f244310fc295521f8da6115c2a2521d8a3e14b290dc207241a0fba905c70b0b96482c44052198db61c6c1c086f6a42f46d401d52158da21c5a909c7390fc60fe2908c3f906aa483e3f187c7911e1f1a906c0e70b5d482e441883aa413083c1fc52078276075a3e0c6fd0e2d1cce3e083f90e661f9a902c88d2407223c3de5201868a46de38591b70f81219e43386ac904b2094447877ca3ff20ac42087d6a3fb223c41251fb904a47e6447886ca3ef1ccc3e58354902b223c40a51f58f0247ce43987c0a3e302b411981d8a3df08c405681d8a3db0c2416651eb888e13128f4c6af23cf1c6437951e5896e13128f1c6fd0e261a64446888f10b1478637191df8b8e477643888731079476e36883cb06a54766127824d0759475e27991aca3ab1c6437d51d38e32198a8e8c3b30759473e06880d50b51473627982050b51472e1db870ea39311e473b51c780e6119a8e2c7fd238721543b651c188d2189e31386310d7546fe06d80e1007546f633a91bb8d7e18248dcc70b108e46de4398884a36b093c12886baa36701cc2768466a36301cc37986d908dd46be27b80e89e633dac798853b1eb946b60fd85a8a3571c6c37d51a98db21be28d3c5890b95469606780dd0479468e036849b011146862e9919f89d214428cec0e30479466e331865d0db21aea8ccc06d093202228cbc87b101946562eb870ea327174438745ab8e3a1c3a2d3c5ab01ca169a8c4c4e7231146460368109092e02228c7c1fb0ba6463627485aca317139c2488466a3131244288518787761c3a8c2c3b90e1d460e2b3870b104a4606447887ea2ff094c166517d8d7a1b94301917b90de21164418844a2f31ae435881fd03fe0dda287c57f0ad1141e283850f01d145de35e86c50dfa193c33d91758dca1c548b9c86d22e3223c446516f8d6245b638c916b87061bda8b4c12b0339459e35a86b10c961914187829ca2cb1af42a886e88dcf1af436586e6a2c71484291803aa2c31af437386a30685457e380833307820e328aec253060e0a928adc57f0dfe161c28a8566a2b345642a6854f1a41456668e85511a59455e6998d430a96349a371c6bd0dc5) (q (ReplayFast.packedGroup 6 0x4df62f88670a6f717142805379882211629bbc11b02a94c96101806f26494dd601b91c6a6e71d243c4537189ee4d0a9b7c4f308dd46be18891aea6db17ac338536b8be2192a9b4d2ed0a014a7624285c501024a7410a536788364d9627991c6a6c70cbc1c6536186960fa28d1c10923454d7e01e8078a6bb06b4099535b89ce471a9acc5c504294d5e316846ea6ab46d41405353828e4d469298294a69f15f42d8534d81a603441f742e585ca1c3a9a5c41b238d4d26402875d0e76200403e800908b14d1e0a392690ebd4d162a1814ca4b3201492c534386221a3a9a0d2e704294cfe10385a8a67b106c237533b848a49743d0828f05720d2c1c483e8a67346d414153378e7e01f299ac1a502654cce208845aa663139c237532f8cea2102996c31107dd4c5e4068500a607084c973d2e70f151d863b0807aa5ff0e241fa83e8a5f3027c93fd27f0e954bde39f8080a5eb183c13e52e98e964b9e3b18132a5a31c2c952c7e907f11086210841f0d754a8e0f68804a53301e49279260a5230c441f852818f8e1ef293fc73f00f10dee442883f0b8d0dce1b986b306f51d5e03887568b2b07cc2ca4793811a1e4a93dc06925cd49b6034926ca4d71bf494852678d964a8a91ec0ef24d5470603991c08e5f1364397472380d61c8a90ac1e324cd0ace04882b2a39303e497f515981264c0a2d0c4e30b41455e18092f8911f136c93f488b811a4b421f6c6fd07d922268ac9156910f078c98b488383c649ea440c4d325e921f604692f690f70bec94048738e024a62435c7012549219e02e827a90c31bf491e48578dfa485242ac485239101f6032807c80f3019403c407f80ca01fa03dc06500f5020603280808adf1bfc2b7456b8dfe15aa2b3c6ff0acd181635f86048c0f1afc3034183811e060a147c069051d028e04680a2814f023405342b581220ad20c2c08f0309061e047818688bb01ac22e445b80d6116a04fc08d013d12a604984a888b301ac22c446180d6118222fc06b08bd0a560348294852301a4148429380d20a4a0a6c0670299051e03381468293019c0a4414b80ce052a0a2c067028912ae04984aa8143023405040a5811a02921a3c6c1068d0d16360834486931b041a443438d820d0a15cc091057112b604984ac8dcb1af437247138dfa1c4a1c6c701071915b637f856c8ad31bfc2b4450f8dfe143a1cac70107290e4e380839287231c041c8438f8e020e3a374c6bd0dd11c5637e8714856f024415b46098d7e1822300c6bf0c01180e35f860290a721cc433485190e6214240cc87310311f2e43987ca908f21cc4234841910622023d6c8830f591dfe441877e803721ac00d481f90d6207a3b1c86b0ec5201643d92e88e4321ec39047eb90f620123f4c7eb0fd11f663f587d88f8b1fac3e247b38fd61eca3c2c7eb0f0920fe420883e90572104415481b9082206a3c1c8410f0521364308852909321844244727911e1c9a41bc88f10991f863f0883690471f8441148138fc2204a3fac7e10fe920d641a885690672154419482190aa20823c6c8550f191c9643e87248fdf21f43f7479190fa1e42385c88b0e152216444870a910322043854869910e1c2a431c8850e151ab643486ac8e4f218c356401b8e4e006a392c72500351c86390801aa5a703d403292d2a6570e2c0f582fd07ad491e0349246a4c3045c0339260a6470784991530589ce4c12954c6c125514b2e37f92ca8e2f1bf438b53298db248aa8f6c09923d94c9e0309198a31701cc8c55189821246228d0c10b23410a76038829c854b01c415242a180e20a8214fc071053d0a8e03882a2859b0264166517f813245fa234c07308d1055603781548173025405c408980da02228b4c09722d1067604b819c8337025c0cd41a1812e0682235c07308d511b6039846ca367108c8d95279821249e28aec07122b94c9618892a08ec31cf443e876102654b4e9698078a647023c08981a703054c862fb803a8f6321843d8529381ee4a4a98fc2f701f60fdc194531d8e3a472a96fc0d30d1d4b360f58069069e4b322cad2df253605342ca876f08160f6296fc5930b224b7c1ec446f80e611ba3efc1fb0b611f6e93887da8f4f0ecc1d547798f4e1de2205c8350fbd1016205870d08094c6e2c68bee90171f84405477390f61dca98cc4eb09911e6e04680f105b2011c04f472d80361cb43cd53178222051298ac1f701d14c4e1258280a623092c13f530f81a203542d8530d80da014c044475989e6193a065c75901954c2e0b0837ca5df13a407447938f26028a3b5caa507962ad23b2c8550ec91d5e03280cb00ca1d5c435876b25de05122b1c3f7042515762b1855d23014c26048929aa60f1fdc39d472f80ca024c39792f2a60b01c4247863508d94b06960821aa6071054256526da4da032a923c2fb248d201e43e88068ea70194065875310f61cec03e800725cd168638885a0a6030194980526f819649bc0a347fb81961d4c3ab887b10d61cec3fd930180f6002422c52ff8902140297cc1eb011e4be297ec4e90b614bee1a79250a5f3045c1a7929aa5ef00f405152f389a2019420a92f2a5eb0194979c47b08b54bc606587570e7e01f23aec75d01954bbe1a5829ca5db1cfc408472980ca1ca2975c43b0c294ba63a980caa5cf0a1414852dfa5be032a432c88310ca1ab2972c3c71669) (ReplayFast.packedGroup 6 0x1c645178a428c0f4fa43c18a4d12e22364047808d037a082c3038a2f1486296e28485e0945f1e0c047808d12e2236452681bf025e20ac52d80932852487451753e9a7da4fa49fb53fd887e14ca9f6ca4d14b61bf49f64a4d92e223642c08a2f0a3e48843034971837229544b88a430e324ff438749718126023c52d8a01145e15fca1491fd0dfa25c436093e9149a500633a887ea7d3181c0dc8a5527cf111450cc6572715280609d921c93bb0c241f849b58a3e14aa4cbc4f70d1d245638d83850ded22ae21184688c0f28040dc8a55122a1c6452184fd0c0e296c295851f115628bc50c88270afe16242a59420927b1e140df49158e1e265c097808d012224544b889b50f861ef43d8929727d224f433b826705b926d69558349136a099ca004607932e04bc0dc8a550c0e24f44ee87190e1e4fa41d987d3136a505c4b849dd8c0e24f452193e70e1e4fa41dd83b70fae23644ee878327c54f9e5218447149a181c49e842b132e06e452a870d0e362774a21858327cd510e33a8a5b0d7e1bf444291bd0f06097c9f188d9288302dc1774607932e10ac0978447149a25c433c808d012209bc16e87af23e6211c1a386a90c0d265e4cb8a00a85f0cb43e28342a2df082c2ee4997a43a28bc52d8093011a14cc29688ab143220ac3678593112e51043e089970b4e45142608f22932f1ac40dc8a550e321bdc0dc8a5514b645bc1c2942f132d510652d86cf0d6206e452a854b14861c648b786f7132e0e144ee83cb0f8150fe2c494318afe17220dcc1b910de50c2a1ec6a90c0106e641381b90a5a22ae52d808f0126144c28f88ab145d15be2c9856ea873147c2985435878e0e42a15c6c50bd612dc2bb942b0cd550c69578a5aa85719ec2c28712a28f0cb41e58354837306e4517851f0dc2024c25b852b2442111c50086591432153c8a341b9837216049f3c13b11b122ae2b78593143106e6097808f011a50ac0dc81bf11b225c445589b527ce50663e99417a3e64aaa455c8ab0116023c0468091076a1c3c33b8675127a506452641b9837228bc097808f01261e04a0b877ca85706e4517812f14b61af437e808f012621fc4319417a3fa47cc2b686ab282d509e16291d0837306e452d93f18d8a1af437e92b6a3e321c437241b98a3e06e4521812f281e296c362808f012216148f888910f82509c4da83c713ba1c74387942b12e24fc43be542794b6161436291f111221f041df87130cf6023c046943111b206fc3c091f3284e50cc2b99435074e50e4162893ca87702bc26454398cf22934a1bc5eb0cd550d61ce866ea86712dc2be5431877e296c1da819307520cd438789970e3a50be1e589dca3e3168c2d2808f011a1dfc3df87d1037e23649f389b5032647c29f3c08f01224f9a8f8c8ab01160ed4a1383a9075a0c248f880e8a84f0caca0b540f896e15da0dcc1b914b6503c28f9427145e286441385890a9a508641d85c6a81f04bc047808d027623640df878110e2503ca10542d832615e2a07c551244228020dcd40f025e296c362808f01261b8c437886d0efe1efc4139171037215ac3e0942d145e0efc46c8971255626d41da819307520cac1a241b9904e509c3df877f025e296c047808d0b0a16242df8a2f037215e446c819312e24aac4da542d825e023c04681bea857023c04683b9037e2362a14c5890ad5509e04780930a26147c2b68a2ea84b21dc37154238d560e4aa10ca5b283f1b14371541d86120fbaa0dc7ef101d50662f580b70e1a0b1433882ed1d7a12d413c8277031e00eaa06d40d0689505e1a28970a82b10ac3005413827e14c2a08c5ef0bda00ea9f1c58327c5503e2a68a18a81b1a8c371540b896e502628f8576a80f064ca02c51f0af1500e3578614a7d3023c04883b327d150061d9893c84674ae41fc42238466088c07453ff827614b29fec3b90776277418f893ca7f70ecc38753f9858a19b29fbc67514994fd6385869d0dc54fce43f93f1865e4a5c1c953ef87621c3a9f6c8850d8225c29f5c2c5074d4fa64da93e792e24f961978392a56b4ad437153dda7ba1e029f1c08f011a4f8610781bca7bf4b2c41493dd90e21b8a1cac33307a20e52953c30907464a9a3ffc0690ffe4a0c924928700220a429edc09309ba20129ecc095020603a29ebc02104f54f5602e8280a7a707a49e9538782164e1a9e9c1ed03d63e929e8c7490ff14f3e22d930700f94f3627981f5276a15c411985a8a79707ec08592ee911f019c2a1888f238a05329e4c04500ce03bc9e28887278f49a43a353c58366027a9e1c2f707ee0f5a9e0c5f10cd54efe17b83f70eb6102c1eb53af81e24eba9dec0f100921e4a9ddc04308ee116c9dcd30700f54ede0fe812303354ed62b89168a6e7027c9b98214a33301548cc53b383de0d3c0a253b181e64ebe02480a2a75b066c0cf812b0aed4c862fc9320a757156c2d453a989d216ba9d3c037023e048423786378c6e18f435d53a58ab616c29d1c51f0af9109e21384250d754e869268290a73f494c0a2539d8c3211aa9cdc4e708d14e6642988290acd4e5e12092e3249a0a3a9cac48b08d14e4e26a8804a72301bc10180e8a71f00f4240807b271b4b3c050538b8bd618429c1c3ef07e20ed49c153898afe218a98ac06f26294e1e2e9823ca70b0fc49c1c33507590f7e1ef80e8a703081c8d7537f8d1e))) (q (ReplayFast.packedGroup 6 0x55129ddc53b2a5927fe7bb8f8700e601b400e802b13fe0a049dd8479090a0a9c71553bb864626fa4ffc07300da3f3442a8987051627fc36c951a9f9b1944a8e84fd1f993e0629d8f80a60310449dd4f779f0e13e4370807300e201bc036801d00563ddc2518657050240349808dfd0a7654d2980d00d09a6552c038806f01f20ab47c0853b0aae2084980500d80e601c40368e3d1f230ab48244f779f0e552c07080dd00e601c44fa85c51eee4214852954d20193dde07080dd00e201bc4f5853b1f163e447bb954d8b52059490e554b80e601c40368479090a38f2aa4c51f0b51551e2a589049f63551caa486511f6155267e6854b2a59551ea8e8fb185563ec2a8ec6510cae54727d8c06d003a00ac14082a71c5e3ec4aa2d54305160c8c4ed55438646260aaa0ca552a7f52d41a1553b882254faa95c0dd00e601bc7e09131069e18748859291229945561df837c9f9b263c1458a409f6303840678fb09f0f549c7c34fb18caa14427c3d52b070a3e1c03890ab00de3f1c8aa95372a56037c06e8383055623bc1a783f1221d3e1e8aa953700de54ec7e1953100de54dc7e6806f00e63eec23e80711f2200740158657092a0a047d88f870086104407b92e32a7f1cf43f78432aa7b263c520828b121554eea95838500e201cc8aa853b214a54dca9580df01ba0e0ca9d88ef069e0fc4882553b80e201cc15590a4aa6f01cc037806d1d0e382c29d8e74a2ab54ac06f80dd2a6e54ec1c2838307e245544c5553baa5654dca9cc2ab120954de50f80df01ba01c41c2838313860fc44c583cb212d54d619189c2aa67195c140552baa4e54aaa98c06f00e60384067851122923f0c899847d0a7627aaa97c67523c554ae037807300e243cc86f8f9b211a14eca9586d90db654b650b898b05162412a95d0f300e6437c0378f9b0a761bdc38d952993860c8c482552781c203742d7515580de01b4705834f1cc142c6858913f0c3a4552a92c67d0e25548e3f48898a7d30eec9f455218326075aa8fc457120954764c3828b13fd546e03980712a3317a4325551780e601b41558e4caa2b00740158280aa2703840678510a6031d043fe847b2601544633386690c894f0e0f293c2aa1f0bd493d47238e460a42908c1e903d64842a86d20f07f1542e35a86b904b954261d983a8aa0f104423a8458aa0b0c0c14853378a024cdc408402d804a00b401980390a5f458c2975503a37e11a2a80c4f508d153fe2f88672a9fb18d4a4454fb8d1617c432254f98ae248caa7bd22f053953d61da870ea9e715940c354f180ce07c43ad54ef819e033420e805f007553b60938154a9d7156c0d2838902fa067c709414d83de0532a74c1010111539e226805d0c2907260e48606847708ec28685dea7db0ec49f654e580de01b411c816ca9c701c414f803101d1209643788450c0106f641281bca6631b1c37144a189424cc425243478d520d1aa70c6a30dc9537e25b84caa99f17a4a67543da3e6211ca1e8344a9bb04dc0ee54db8afe16242b354d9877602dc17554d787960fe29bec09b01324df2a56c6c12959535671c908308ee421237ac71b0de94e869d0807ca9a742ec1698efea9a320542a354cf8ca61842a66c2d91dd5532e04d80970af55326a3185c8a98f45c438a54c58cf61c52a61c581256d530636592b6a97f21bc37254bd868a52ee3e288790dc552e604a801f013200c414082eca96f180ca5ac8490f8552ce1968344a9630cb494a54af8d7a0f441f6493d927a1c2aa56d1b7255152ae04d809901b603649bf866ea953036c06b809b012e16bc2bd54a790de1efc9544ed585a63b5295bc6bd256d529604d80972745189631286baa947161442b54a190d21cd434c549190d221243004f37803e00c41404f338e022102763cf3329223cdc0d68ec69fa747dc4494f339e663f4aa49c7c52925527e28884c8a93b0cbc90052cf807a01ec967887c880f08b4203549b812a025c11781d8a933214c44954978dfe2102a4ac84510821a94301549390f21b92799cf3303663afaa48c1a703523a7aa47c30704a60a7aa46c25904b61aeaa45c09105e61d6aa44c24b053d521e03482410e414e5620d9394a90b137420a861d08c1520e30e845ea903045c937547f8126136c402547d860207cc943547b81e203ec6ea502ba8f616ec2e2902aa8f744a42df9028a8f307fc1d1819aa8ef1b3438a547583f603a2a39c4f508d951c612682cca8df3bfc0228f4aa2c30fe43f287e70f7e21c48b04a558cea2952446c88d10d945ee304917b0dc951b639a8874a7734ee422c546ba55a15a2a34c10b02063a9aa33c56509593b7e17982f51dbd51960f481170305518e41f8884a8c303b401e9387034a0282a2fc04d0265517604c830901d1516e186829c8ec3120c3b054598222045c7495457825248ca937c06724dd4b7608881ad03d2060c96e8146a8ab0184a29c60f05015146030803aa89f17cc36e86baa89b0edc05782eaa8970bcc12182d10569512607380d5053e008c044544783fa048c0aa48ab89da22aa939c1e324e6052aa22c1ff07460c241f45443874647b2a0bc3ef07424e0a9fbd1f30fcd4fb61ed8335074d4fa605b81dc881b08e42064a558bca180a526c67d2121290e3118837108528be2e48971907e225a46cc71b0e1d181e08e819a837306e452a93e90c0e) (q (ReplayFast.packedGroup 6 0x1cc038839d214a1744aa5439d85ea0aac1ce80f7115a07bc97d48ad8e32247470b8918873b01cc0378fb91f7612142e88fb6850b106420b807300de01b40158e6b073a375c4568e732a9639c47028e7708fe3994ab78e2b0482378438e87190baa387407e82a7115e13ec14248af80da01cc6df891d12321a541f648ad9bae01b4735802b1c3239fc744847309a639a4ab78e311bc201c40368e41048201bc70480df01ba018c38e87190baa38840f180fd05ea0a9c1428e5f07e20d2c1478797250e22b4457869510c10a1617a81e300c60d3c1fb828f114a0a1270ccdd700da39ac038806f005611e423a8e3f1c0e3a0c733853b2ade38bc6f0871d0e32175470f82a7123a246407d80630d8a4abc43691710e261f0427083f7114a557270bc88d255d37860b285e09baf01cc0368e4d1ca211e47274dd59cee11d4736489f8dba0e1a1cec419082e39ac1ce889e88ab0bd412082d908a9074e067801d03a511563c980a308aa1d2c3cb829092770a9ca87489f81c20374295851f0b610e7620b839d0e9f00ac22393d4873b4b4c20b84191cd612f4261889f0e9e464c2e980e101be01cc0388e8d076637541ce937f2b0624ac324951b12753756038806d28f6018c09d8dd71baa39047108e7b1bca38c470a82f50126136491e4dd780e601c40368e3d1c3a377c7158e11054e06a44594dd580e201bc0368e0d1c8a388c73e8e170a760bd40f1809309b252023a7c5d30ba24fbc3a7802b263a219a44fc4c3097a106420b8e6b0ba61744969802b2ade55ec9f7874f87ea1d3c1db82ee8e9f3894036947b01be01cc037806300560b3444f8dd51bae1d3c7158dfb1c3238b40f18dd909b2495a3a7c07100de01b402380a30e9a1d3c3c687bb06520a9c70d8dfd1bb3078c10d4dd780e201b417a82f31c6d3756036947b00e601c403780631bbe37546eb8de11bb2374c76f81e3054e13643da4e2581be01b401582cf059a376e7128dd705a2376aabdc02b082e55bc26184191cd601cc037806d23263a341d989272af6560416c8e2b1bf614ec7184927924e0c8c4725585a92652ca746c417083239ac25e8e8d2325560e036957b1c4a5606039806f00da37946ef853b1ba5389616982d91c4955ee4e1831f12553a3606e81c901c214a49a74e6b80e601b40158e871ca639d4a9b847908ea3a047468e6b2ade55e4386871d1386130c18f82ef125555e60b285dca97752ec955553184d6259220cc41908e2038406e957908f616bca98557981c20374036957b0b5e3a1a20cc41901c20374039957b22725526aa4852a88334b4c20b807300da00ac20c84f92a9655ecabc4419a5a6105c07080cf08e2144420c557f8d460d12abdd2d3094655ec522557d90de1efca59441980e601c4036802b21421064738557b8a9e2842abcce7308333d74ab784192aed552e03980712146552c8505577a0da12148354f5da26a121489d4417882e01cc0368df11eba544e7ac84851eb53d760368073082e3d740378deb1bef174c0b64deb88e2544a20cc2a91215105e6f5847d1ed60d4607080dd049348742d842478492091c393434d8c3a0c0c943928308c2005c20c841725360d441a686e30e4e21b26facdf508f237ca6f5c06d1bee01bc6f492d32aee37ac6fa84790a7637cc2e98a10aaef01b40379575841605b2aadc7fd2506470c943800f028d4b4e2d984a32ab64b4c03680e1019e11c427e85111cfd55c62f48612a47b011c91e556d91ba083c4f0556b8cc619842f48614aad3115414852d3aad655a427e8471005655b423e95710dd221bc43b87bf107e17342e3857f0b064b4c12f956f069226d44ae427584820bd402080f5110601e41a6873b0e7a0d1492e879104ea0a442f28600aae70c0497d52d381ea0384067807100de14447e090a920ea078c02082a9048201e4969873b07ea497403890a900de3f0417a88832a570a441a5952aaae355b423e84772ad655a427e84710946038406780710056144485491212ade41d41548918aadf183c9ea556d8946556c27e847101c2033c039956eaad755acab6556f8a2244c2ab6c4a32ab601cc89d556b88fa13f423880e1019e14448a5556989fa11c407080cf2ad214447b3464d8f7e0d22324c64d0d5e1922ab4c4fd08e2038406780732ad214447ac556989fa11c423b95131ea6111c2518662aacf43d423e90e0aacb11dc8695563802611820e9c1d3017154563079514aa5b06cca9655618d8a1c4aaafc4b70cd555761a7830124e5556e2a8854b1439556605b84ccaaaf111c3315227878e489aaaac1e92901554e06f80dd07f60fc2aa8c86f2a9f1efc1a1554d80e201b472182a71c65551613592a8aa6b09bc33c8608aa5b4ba405055219eee3932a8ec019000e4f3aa8dc07300da115c73b5417876a54829ddc04300f63f3621a87ef0e793e1e2bf926a9eef11ec24090d08deb1b6c1c086f493ff01cc0368e8708f644e2251d52709463e1c039807100da00740158e87215644e423d89ff055243cc83c915107063f3414049ff89f201cc03689fe89473e1c27c807300da128c48589050a9627fe47f843f093d128e039807100de128c38d9219070a549c84686f721be3e6c36c93ba8947128c36d80df01ba01c4037806d070605cc1b98379234a0fbc1cf941689473e1c27c807300da3ddc4ff84a30caa) (ReplayFast.packedGroup 6 0x1d8c3bb4351825e0d426f0c06f02d93776358852c9baf0114077952c92571844493c6b50a6122be1a7888291530b6405147918ff21d3e40384a88c43183c13f45d184820a3a243c67d0c41115633e83cb28ed10661da819c88071f141a4434d869a393424190d0869b11f423a8e4a85b71b2437141c983921614038806f00da00ac1a684190ba2100c3a784df0506115473f8e091c8203fc17a84730a8639a4453956f29e238c49248241054e0a3c1a5834f1cbe0b6c49385d885b7059416d44558e9e161403684790a6a11545088165090d1d3e039806d0b0a01bc7388e731c0a16ec29c84551421100e20c807300de100caa5874f090a3edc29c95388e9f01cc7ae954b0b0a01bc01591311f72120426a82ab05ea446cab7957708aa059481785bf1152485222ac1650bb5100e038806f08fa11ec85488e51f810d360e4858500de018c015834d0e9e37ac201847708fa22bc4958f2f1f5e3f243c880f7055655bc8ca8f851efa010426181e708aa3ae2495c1c90806150c1a6874f1bd611dc23e9539115f1614038806f1e8e3e3c84f90ad0f22150c457440383920d343a78deb0b0a01cc038806f0806428c7a18f8d090614e43c8909b115e429a201c1c9069a1d3c6f5858500e601bc031802b08063ee479584830f2203dc15582f51f563ef4ab791951f063de425e804103ce3ed403c947f0e75100e17a834d055603dc0e481f10e9e37ac2c2925125f60d2c201892a9b831b949128344925701cc7ad91032af2249e06f80dd0e3a0fc2486c0f705560bd4402926f0e76001403c474f869a01cc0e4807100de1d3c86e8f99211623962a195388e9f01cc0e4807100de11f47ca90852a2e100e29c8904869b0724039807100de01b41a68e4d1c7237fc72884df0a6a11d417a81f11c9637ac2618ddd02e6229c031823913860c7c1938793000a49ba1a6cdeb0e9e07242c2807300de01b43c888e51ce6382426f81f10a86243403688a71b8201c47208dc300de38240398e7300c61c3c20191950de2270c7108a1d143e0c9c1fb834d10c124360368e8911cb07243a785850f2201cc037806d121a381429c88e4921b16143c8853511cb1c3c38e9528915f00acab784c305de24ac387871d063e270a3c8c70d2af11d3e0e4858508e201cc037806d1be237b46f485432a520384067851108071c7438784030bb9174603985d12a2611f423d8f628ba301cc0368df51be1121e2de8e1e883301cc6eb841908fa11ec8754419a1ba105e24290da850701b4139828308f23a0a1fdd11d090644ea1cec47708fa44aa139c47d04e50b6e037806d1c4239fc70485bf050b150c508428380da3a22139c47b22950726142827308fa11ec20b8419073a0b6c20b8419050a09cc1fd847d08ee01c40378487039240a486a8faf213e03d40f1888305560bd497d834b2aa643fa0e9c24524f5072620b8419050a09cc23e83fb090e01cc038806f0392559c82090ad1f9203d40f1888305560bd497d834b2aa644420e4c41708320a14139847d07f6121c038806f00560a0c7be8f8f2ade0aac17a8f850392074c75c82d911c90726037847d00e23e3c12080f501ba018c1d981c91eea023c0f092e30e764974ab488048507105c20c828504e611f424392d300e200ac07b8283202255bc0f1904b00820ab403c87410f1a085410d83f507ee42542e883b30732074c7ef81a91dcd174606f80dd00e207241f48fdf06964a62243c5d302ca43ca141c28504e611f420b84bd0506130c16785d1090e024c78c4283850a09cc155847d082e11c40e9874f088e0a0c3c88efb05b2417a141c01d00560a0a456c67904de0d24401d4b50c111e464568e188e9f0aac47245d185ea0aac23e802b097a121c7658f192ade136490a8ed8890f0aac07b803d12190fee1ce870e85b737848754273882e1064142839d00e609cc16d84851bc2436a16dc0731bc24372139c07307f609cc89d427585f64a22139c28500e60fec20c84170ba2174c81780f500e2428c96982732236010c13a82ab00f109d603780731f72174c81781e301ea01c485180df01ba1d043c6821b07ea220c1fb834b07e2440a139c06f00e60fec7dc8419082e0a142e885d3205e03d403890a309f200ac215956f090e41b440180410552090497188450f7e1cf43c8888304ea52cc16d827287f7106420b82850ba2174c037806d02e60a142418419082e17442e9839d00e601bc1fd90331f7a447407a81e3115e1c3c03780731f7a01c48539553220e0c0497d82a90e9e41c2457c06f00e63ef403890a70696220a1fdc2850906106420b85d10ba60e7403988af204a01cc0378fab00e2426c441834b069e43ec49383fb0e1d249e06f80dd07d21c3c03983b3072e074c49390bf05a63c1a457c419082e0a141ce802b2ade130c38788eb115d386618f88f6915f11c420b88ad005655bc1428483088e22ba6dfc8eb01ee01cc03890491dc6010416c890da4fe21f2457c663070622ba475c2ab201922be47588f7121a23bc18f8675124e50f41d982e90fa623cc158915e915b0e14aab45d1873a01ccabc90de873b01c40378063005603dc1ce847b08ee11f445682ab0ba244a48a48fc722a255bc2eb9079207e130c02081e308aa3c8a2e8c71d01be037403785d50ba240dc7e0888306960d3c1f8910a915b42ac2e890a8873b)))) (q (q (ReplayFast.packedGroup 6 0x180a7dac52b0d621bda7d8c6cf0e253ebe01a802105011fee3fd800300264ee27d5c24b05413e4633a86009f0b17ac3094f7d81ee1c8a7bac6b906f13d76927807a9eb7014c94f445d882211727a3d37702e93d0e168931e8e4754743914f2f89ee4cfa795c6d30d921b3c6de48558dba17a4322427384e63a0c42a8e8884e709cc7ae4e7b807a39ea78cc12b29f13c1e0368101235d3b9e027849b29d13b8e1208301051d09fe126827e9dbf08043034ecb8d76108475cc5f5007527fe36289fe9d67104c2564e8d87e60fc41d883ac9cfb18b4a804e7b81da4be2737c12b0aea48ca735c2ab1f21383627785730b5938262fb84b50cd52a267048e0d14fa09ac5444e0d84ce09a454e4e0994ca29dc1378a669c070b141734df78cfa1c5444987cb10a20d4c35486229487179452a867d148537d602d80b89bd710cca0d8500904b1b1c2f288250dc90926196918083a31874a8241c9849207440e4806f00e237ac23e8f8f1f9211dc7d795151f0a090417a82ab252637d439d4deb80de01b40388e091bfa11e423a8e071c0638346f58df71c1614d4a8a8dfb054e24126fbc06f00da04bc6fb4e478fd612a271bc1b31c6d391639d80789beb4974a8f82909b7f19d434c49ffa4761c4a49dc241127523963ca8290914f518c2e748a18ae606723f0c1e301f649ba2ebd2c70f52522a2cfc34b288916568e28460850702340498ee4849307240e8812f00e2092423e847708f6175c2ca828321524484a7280f725260aac17a873b24ba545483a9397048254aa2cac1c9025e01bc036816d0b2a175c2e9824903a211dc23e8071213e23948944595839204bc2eb94e50ba6082c2d981d1049211f40888dbf00c612f426189ff03e2137c2a186211142229c4e187710fc21ba42ce859f10f21fa41fc83cb079a0f1c07b859493ff07440e4803f08fa01c48a890ab1e464514046841525261ceca43951520f1228606f80dd00e207c426f85430c4228744e1877107061f844c5859f07960fc4a9c90948baf072412481d1007e04446df812f01ba033c037806d0bae22842a186210ed228740b6924b070a4cd411e48a183a2175c124847d08f6128c6f5807121520aac48c45d788e20384067851103a2092423d847d039204bc07080dd0bae150c8a4921d0b51175e0e4824903a211ec01f847d022204bc037806d14221ba40b68877041620fc2e685cf0c42160c3b3424983a201c4036824908f214ec2eb82831c7e2284508855103a211e46df8a11143a0e141c18fb12a8d22860e8824908ea11e403685d71cce072429d812f243a04bc06e80cf00de01b4014801d141a05b411788cb033a53ac70989a525ba378c26080b91cf20ecc2b2870f0baa3a022ebc1c90492074429d812f00e201bc6fa820b1bd616cc2eb85d329ca270c4508a1d0a5a1ac435c89ff07f20efc1be898b0796287a4ffc7e710e24abc50f48a18a76044409786e1120a15542968533103a1ac493486f30c425454aa64249839204bc037806d02da07440e4806d1c8a39fc23984d31cd2391c45080ff0492044403680630e5602340498de5098239ea124c06d1c8a39fc0e4812f01c203740f8824913fd228603681d11c8a39fc6df81c90222134c45080711c8203741a5834f1cbe4a4403686951d15391e038806d05ea3902450c07100da390403183ff1cbe0bd407f834f03de1cac1bf88a09c8b07440e4847101c2033c288811101ba01b401485b30ba63a1c0f884df0a8618843b8822f0fc2232c2ce855b033a38540d685651bca12fc73d4e2da63a1442712c4d91c0b10542544dbf80da072409788eb80de05c2310c1f106a3150c0a341d1839201bc0e8806d025e05c20e8c4711c4a0d440e481d100e6188447584c32a960aac17a92930e764974a8a957704820a4430c84470cb923ae0398e048c43188408880f701ba01cc038806311d63d7478a84bd214e44bc17a92930e761cf493487492766441c1ff94611c8a44fa475c62101ee00fc238807311d6552c949873b0e7a49a43a495151c5a3c3c2428f1091d736fca8a88ea9b7f12f407b803f00f21cec39e92690e9254546df82f51c5a46847234e2d80e600ac05080a3035a22a416782d31c5a3f5ca2190509c8f01cc0318f131e1a39160f8947e8c4303dc01f807300e201bc00e802b1f1a3ee415584851f6e01e47de873d0e92130c75980a3059e0b643108f829c6f0b6404f4e2d80e601bc7c1906502224eca712c1c91c4704bc2994e1983de55ca702cf5d09860fea6ffc1110265206e3648545103650921a8cdf5039107460e4835103a137c60d98df08e4b024412287249be303bc05041d180da01cc037812f01ba00a490e8df11bbe0744708819d038a05b20e8c06d00e601bc702812f243a37c46ef811101c2033c00e81e9028e1da43ba81d1017237d44658a0d0a6605f426089a51cde0ecca79870f1cea17548d64df580da01bc91441d180da01cc0378e05022207a40a3876924961dd46f88ddf025e06940998185009a39942608e6f0aca39d40b680e101ba074438785d50b5137c6036807300de38140888df11c2207a49a38dec9be30114036807300de381408880711c7a0374014819d24660694099875f0ec649a43a593b3028e396c05d83a3013e0b4c7234351839201b4039806f1c0a39cc29c83511ce937b6022935c9bd3) (q (ReplayFast.packedGroup 6 0x79caf9568d863a2d72a36c84111221c4a998d65128da4cc2b45c875109a188ab44c30f05394fd61969200a56b4fd43e283430d4e1a8c95a56878da21c526fbc6d11bed5a1619686cb06a55a0e3638c78a93f025404d80cd01b6527a013c097004e59bab40d669074d59fe8e38648acfb1c7ca7a54218afe5082b3dc6c50d961b1c66856798a9a311aa10d2cb0b0e5082b3bc4ef0b5d5206a40883caceb59cc634858718bd59ce2c6858918a959c60fc81d6acdf0ea41d580992cd159b604b8099075559aeb35910d0b8a4082b35c5bd0b76407280fd01f221616fc887566986760cf401d524ba4961d52900c6c124014fd643c93f4accf132cb32c1050a21598e36486cb195d59862c3942122b549f6033927cacbf194437c565d8e364ca2b2dc20b0809578e09d95e2acb319f48f1557f8a261aacabf56578d621bca7ebc3db1fad595613383429f63164c7d856538b265582b28c67d0d31593e14d964d8c96191cb25c4f5238d592609794bcac8f16342a689feaaff55fc2985645a36a09eaacec5152b39590ea8a87aeac83099cadf563f8d9656cab1ec03b06763b2ab1dc71b27dd58e613796358d8a58d2b1bc81910514fce9f9869d0d4e52f2b1ad2af2c6745f443786a92a9d54fe351953eac63015c05c562f827614ca0ddc583037558b633c8824ac5714542b355938b12564ab14c3cb0e2d589e137826b162958968f98346ac4704ec2985621898214cab0fc6dd0bea1aeab0ecda10afe36b2b0dc26f04d62c6ab0cc5151b25585e2c985891b115856b0a8d9d0b022be2b0ac57f0b062bc2b09c0b32c231124266560fac1e2a6c2c08c60ac1f15fc2c18a98a7e71af49f9560d84d62c62b04c6c52c11582e1378b12ac131b246c156078afe29cab02c6c70d923652b01c12f2b3d2b26563857f1591580635b83a6a7e756cc43186a327e557fe8d98648abfb153c6c255fb84ce2e2aafcc42b209157de6378583154157d619a83e5074d57ce07d893aabe3083ca6b55ef8a3e57b6030805d0a6150be360942eabd70cd436d86baabd347ccadf4fd786fe3f5a8efd1df283d579e19a83aeabcb19e44204b0d84de09ac58655abab561b8aaf1c22d03b9577e3e295deabc3164c6c255df8d460d0aaeec20f2b6d576e08180b8abb3099c5c15385833a4e141d555d784d62c72aeac58d0e2520de41b886caba71794363917caba30cb436a8726ab9f52d41a455cd866a572e36e8378aaa3554437355c98cf246daae3c3bf074d571636386e4ab8708e42ee55c184de56fe19683428807100c385542fa85e1c2aadec3b1066a0f6c1d455bb8d6215e2adcc20f25a156de1e5952ca7c31e141d991d102ee4f8404e82eaab6b149c0cc8578ab671b0495a52a5a54a22629c2c19d270956c619a83e7074d56be1d381ff033946e68dc8602aaa30cb4aa855ad816a0baaad5c86f104e456aad4c4e50a21569e36c864eab4b4aac1a2832d190d568e107903eab4305f456b559faa0a1b8aacec5930acd566e367859324d556664b885c6ab2f03941f855958b0e1f32ac9c58d1af9504e224941291b30edc46c55918d7a1afc639558f83922822ab5c1c9140926fe0e489be8c2f55ac30b558d8d7a1b044ba52f98d924be2ac5c3092b1307fc1f75421904e5082ac3c1090111560e0bb93e4ab0300d4919557f825e0d12abec50b01d155ee38c870eaaf310ac27c9558aaef1b441e58714aadf087c0745569825e05dc0ed5567a4064d8aa4ec7010d8252728fcc3c7255e47e49b15557a55648949575553aa3e506ea0d8892aa9b481438a54cf8882533aaa5c3772a8f07f4091819caa73042c288552d8e6652ca904c3bf241154ae420886310de47ccabf86e4aa5319442f49516aa4b179433a9490aa3f1b34a92551d94aa546e1538622aa2f1b643225515a3e60d22a89c7bd06855416326886ea9f3164c6c354f3877e385aa78d1fd107153ae1a491f3105153a60128280a9cb3d1c0b95487a7ca480c954488d911a1b8aa41c3c71a25520640c8544a8ff193c3238655238d51f632a8646a8f7110430a546380c21332a30c443099950a6abe86e6a84b112c13c8614a83721c495753f3a3e60d129e2c67d28ed4ee60fa80e8a4e7019c93953b58cfa27fa9d3c37f06e54e5e1e38872a71f19d43854955839225529c3c6c5256d47d68fa83488377083c0dd537383ea08f29aed1c70c894d1e33e94aea67f1c049f953378dfa1b1495a53358d8a1b2c61352f98a9a4ad2971c0f9266d4b760779372a5a708140aa529d81f24a72933c70124cd38de07d8e36890f1b342434ed585a23b5294fc06928f9223e0f8888e9f7b13d49d3472f81f21cba783c6751f7937b604a8f069153044c6f64725808e22a21fdc0690e490e761ce83faa52707b4a795289845e177293fc4e12905495e07980a0a47b01149e2456f8a2a15ba91dc57f285146be079938e85670bf415951a789b245622d0c1f30b41222e01e888a87db1af41f651958afe469a759c4d11d6538361008e0ca2ff08044504df1808a37c28a2c3cb10ad44fe1039290a25f07ec9c3488780ce221a43ec0ed10f93c661008f18a23b013ca7450bf84024ed2856c30722fd427e30e8722a12b023c04893e4a0cb13dc18580e8a09304bc29850258dfa1bfc51c501184de0b72806c2350bbd3f7e125829c9faf0cd41ba4fbd84d6) (ReplayFast.packedGroup 6 0x4daa142c1c913ea2594508807300de007401584a31482195451e828104d63e241429070948317a403980712add28464e780e101be1a3a4e7c9cf142229142518a49039227d4bd48a410cfa01cc0379531147a195c7e78285228554c652481c913ea5ea452086cd0cfa54749e283bf2f5a54f4a988a42af5b01c4037838106e554762f2889111262114428951caf5301cc03886550c9128464e78a111482292436386e510da45c443787bf039227d49e283bf063a5ea44b292ab255204bc12f826b147a1114bd5c9270c295ea649a89af07625e9e9fc82c52c012846039807114924abc362886d22e21f1c2f8864f14221b744c78a4901be0374039806d063a24d433682c507e626bc19983d106a61f041aa82ab0a86396a4e7c323139d5e9632097308e5b09043968ee294871b345214e37808a38dabd1c0b70995403638e900c9bdb081c6f64e038766380a392c0f10e494a2638c9288a47b03bc91e57638dfa5d8aac8c6c12b2145b636d916c84931b04124555d80d25572395c0670e5548460f09210881b1c7420653bf83ca4efa99dc2fb2675556e033955aaf43078cba9579f8902010c03d47998f321d0403c8007052155560479554af3b014c90b55e58d7e5792bcdc5c712e21f02a4ac6bf2929537691980ad29b95e6688e82e8a543042c95054658eea5192119c2330dc94fde9fb9746af2f083c2c185c8af2b162442b57938cda42b43275791812a026c265578f812e026c2be578d873a3a22bc5d0f30a8643729c1c14f06f1009e1da80970132035c06c9383004d5e262f6843d0c215e1ebaa857caf0b0f1c61557838d6e1abc1bb57818eea1cf2795c6c51e5518fe31f86baaeff081c1f7577d8dba192abbdc51f0a4648cabbcd41d03f207fc0ec57778bde09dc309577583ea48cabb9c33924655d26ba48d50aee300ec0c7966eaedf16341bd576d827608bc2ee81d51e3214b2bb5c3650d7545be2c2916f07f15da6197975aaecf111c26656618afe5982bb2c70118695d8e37f87011a0d5d8635187c0ab030ac49b154cd812e02641d6504f8e1a0772826d4cd20993bb6ac082cc9dab3b5477682d9209d5d5604d9754aebf16b47069055840e0ea2779d05505a20b6477950559db20b4c82a575d87960f1c5d8575b878e0e3abacc3c1184d5bf60c896fcae7717ac309973b2eaf018430852578092495a9ebc03527ad5d5620e803aaea704440a356238a3e588aba8d6171b0216346ce47338e660d0ab6ece510556422a795cf2b2db95d3e186829eae9b07140e38174a28f1b448a3574b8a865552ba4cd1b0782334aba3c3c707f15d1686490f30e2243da64dc6dd2e6a1aea645cc8b19355d0e1e38c7eae8334342c68cfaae6700fc03d572d968a2d541e08b64a5cb5ccc9728b369c4f5cb471382ab208d5cfe13392a8ae7b5cd41ba573b8bd619c496a8612ae6b0cdcb9a570180e2037cb805739840a05cab9bc1f321915cd619c803aae670f2c1e88b4691ff072447f5731861e0a7a486c0691219405e8468e531f36220c80b4c9b99c20f4464d572fa116417c1548e50a58b0f1c3e092c507215cb615682a71c715cae5248a370b0e287ab94c38721e95c9e72a97258556423a90fc5150b26487ab91d163007604dc296572183ba076c10f9232ae3f1614a0d571d816e1322b8dc6b906e94cfe360933e99030f1c1e58c80ae3308bc2ed571786462caab8ac58d0b122dd2b89c33f08411fee03587fa99170f2c1e38c8aae2306342be570f8f96224ab86c11f02421aeab6bc6c52dad55be32886d90c9508ae115956eae1707e41f7570987060dd2b83d2a9078e559ab82c32f065a3212a53d4a7255d5c0e1e393c4ae0301bc06e83ef06e55bfe19188feadfb149c2bc56fb878e2c82b7cc59323c5581637292af2c095a0e37292af2d055bde1e383ecadeb04dc0eb56f398320f4461456f18516305aa0dd41b2ac15bbe38f93faaddb0b14a6c43df87ba0f7ab75c3cb07d9200e4018342add3064c2be56e785b239eab72d0eb2dc71a5487b56e18a425b7e21c852aa40f0ed490356dd8d9a364ab6dc0d301a20fc2b6ccc1304de31da8aac6cf22a95a76b4e887eadaf1b3c3688cb4adab548c38a522b8db21c64915546b8d9e164c28a946b0e255b4e38c8a5a8e730f2c39c93c4ada3143428280e8a5f31af497c56cf8872588aa9fd53f0c055b3635a85212c993ae62f98eb8a2ab20548b885150b26151c3e0814122a95b2e0c983a8ad9310e429856c7ad6a4b2a446c6c511195b160bb93dea9a3534443656c3885614ca9efc54d27bd5b0619686d110a55afe95f85008baf0bcc2eb54c7ad3a1ef242cd4c710b15af636785150b2651ac3e056bb81660772b5cc84714a9575e13795d6ac1709acb0555e984de57a2b5bc32d0dae214ab5ac17703ad28be51787c0ad672454b58c6b127fd575eaeb8baea637162498d5205a28a4814adf56af8d724ffab56c42b2c5d590e137964305b94fde9fb8344ad5710fcb17557d8a0655f29d1c19327455aa6adf826716d95a9e5ea826916b55a96213846ead470c3ca7b53df8d924f7ab50c32317a14cde35e9336ad3f0c7c18e8b5aad3b47f42b4569b8b1a547ab4cc32316255a5e02d81daad2b099c5c45693acee15f2b46c1650ded27761d689dd07512f5eb468bd706462c52b46c31f2d195a46125864aad1f))) (q (ReplayFast.packedGroup 6 0x428c4a381bb027622e20ddc95d050a037401481a5033a40040be894b2b7a173a0b5c28501c203742d7807300e201bc28f857907b2128c2a386cf037625d42a6913921563f1c2a090a3128e4ffc45c816b0b9f4694ad1894e8377147c03182850376128c910956a83771b3c28f857902ee04bc06e807300e201bc014854d227242ac7e385412146173c0d281bb03360e24a5e888d06620c040f793b30fb60f5a2e7c0710a3e15e406e806f00524ffc0cd88bf066a54f41be45478a3e0724a9341bba7ba06ea1ecc2850a3e0f62031c28500c628f425143d9839248845204063850a018cab789650d620a141ec93ff2ad90f664b280632d6246940a6ca1d050a038406e807300de28442d78f7f0a7640c2052d5232e8d018e4b28063029a038406e85af0946297c14280a50d6201cc038806f227242ac7e38a49112e20fcbcb93ff11b905364b28063014a0a1406f80dd029a287436d83f1139e287c1e590c90dde44420a6c14d00c62844142435f80e601bc86e85431f310536142858d0db61b644ce858d14b201c40378a4513e9029614289e1014a128a031c96500c60d7c14280a5938616344f2406386be2814142835f0a8e1ac42c2857902ee018c10782850b0a1b0c371886f0fa21efc052858d029a2382052c6b107b24fac05240638d620d7c2c28579050a151c36186e310de1dfc3e8889b12ca018c2e743d98d62287c1e380a4829b230c48e40a5919650b44d24063850a1b0c19180630b162412031c2850dc621e43f4832706460c7c2db85830e120fe417b81f310de1efc0e4807300e201bc03180cb0eba1d543ad91c30fba20043a49249014a22cc95594bd2b3e0cb419883d91dc61634998814d08be3e32459c06303e6201439d875b2492032c8e1876500e201bc03688b3000a001c025803f2b7e1cac1478dfc916707cc039807100de01b403e88b31bf2387470d834f02224d12459c2850b060374067806f00da08f40e28dff1ba5173e36182850dc621e43f483f905ee07cc358858510de1dfc3e8889b10ee20fc0e486bd00da018c2e784d501fe201439d869706464ad4ad993f3009601f46e1489ba7c6226a2a3c35f050a3e3c4ac435f850a259436180e101ba1b8c4369171142e429436e85af06be276ca8f89e486bf0d2c36186e310f21fa4038806f00da48a4459854707f2082c80b835f212e39844418fa48a8f1b0c3718877107e5e5c47093b5069621b440a886f0fa21efc48e88c3146e14549ef854703d249849e9876907865192461c6b1285a26ec2bc92a92e7e05dc12f894327ca0eec45ac2b105cd22ce36186e3276a21dc41f97970dba0d2c43691710d5e22344ff83cf078e0f3433d93d3120e24bc46188b327f20c6c45a492f8d6250b44d94907920e0c6c49753d38dc621dc41f886d102a21bc413857f0a2a4f7c8ad85c70a8e023c268927ca4531b0c3718877107e5e5c35986b112f622e444683c7077e252c1da942d07525b144ae50a58d861b8c4369171214a48a44bd9145128d48a685282850d861b8c43b883f2f2e25943589228a76b21dc41f821101fe173228cc1110a32151a914c06f00da4ffc8d288bf02da0cb4b2450a592ca1b0c358806f00da253c4c1832d27fe469491494bc942f259450b86c30dc621b48b889c31316451450f4a178dba287c9da8a169c8719b415893e493e30ed41d4496f894e19aa4b2d63512de42944b280e101ba16bc358972b2442038406e85af050a1b84361807100de01b4ac781c90dc627fc44689f110de21b443b8305077e15fc28a93df104e205441f94d127a6456c2a385450b8e1b7c4c38619069e1cbc721572bae56287abd4c1c913d55cae0398071215644e49168a170dba262cadd888cac6b2594142956f8a9a1ac42a89527a44227aa4b7c28512ca25bc2a68551136a10fc4f5496faa4e25bc4b286c32ade05ac4ce832d2c924872ab7c0e101ba16bc85289652ade072444686b12b7648844c355bb80e201bc855834f1f8d55be0b595269367547c4d9553d877e2232a98c7d127d505ae06e806f00da00a41bf94d107b6066c116813b02d5549e07080dd0b5e56eaa68c07100de4e9a451c17d2595226e44d9095285a228a9f5c32f071d42961428a3d839228f45204fbb86660d4a4b7c965050a25642a680e101ba16bc4bd858d12de01c403990a500de3eec44690df069e0dfc4a3496f850a25644bd858d01c203742d789650a9a01c485586c3245a25bc36e8947214615040378fc6a45b18744ff50a3911a0d3ca6882da9f1f16344bd4a498d861f04389834f0c3a266436e8a52940b0a14b95858d0b1228324fad22d12392596142807300e201bc50284a30db61b64a93871b139e27d42c68a4514b2247414589651f1d27d63588a1f0b1228344fa8578948b01cc038858d0a8614e452c891d0516428a520c9eb0b1a2822502c1c9140a28f635892209423297c2c68a1c93eb037401493ef0e1e0ee40cd49cf931616344ce49a98fa20e32497c9a927f224ba1bcc07100de1adc3578378935f1c041978726931f1efc380832f2afe1c9a485c67d1f7d0a16142890a92cb14d47c6493586660f041a9428592ca28440e489f5126a29043298a3d04d619d41428a452c6a292249ac285148a28444e7867b0d661b744c78a49295e0fb418e89af077e24d47c4c3b327d52906508807300e2) (q (ReplayFast.packedGroup 6 0xeccbf682c12d015fbe28f96deafdb00ec0cc966e895f12bc2d18576afd7026404d936cadab17bc13b92b286630f1cb6a974682630cc40988344afd3160c42057e7862219b2bf2c4f126855f8e2c2940eafc32114aa7d54f0d521812befc573235905260888148afbb2c041358a7aa9631b2ca5857db965631ac1348ba6abf7589cafd8c04a2f719d48bd57d98d520d0abebc7f710395f5633a8a10afa74c1c3bf57d18cf25ebabe7c2350bb95f3616293ecaf970bd414857c989a61402be3c7f70fd95f160f79752af8703e4bcf57c1840e1772bdfc6cb046515060268540af7b1b741be57bb8da21bf41e89234af7317c433657b784d6529abdac30d29ed5eceb86803aaf6315f476f8576af5f09bc50857138d76193c9179712af5b0b048e8572b8cf65282b8dc67b0d315c4e186836705395b161358a10acd7097c8be56498bd258e62238610ac6b1bfc431563384be4acaaddc4470a5556ce27b84ef2781415610090549f770a2c7dd559f81ee567aad1cbdf278a2f6aacfc0fb01fe387a10cc5bf0431563e03280f705e6032a916c039006200ac01183b52d011ede91682ad0f6d563628f9432aadf1624ab0556d8d92161c8f053418222078c9a0554197962e741358b0aaa7f017c295553d87a20ccc1c655378d961b92a2dc7950e921c92950c67d0d9a478a6a7c09906164a8266fc6b12e3532666a78cdf07a232621b6c24b06da516a84fc4e1213d3f3602184131f9a54c6076807caa4f079407e875caa471b541458934a9e7139c23654d1aa46535aa5ec5d9021617729b5d36b0d1d52ee9ad8025011152665c98b3104de2c6aa32c26704d231caa18d4311842099c5de543184d609a45cd53f380a65912916c04124594f76020807a8f731e343dc53d385460a7c1b1922ea78f00f404f53b58e3a46129d9c117028d4dee8da93d4a6b31a34163866ca6a30ee40ec5345a91a0b32998c1ff07464eb2912c54f0d921b8c9129654a5e3094c317829ea5df156c0ce47b78f6e0ca2960c6e10cc54ad617b9254a4eb18a435d522d855a01e2914c53b0aa5429685292b6a42712242335209882a136422d51dd807a01ea8d2c6770cea2f9a852c6cb0d92327a851c71d02ea17740b6852d06fe425e10294eca03f0ccc1c750178402066a7e9c36d06c2101275ec091011e3af21fdc2fb07f53f1e01c80372e253e3e0f192c102893e368c885e09eff42141a790c28feb1fd43a84f7d80a618441404e1b877655ea6ffc1090936144488e84e5099537e638c85e09ba703f49ac4dc3acd6407a52cc5e924252926129830705392916276842308dd29062488088947b1ffc22d8a378026006493d4a3188f24dea472c4e30d110fee1fd88e48a2f49c400d85172ea5285e18782a29423284434f953e942358cc3724a0d8b0e50c2502d4990f8127d633b9638844b08944e7c3e3080926ee4268894936712ec2bb49a58f8a4aa24b7d3c5251e29524b2c37f045a10124aec5811081252e07f84d50f69250e0309754925f47fc2b449078aca3f72474c2f51ef923863688fd310ad23760fa8097021649d2465c06525e1230e04c809505d223a245fc635272922e60f885392ea522ce26f95069137134c29d95068fbb0424036820725dd1f6e04c830701d11dfe26c841508b11d8624493668e4f044c0f0818484b70b3412d866a8b97048c8bf4401807e1d821fec40107fa1c3a2a3c1f12689150620884750865128e6f893c7110d0f662f5866c850b54c43f2424784d655020ddc12f287105ae2c187cc829b17c49fc406380c6038406e85af050a01cc038806f029a1bf40dd86bd0d8a0f64a0f886d22e205ac2c68717227242ac7e38f312b760c042a0922d022207bc0a2824726a105ae0dd814d07b2018c07080dd0b5e05ac0e4807300e201bc89c90ab1f8e3dac4ff888d245a138422f811103de1ff48e1814687b305340dd86c5050a0724031807300de01b42a689eb243a2814506816d0afe082c21f849f09f21b948ee85ca83770a140a680630376163425193fd2ad506ee03181bb14390536031806f00da05b4105814d14be06ee0b584a2829b287c142854d029905ae90e8a04829b0b6c43b883f243a2814a188a3680c7018c0a6897b02d6287c0dd812f050a01c4037813b11c20f6452f86c9297a0b6c195832d10f226743f4837f06fa48244f243d9922a27941afc323123906ee142807300de153452f84a302ca14e429a85bd1ef105ae0a68a1f00c60a14037806d02d6153452f8915027646940b9416b829a287c07080dd0b5e0d7c2a3414d80c605ac50284a3029a256450e81bb13161b140979584837701c403781bb1c2e0efc1be8335134a0f1c1bf89c2837701c403794f306e505360b58a050946563407080dd0b5e06ec1ec8a3101c203742d785470a2a0a1436784a30dfa04bc09d814d13320cb4a5987bd22e247f4393871322b6178c2e7c67b12dd151e039806f0a8e3e6a0a6c4a301c203742d7828502ca0dfcab6814d207d151e879853b21bd0f660dd95370d9e0a1409780dd00e601c403780290a9a44e48558fc70a82428c1ec81a5033a4004930876f24922234acf82a91dc50f6636782850a9a01c4855806f1f8e01cc89c8541214606ec09780dd005204ec0ce900103d2045c93087690eea52ec0c141bb8d9e128c142807112ea25742a685152156) (ReplayFast.packedGroup 6 0xa8c01180390696022475698651d2a4664c4e849b1d523a847518ea73062471444d407781c6374403b9489318501de7568dd100ca077c07186190c5e18d43198eaf1d46138403b8e91040607f40fb8e9f1d263a54182808f01ea4c043aa8ea12516617c14e8a49047e3a6c18e82b2b0bf037406b829b310e0dac0a994511d2d01de756862f1d5e18d475184e11ba262ec03b8eab03f6617ac5dcdd101c60a7412598c2b0bf62ec74a40779d46150c757861903be0d2c0a587711002631c23080770026005c395830505fe617c74f58cda38a052ac65c0e331420a7a419c8330ff963262128530b18f150c22f52158696292474d82ff0122038c14e824b1d2e008c15181df01a24854044987308e23a8c75484e10a7660b407e8ea7318b126c75652159ba2485475684e10c6a3a8ac5dcdd13176630e1568e96b183077c18284e1317a150c75582011d265164c5fc08f0e5562f6aad92730122004c74d84610c32523ac5dcead1ba203d4071824b29fa522475186190c5e3abc270930128aa3a82c5cca4901223a6ac5bc117011e077c0718756b16b0d2c14e58b38c6a3ab2c58c20302a9617ec2f8e9ab15f092ca2958aba2c61aeac3fc4d10fbb104c2544595861a0424c328e9503c661fc8c880890fba3a840118eab08220a7c2a186190b2a052aa45c61931563a9c1838e9b01220c3c757806705e2522c40288350f0e1a2407380e30e223aac2d785b30ba63a54c56c3f7043562ae187986ca6a707bc033834f26a64a1c94d8797002a0a529a9c00f00224d4ac54c2e905a20ab458758a7a6e23abac52cea5148a3a8a97fc2f305a21edc97f92c6b0f707c40f38e911d2a0574c3d8dd0b14761748ae98a18c5e3ab2c4fce9d24c63a5ac4ec4930c6a5124234587f803e026c0668ea51d5a022424d8ea7092661fc75158999d5661e4c4c589b871206940cd58999d5661143fb808501d6116400980091d3a01ec1b0835d0e7e3a6494f8e9eb12f079417b8804b127024417e9286810b0214c49989582be3a72c46c4d309a2135c7518ea531133abcc258a44810b05740428ea7311a3a7c1b483712e7a3a8c270984d06223abab9ec427231502160b0806f09a6134426b8ea31d4a3abc04d8423148a46ccc4486dd0c820214b9e5893899e05d41b2835906ba3a7cc468ea71d5a134c26b8ea31d5e18b4b52588d9d2a05440378ea9311a033406981091ba205d41fb836106fe0e0c74c82ab16c62d642a6854f16ba141c5ab588d82a201bc1a58ea9307637440ba836106ca0d6474c988d1d46109cc48d35b311f123c756588d817e0324267847d09b213847528eaf013603a41858e9b048a0aac926c28f249a0202c45c42323156226267809b09a6135426b8ea31d563abc21191c7010e4e02c43c2a9310b3a741b08e98a8a31084a28588383de3a741b08e90b1031a3c757587fb0fe078cc1d8e90b0ff4bc4035809309a203f4402880d01fa13445188ea8b0fb034c06a868ea5e30bc417982f505f23a6c74c92f11d5d61eec3180ff055a010403e873b0fee1a5475784f709e23aac752877f30f314d47545877820e51a46e89863055a0104c335873b0e6008cc3a8088b0e70354c39987589263ab2c39c039238d61c68e380d50111613626f984d1d5561bea8391911d4161b634a8eaeb0d71a5475358698a763aa2c33c0f900f961960b48e9cb0c711e4754586186c23a72c2fca4930bb0d6c74e585ba4c23a4ac2cc48d3025074e04881d2b0af02440498e9b1d4a1394a2e4e45852649b492e80031c89615693c8eacb0a70a9c1558ead1d2e374434a92791d4d614630e84e125061e5c22d801903a1613e07f8303055611ec84f584d89b2134c7528ea701361f729d0c00300224e82c25c62d1d594bee97d8e90b0930ed40ee5847b07a3a72c22ce9d30870584c20cdd1307f11f4754583d82be3a540f094471d2560ee0b08e9cb073187420884e108c147b6a0c93ea872f0e5c1dd91ec8c4b18ac3125483891639f2809c3bb01560772734d0131cd211ec890501388e611dc73f50098b8a16ec8044d198b7e404a668d4831a91326664c8d1907823342c1bcccd1a960f0468a575daeba325c1e88cdcaebb0f2c1e38c86991332641e583c719115d26ba48bb317860f445ef5749aeba2f041e08bce9917322cba458358dce333264acc9507a2336ac19c0f5042560a61d99828af4b13d4bd28641007211bac18c1e30a76052a967c0ed259d60be27a846eb05b49bcaad982b802e1162c14d1d103fe0e9ac13c2270bb5609611385dcb047097c7015821878e0f2c642581f87a25e6a2d6c5ad295203a2c0ec12903355d0e1e59742b03733f465b83c11a6960665918b0d16bd605e28a8544b02b1bf43808cf0b027015404458118cce13228cac9712329603e04d8099012e0ebc35c857cb01b5fac4885351812a025c9a854d1a9a24512c05c58706f560261d894cca3ff47fc2b654ff81360264a7f58078d661adc32255b98b0656e29fbc32f27ed601628a8568b0070cd4a6658018132025c19a91d0afff0f4493557fd835208523d3c099012e1e9abfdc3b1075554161359505255d5fe601c8037067d5eae22397aaafef00dc29297f58afa405c2bb4acd95a24f145664cff8e125b1255dcabb19fe160c55c4abb8b0215fc55d4ac99592160c2c08d36afe708b409d93e8afe3))))) (q (q (q (ReplayFast.packedGroup 6 0x80cc318ea6aabb619474a81e7250e03ac0445459854e615474b5215b0a63a628abc0430822138423a861908b620043a280f700f52d2e07a807a85133c64b89422ba91e3a62101cea91d5a464493c810909d2080c751806d002a3a84208847505123a9404d80e91d3a4bc4c328e9501f63a5c0b08e9103c614ec1a884e11d5e0c3c1858e991d360ba4153822a86a3556c22c428984063a8c750847525e2619474a80fb0126136474e81611d22078c29d982c84570b445874203a6ca009475691a302a7108c20d84c6802b054c6e8801508e20d4475380d11d52604c23f8ea082a700541a88ea700ef121475440159d5201dc74c83511d4e005426a8eab040e3a7c1028e91069e07ec74a820128b207042e283f71f1d00561a88ea703be08ac74a80151d3e080c0ff82071d22516475585bf1d5214e444d8146802b0d4475381c102a60a241158e9500ee3a6403481df0602032c3c680151d22081475585bf3159005603b8e9900d20d4475381c10512077c18092870f2e0d3c14a80150e550a261a88ea7038201dc74c808f01863a4c0fe81ff04023a4474f8eab1eba4d4a115c3511d4e070403b8e9903be07dc0fa81f922ae3a420e0c0f901fa08aa0a9c61903823a8c1a88ea702a63744c328e95051212347508ea90b8a07047518a4506a23a9c75284130a020a363a7880e8513070475180e508d9054e5a580771d320c0414682891d3e48540a94b4b8c32070475180e516963a84966d3951d592d2e1a88ea700ee3a6403481df00865e7c5a5873b051649a4402808f001e3a4c0a281fd1d21494e03d800908b5070692981c0a4ff11cc9bc41c186a23a9c0e08e9103ee3a541028eab0b7e3aa42ed84790a6a3552929c3511d4e134c0e08e9103fa3a4c04781df00ee3a6403481f71d2a03f41018e9f06024a1c94182051d56039407184711d5214d422f927f0c3262028abce9f1d265164180834f317d070675483511d4e134c03b8e990a76070474a986503ea07e46e88e931d3e03e48ab41c18a760d4475384790b8a070444dc7711046154a1a8c3511d59070603b8e993062070444d4ee3b07637421a8c3511ba2619474a80771d320bd407d83511ba2126c03b8e9924a63aac927955d011e003c74981fd03fe3a4474f9575069e3b8a929d253040a3a42929c2011d26081c74f80771d320d3c9668ee3a4a63b8a927c4df249e3a8a771ce9f00ee3a641a88dd124f23a5c1538ee2aabb0d446e880771d3201a40ef80cb238660ec748955d1d56081c1008e9f259a3a4aaaec3511ba2619474a80771d3255d4a2c81ff1d3e3d74aae557583be051c7aec5391d510d4603b8e9900d2077c75683511d3e07e410181ff040e3a547488e9328b23aac07a808f1eba55d4751924f08ce3a8417a82ab00864992927c4e309b63abc9278ea4aaeb0d4474f81ff1d26023c1038eab04063a4403b8e9903be137c2a1890c9ebb11c424a848f1d423a8c0218f5d0c41493e2118e7c86a3493c74881f71d2a03d41028eab00ee3a640ef82ab07ee0d4410d85bd1d510d469278e9103ee3a5407a81fd1d26023c1028eab00ee3a64180806903be1e1c3c688050f32137c30c83511d454a664578e94a49f01dc74c82ab00ee3a640ef80f72ae548569278080969701dc74c806903be49940478e9303fa07fc5a54f438e7602025a5d2fb1d3d226e1a78e9e8b2b199c752435189b62914752425581f603dc115ce9530ca37420e0c1df040607fc1038e9128b20d447554153840607fcc2d8e9080ef070403b8dd130c2226a03bc153038207dc74a80f504063a7c03b80e300f21d0c3dd822b053a29241258e9b1e863a5a115d8610381054e0e080e301ba035c02080431d2e3a84125829f053a1b741b5815328a1070603b8e9103823abc2ca8dd104aa485411542d78c6a0a7a12ace9100ee077c0718dd1045603d47548b4b0296470c3a0808100f211f40208ead1d4653f474b41c1b1961654aba81c084573a540fc8e9f03f63aac0fa8e930382632c75784e3060a03dcc5b41c19d2a07e474f81f51d2601dc07280e301ba035c6e28dc704aa092c1298e971d360ebc1c5822704562d3c535858303821e1438582d705d22c2a5a5cdd100ee038c75485390a763aac751820103f65e947498e951d5a3abc07a94fd242a4a640208e968b2b226cc32816f06ae0d8c2ca8427310d1656c32816f1d523a4444d834b1d2a01dc751853b30621dc440085951d56137c2de986f304e2dda2cacea311360d8c1ab835b00ee2d2c129948f319618642f88eaf0b2a19125a5c2011d263a7c5a58e9a913701dc071829d14920954c398e9b1d46226c7488ea90a76617c10382011d3e3a4c5a5c3af07162d2ac2fc0771492038c14e825501a2008cc398ea311363a440448ea90a76619474a8eab0b7a2ddcc6285da91373a6c10181fd040a3a7c74983af1d563aa41c58535169501de44d8e91307601da44dd85f113601dac2fc0e3053a00e403b985f310f6274756585f81c60a8cc508ea301c60a7401180d100ee02245248e9b0122077c75784e105fe3ab423898651d2a126c7548ea70a7603f4c16489b91361864756862f0c6a3abc751859589c203448cc8ea10696619474a985f1d4e126c2ca8e9f01f66302c2fc4e1082203f423998c108b63a7c3fe81ff040e470ca2c85471d55226e06880e3053e) (q (ReplayFast.packedGroup 6 0x9543138ea309c204b474c80191d2207a4047806730e61d6c92498530c6207446e8888f800e4992319c6271d460064748810f005200bc00a80eb038203a475384e909ca3aac4478ea4825b09540bb8633025a00d41598642825b189c7518019005200bc01a8015099e138426f8eaf1d560c3c15280e9067204b4293930e8ea7617414e463384aa3ab43178eaf0c5218cc3138ea309c2190e00c8e91011e07a431bc10f30e61caa319c34b149219b2313c8bf1ba2190c30c8637069600647489873006e239474c834f1d3e3a7431980bb03e2078c0f48eab1d2a3a4c27983ff288a3a6c12282ab0522497439d86268c67239474c88bf1ba218cc321861930e600dc12a82ab147a13d48e3847127421d4a51ecead1d5e00dc34a985f1d4d2396c598642917f61d401b802130e118ce32186331d4e135c41ad84b1d5d18ce01b84cf0c65190e01b864308dd20ce34a98a68d130e8c74d464380323a44c39810f099e13cc27684e71d563a9475381f10126070493780191d2213cc7ae8eaa8c6f18dc2798eab00323a4426781f109ce3a9c0e0810f30e613b475280930e5518de01b91c70c6e470c3a086891ba2190c74c988f1d4e0954bcf8ea10ef722fc75646438d12374431b91c30e821dbc924847130e6190a344c6370ee2204c23898650922123474a8ea71d521714c1395748c870aacc2d8007051d18de00c8e910c8607a47498129025618dcc478ea68c6f00dc237863730d9190e00c8e91021e0512319d88f238d0ace1a582a083a71dec20587a90eee1e5c122834f05660a3c18d932a803300dc0e98eaf0c661a2400c81d31d5e0c3c74c864302463a4c1888e9f06163a6c1c5824504aa61cc74e81611ba2610c040873b0f420ae2321c2ab1dc518ce0e98eaf024e049441a41d383a63a6401a8125024e3ab474e8361054218cc93a41d3b0a6074a318c2550c3a24ec74b869530aa3a9a313c08108e2471a0e9c03703a6135c2708ea731223a8a0e9c28704aa00640738127024a00dc0e98dd10d2a3ab4753927909363a5c8e0955c83a7074c03481231d26023cc3992870032039c01b86271d466114c28462788de471c30c84710ea5074e00c80e701a6048c7498127024a61cc01b8029005e02ec0f681e103d63aac74a8e9f270261941868eaf1ba23a6415581d31d461686c1f909e83a73ab4313846e803300bc0148015003203a40e98e9528d21684c3641d391ca3a8c2d08eaf005e00a400a803703a6135c753957d26b5141e3188ea483a7048c74981e111ca3a8c2838ea503a618c630c8a4483a7190c74c9873005e00a400a801901d203ac4728ea30a0e3a944198127024a00dc0e98e9b0cd21aec756863108dd23962d08eaf106600bc0148015003203a407586431d32048c74998730c3a13844728e9503c228f2472c0eb30ca51a4c31909f1ba1141e7028ea30b423abc26e84a7106600bc0148015003203a407585071d3e190c74c81231d26049cc39810f006e11bc30c88e5269e3aaa702c5a11d5e190c74c861d106600bc0148015003203a407586431d32048c749987309b228f40f08e9530ca51a4c3187231ba128f6c228a3c91cb01a404781ed24da032c1a5876d07e60e2494948338c863a642d098531d5d168600c8ead024e0494312868e803309542838e9f00323a741ae983c8033133c3218e9900d2048c749808f30e61d6c943875d24924a0c40585a11d5e20cc27684e51d463a9c30e88e50032614c0e848e5899e618c22d483382463a4c3218e991d4a133c047987300d21d7440588330aca3aac2798e051d4520ce26784aa8b43133c27a84f709e23a8c75588e51d49141e3218e9900d2048c749808f30e607ac28385a11066133c27a84f709e21d747518eab1d4a202c472c56522b120ce2838127024a20cc41ac6251d5920ce34785068d1360bc75145a1805200bc00a80eb038203a42758ea68a0f048c74986431d3200a401780151d5e141c07581c101d23a9c27384e909ca3a8c7558ea50aca61e4a4288330b41141e757850702463a4c047987303d6190c74c80690d121d74405875b106a00dc9298eab11ca18747518ead148a11acc2f8ea509163a9c2b28eb31d412396388987311c9494e344803726de3a8c74e86431d32187403481231d26023cc3981eb250e1cfc94181613086494c6e8468989c21374c5245079d5e190c74c8069024600dc014802f002a1a2426784e309ae13847558ea71d4616bc283935a8d1318647578e9303d6023cc39875b019620d43b6878d0d121c4475595b303d6043c014802f002a03a42d885af0ab616cc11b81871d2a0f1c10d4643b0c2621a31dc63b0c861aeac39d8891d5e61ccc50987305e200d414f5889b0e60bc401a829d060a3a7cc2e9872b10f00d414e463f8c7218fac40c5b11d5561ce17a8e98b0df07c40f38e91312a3a52146c03908de29142358ea509e63aac2678ead0926122c7548dd11d4216ec209828d2391617e247935ab0b70aac03f582790023a8423885c50382609c751806b09a61044a83869508b614d475786191d56199c9b88e9b1d3e02440f292b587ee4ad2bb5c339024e5daac13c69531115e963168a44aaeb070475284d10a01557674c82411d4607443ce879710025574aba98791d5555d6101986aaabb1384181861d00d260e4230845f1d42004c02a955d1d56) (ReplayFast.packedGroup 6 0x165626984732665133e7518e9905ea01ac0e084cf0d2a3abc27884f71d4a3aac049841530c61654943928330f211622cac1e71d2a6194c3c8dd10efe20043a2808085af3abc2788ea509ee3aac049806b0382133c12582531d2e3a6c179987b0eb61ea4a25428d9d5a0a3416b454789e611bc01c973130d90e5e1c493c287170aac12a92f685ab3a440f792fa8257138475482f904aa11f40958e9b01220b5474c9853213d0b56754847d24c63eac74f83611d2214ec0f7982c82570be412a812b291e4852152c5eb0c2908ae02082f904aa427c03e8e990e7601c43d0801505f2512c84f8e9b0fb63a62095c47d213e08aa063c3971d523ab43168ea30c320b540848dd109d63a74152838b1d320aac17a8e9504aa19ec27c8dc51b8e151c040879911d21cec3a1878d018e04ac92e87bb0b823aac14983f507ee0d2c89f8e9e872f0b5427592de8717034c317868e85ab13ac7568015072e3aa47568e9d071616546e882f500d20a9474a825509d619ec27c80151b8a371c2a380810e821d0c3c687bb0c661254750804305aa1d5c74f8de101d21dd404b81e11d251dd6275801501d2615c08792648b831704194475783ca4c7c1fb85c18cee170216ac2550cf637146e3831106163a7c74d81e5263e0fdc16a85c184361704a50463384aa13ac00a8511120623fc2d980e906223a7c313c1e5315916568d1849b2332009475481611d4239f47488ea308ea14ec5b3438b89d600541c58e99055651646e842a589d60054c32810b1ba20a9415583979d320e2e187862f29c50a96754810b04aa13ac1c585951d361cec3d083971d320c3c1524595b0ca374427580810a8f120c23e8ea11d4618b49ca4397802a4974923815f1d220d3c74f831107fe4cea1c5d8651ba2042c275801501320c2c6a7931500e607247488ea31d5214ec04093070efe1652152c01500e218bc3ed9489054a3a6a0e9c41b2905061e3d0830d03a63a6c0c38ea329fa0a96a258e9683a719ec25393c1291d0746a3c9443072e0bba0c3c4150fd61374254412da4663a4a095c4df1d46123c927410f803200c400f803301363a9475684d91d4618b42479502805305040b64019802a00bc01480191d22189c751812d1d26043c27084df09b2134c7578eab1d4a3a9c2b9918f1c1a3a54b688509061e0c4474c8e9f040622bc6e8410f80323a44c39810f005200bc00a81d31d560a942a381871d5e074427b80e9025651a43f08e94825704ac3198e948257189c751812b1d32618c0c38eaf03a63aac3ab98651ba223a430c80191d2261cc03382a50a8e0e2c0e8934903de4dc474f475782563a643198e9530ca1d4e1558dd08c67151c0c38eaf03a2074c755838b054a00647489873021e078c93741878c4e3a8c0958e990c3a074c755854707160a9400c8e9130e600a40179853030e078c74a986527963744c278ea68a8f0a940958e990c4e3a8c00c8e9130e609543198eaf0c3a4d4c74f83091d36614c34a82751d4e1e7440094853072151a319c2a502563a6400c8e9130e6043c188830b1d3e3a6c0f7834f26110a963138ea3003261a4748412b83a63aac09583071d360244c39825500323a44033830d1d3e07bc3ae880b054a039c00a85b0854b04b474986271d46156c2b991a71d4904ae31981d31d560e2c0968e93025604a400c8e9130e6043c01a87531ba2619474a81e30d2a3abc31f81d1054a0d2c395475380323a4431981d31d560e2cc39810f006a1dd43ab81ef1d3e00d43a947fb89de5f7a3bac6271d4611ec0e98eab025a3a4c00a809300063a9403d84ef0ae61d142d488130c6f16cc280463383a63aac1c586271d4600647488029005e005475393cb09d23a5407481e302123744c3486271d4600647489873021e49bc3fd809308ee151e75284bd1d410e2e014802f002a03ac0e080e909d23a9a0e9c03503a63a641c5830d316a074c74c838b061a006474881f10c4e3a8c2a1812d1d2604ac0949873021e00d42a38771100218cc94d80910126004c74d8ea508c21864152866906de1aea319c0350c650e2e12a838a8c6718cc318c619053d0e2e74f86271d46043c00c8e91071607c42a1987325360744757871114410e2e0e98e9904aa0d2c00c8e9103e200d4150948b0539074e00c8e9103e2189c751854330e6043c12a81d31d5e074493741d384aa006474881f10c4e3a8c2a198730c3a614c0c341d18122024c2ca8e9a830f1ffc51b8460825b189c75180191d2261cc0478255025a3aac26f974a825b0e2c74f802f03a600a400a825511ca03a40e88eaf025a3a6400c81770c4e3a8c74880370042061c26c84d3309a3a94a348dd11d2a220c1a588be830f0e2c74f802f03a600a400a825511ca03a400c8e9103d2023c0339873021e1d543ba863706960fcc1c48631030d18de04780191d2207a412a8636871704b474c80191d220d3c1c548e583a23abc00c8e9103d2023c3138ea300ce61cc26784f109ee13ac3ae8ea51d563a9c40084150a86618c22c48bf8cce0fccb348e8c8c874dc4755438b83a609540968e990716190a318c55b261d0e2e3138ea300323a44014802f002a133c26980e91d4e0424a3492991ba1074e12a81d11d5e04b474c80191d2207a43138ea330e6043c00a80e706220c2c74f8e9b069e0e2c0e98643030e137c2ad988083a3))) (q (ReplayFast.packedGroup 6 0x24400180111d3604ac74b824d038204b439d925d04563f7c74c422b869e0a3a0e0c07d01a6054c6e882ab053a3a62096c07d01d6054c03c8dd08257031c0428e911d3e054c6e882ad02563a641a788f0825762e4063ce9f018e3a64095808f1d26024474d800f0696021474881ef00fa054c6e88019002a04b4a348e9507ee0514961876f034a102c0e0412d9d5a0b5ca47412b8696021474881ef00fa03ac06981531ba2019440292870e761e1c9419271025a04ac750822b055a3ab474b94fd29123a8c30c8594825b021474881ef00fa03ac0a98dd100ca006400a94691d2a49841fb93bf1d26626cc19412b810a3a440f781531ba2019403e80eb100a1cec06a80cf019a006427c810d1d3a0d5c1b1810f1d2e61dc3bd8ea2821f092ca2840c7810a3a4474f81ef00fa03ac0a98dd1055655ca042c019002a0554c42810f1d46006400a815500fa03ac06a81531ba20aac04280c71d4e043423d823701021cec2d79898810b0bd40a98dd10556043c7518019002a0554042807d01d66114391410f803200540aa8085069601f407580d502a6374408794691d2a05d41b0835d06ca0d6474c8e9f2d4a0aac17a81e50c323912087c15309f201f4c4a810c80fb04ac751827500fa13ccc378eaa80fb09d40968ea702563a8c039807d1d2207bc0f481f11d3e3a4c7558097270261b203ec12d1d4e043c0958ea300fa3a6417a81531ba20aac00c801502aa0d2c12a873b24ba0a3c14980070c32291499e8ea5072e3a8212ac12d1d4e04ac75181531ba201f474c82ab04aa08ac0408ea108e24d2a13ac12d1d4e043c0958ea300fa3a6417a81531ba20aac12a82751d42010c24088cb2742024c2834275821e04ac751807d1d320bd40a98dd105560954032841b04ea4a1c0498ea5053218649d082b988e246ca14cc12b1d46024c75284ed259909d60958ea304ea471c0968ea702563a8c27a986c84eb054c6e8807d1d3211c41c5422b80861204c33412d853204ac75183070259061e0f18e94825b08ac752812b1d46139c00a80730532061c16a945d1d3601f474c8245021e0bd40a98dd10556006413a87952516201c15c83890956156c0bf812c830f08ac7528093030e04ac7518299060f1864a794187821e01f474c82f502a63744155825500ca061a16ace9f03e6079475591a11d290a66095988f1d4508ae09583071d45043e115810f1d4d08ae14c8eab00fa3a6417a825502a63744155822b05aa3a7c0958ea300e6135c2688eaf1d4a026c9c0410f82563a8c0878eaf09ba3a94183d88f2365043e14c8eab00fa3a6417a825502a63744155822b05aa3a7c0958ea300e6043c9c0429980fa3a6417a825502a63744155822b05aa3a7c0958ea300e6005426a84e309b63a9c7578ea5062249da115c019002a02140aa40c78c3a031a095c12b1d4e08ac063c0c71d5d08ae0a98dd100fa3a6417a82ab04aa16820c3c88f24f504ae227807d1d320bd40a98dd10556095400a984f099e11ec2698eaf0e4618640958e9b01320c2c074806f1d2208ac44e8186845707bc14c8e9e825701f474c81531ba20aac17a84d304aa11ec3918619309e3abc22784cf048a04ac74f831104560a647489391012e026c7498ea5082a0e2c3d28809057205fc256429983e2190a115c07d1d32024426981531ba211ec17a82ab04aa061e03292e0825701f474c82450122134c0a98dd108f60bd4155825500ca4b840a98dd108f601f474c82f50556095492681ef0ead01f60c3830f1d5e61ac0c383071d360c3c757825502a63744115847100fa3a5c7568e9d091e12547518ea91d42455c095428d8ba61fea03ec041055a01f439d87a1289508ae756822b260a3a8a115c187061e3abc14680e702a6374439482991d2e1dd4115472982a637441568e970533092ca2a428d82a637447508477051a061c1838e9b05323eacc548e968533054c6e88ea108ee010c1468187061e3abc27083071d3602441868e9f05e20a641568e9702563a7214cc25502a63744c4188ca851b061c1878eaf09c20c1c12a81531ba2186431482990e523a9425e8ea10086104423b828d279d1ca62538672851b054c6e882ad1d2e515475091571d51061e038825502a637440328015051a3a9c93b8ea501261ca4751818709b2105415680c71d2e3a74757948924c63f7c1b082f90c323a7c74881ef250e4a0cc1f845a8e530a347538071002a139c07480331d5a18d4247939a830f0a34753807102a6374400a81871d5613a407480c71d5e1ca4238822b1d2e53fca44472982a63744c1f8902830f054c6e8983f09b2024c1468ea704aa054c6e88ead018e3abc17c81870e52232c30c804129123a5a0c3c1531ba207cc74f81871e850a36756828d05af18bcc36428d851a3a8c00a8695053e0b5ca71428d8c6a0a323bac15330811d5e1a598471d2118ce23d9866872f120420998670407391c39d415382a63ab20e0c3970335054e10186331d5e0704751849302a639f20e0d2f130763a441018ea730ca3a540e08ea90b83134c0f184790a761704009982c8c67080cc3545c188f21702230c4930c6a0acea24846c8407080c24d81092975080e9788255018e3abc24d983b1d22619474a82031d56138c0f18ea32346150c01180552ab63a84c1c84111d32118430c82b3317917060f1853b06a1) (q (ReplayFast.packedGroup 6 0x4ac638e97ce8c770e0c31d527f89a649fa8eec5f526b122ce07691dc8eaf00f4a9847278a6a22ca112c1a70e4d00ce1bf8224803f00cc00f41c383861d5a75ec08d1d79068e0fe81a2a53701b4bce529989de5d7a949c3b52ee14a0636c947ea4eb1b04b6052618d825ada808c6792021009e33c9642803f007c013525d866e587a11dc71d0475494e20d98c89aa7354c6b3858d1abd119e8d984670991494635e86c118cd485e02e9216a23703bcbfe511983d24eca7bac65d2b4e198a738c2d3278d39a60ff945c9ccb1ac47ba43fd87fa39a423e847908ea399a1fec3fd1cca120c23f8e709ccb44642428e6487fb0ff488d524faa42436a926c7190bb14926284844109894906728927921d548562c6979aa41f072c26451b792e25e5a8acd01f22af05dca02513f8cfa528282bc6bd2fd1404e1d295ad2cd13eee2c697fe9ebb4ac416d4f438cfa216277ac6d92a525464ab8830f1fbd3b8e06885ae9dbb20042ca4eaf841e5342756c29b04b93aae33e951d2a3d3aa68b681549d4f45b4752d4ed26ee14b221bc4370a553a8e2c0817d2d393a8609796b49d3f17a49594e9d8cee218a1fec3fd22613a6e32a91a89d33194437a4e978d720cd419b819b2f0d3a5661b832316493a4e2f08e91a32205b24c7c82508565714437898f10d93a36259843b099539f6275851093771794a8f89bb090d391e338866b1c8b0c2c347485990b21a623d1c0910f4538160978ba11c8a2ed47238e7d1c0a2f4273ec9150d861b645f68be907a22c3c95592811f75391e5e28e47161d39ce165825c9c8f58ecb504e459c0a48645e84e0586462c3a6f0d5cf14a937462c18a8487f709141fd4dc78b0a50126e2d20f06a5324613588688e731bf439c47f5809210cc3fa80a090d31b04434870b10921f1464843478cf209bc1a34d4f8cf209bc42287bf19235f643014a3d8bc61a7ca62866c946f074449ec6b5286516e61e39337283e223443c85b90fd25d1a486d6c5169123c62a682da91d30f1c38b48e583ba07541da977a917f19d46dd48af83c60852356c5e50da61ab2401c32f100522762bf854b3015223e28f84b72f6214c20e0c5eb03a20a94a6f805905c2070241ac62f142d20ce0cd81a1040215da3eec4dd0fb91ffe04e82d32099109e21391c68fb71c749f747a989be16f429a84592fae154a05fc7f90e7a116405f807a8f330f041e88d288f2b136c2de859c8803044c200477b89b6519a3bcc1d900ae075a3bac8630d4a18023b7c11d03391d5e08e81f503391d4e6408c908b931724a78856685db19c426082ec8e535d446da472380720b341858e088d1317e40e84643858a0ecc1764347908a1efc1a386028c771b6c37c4631889214c22d0c6a522f9167e1dd81d68a8f19d4b624507b0220ba220cc419074d133e04d84ef28e901f603e8edd05a23bd2255c509099912566bf858d1b35102619a977287ff5cc433643fd9cd21204739410f80e2043a1cbc33505310e2e33d83d886df46dcb204363864e543a14cc3b505310d861aa853910ad0d66a9e886b056a0c1e3bc818485af461cbf9871e853350b414c96e885ab56cc2d74299a0aa59da149c67b094e50da148c2070b5d09d6162867084ab537c21c822b807617e416581d1896e19c20e0c0b9020a47920c3c4c50996054e08280b8828b02cc22484ca82571adc3578374818f13540f98804810b0ee4204407d85b20b4c82b407781fa4e4a00cc68f09e219c200ac4b12781001600282f71d3e0bcc74d82f91d5e0bd4c518e98800b01f40028015311a51a200ac153010a00a47484005818e04ac74c800530ba054c6e89241318500160428e91000a061c00280770e761fdc3d080851d2207a474980c702563a6400c801506ce0dbc0a28ea303823a5ca258e9b04a607420e0c07d28d2034c06780cd0032092c0878ea10c6216520a2c07d28d2021474881f11d5607a47498547279a18ea00ac07d000a01dc39d87a1010a3a440f48e93018e04ac74c80eb01a6054c6e88019002a070474d8145313d0706a3c82312889051612192fe800b031c0958e99028a0214748807d01d6054c6e8806524ca0014020872b1d2e0d2c1154145810a3a4403e80eb01a6054c6e88019002a024404780c10006003c74d8e9300f2094c1d194790e76510c934814520260ff49b0412b8256031c0428e9100fa03ac0a98dd100ca37146e381c107ea095439d87410e8609d43c687bb1d2a0ca40f19833043619dc4028583011e24f212ac12b00fa03ac0a98dd100f201dc001825484eb0ffc74e41c18256031c0428e9100fa034c0a98dd1002a070412a81e903e2078c7498eab1d2a51a403b873b24ba09d4751984f1d5e44fc1a583ef248e1a2213ac07d010a3a440f18e9528d207c475580c70d2a20d4419407780fa021474881e31d2a51a407581531ba201dc040425582560214748807d01d603540a98dd100ca20149439265121a1cec3cb800701020a4423884570c3211b475141c1810a3a4403e80eb02a63744048808f01823a6c749859f24a104ae0a98752818f031c0a98dd102560ab415581c11d2e092c74c412b80fa03ac0a98dd1010a3a4474f81ef025655cc74c412b818e054c6e8812b00823a5c115c24b00fa04b6069829c825702147488e9f03de054c6e8806500fa03ac93280c71d3e0214748807d01a6) (ReplayFast.packedGroup 6 0x10d6029814f049604b41a584a30d2a3d7c0b390e286d710d41b5816721b90dae21a814f223a3c443fc843506d60324029814f0112034ca44806d019a092c09688550c521b741a580eb28b202344438f39206a044426b872b03de07c480d845b2061221e3fc843506d6019c029814f049604b404480d329122154c5780c9069603ac0f184a31ebe3d4426b80492e961e4a3fcc43500a6053c0448109226110d61b58053029e4474125812d0112034ca448855315e0d2c0849459086a1fe481b8f1f1ec609ec16793c88ff301d40b39240886b0dac029814f0112034ca44824b025a1864a2c911d086a1fe42ca87fd2386221c0b38efa910f0d2c00288870d2a3b3a3fcc435029e447478444358496053c029812d28b2022407580d329121864064836b011a10a421a445b86ce5d84987443589a60d2c81481e30e5604447aa816721a910a62ca84290ff217ec3a49311059e4ec2214c04908e610442ca97c708690dae029814f0112034ca44824b025a21541b58053029e02240848fcb0d2a3f021b5c07502c243dc34a9240819303241b582f922790dae0a780c900a60224069948900da0334125812d10aa18a436e810901aa0344a2c825f06d64c4c328814b0cd662acb9a84bb0b62176c17c913724be45021b5c14f0192014c04480d3291201b4066824b025a215431486dd0cd60db4c55836b1f7e0c147cf436d8496014c0a7812d0112034ca4486dd28b20db49318367085205ba0a5c0cd066a62aa064cf5b00a6053c04480d32912092c09688550c320424a2c845b05f20324821814f223a014c0448109049604b4167914d01a6522430c814b02ce43da0a5c34b0502183c0a593c9110e3c2c76e8770829700147ab93d10b29032606480c5069614ec0a587711002117ca83847928a6449a22dc2f9059e032417b845b06da0584867445ba226014c0a7808901a65224066824b025a215431486dd0c3204240759459223a3f1475d8fa908f2498cb89816f2b1e103c20f845b275e3eca889cfcb06da444a8bcd1792e250d460f88543319a4b82009d82d00260d42a99c1e303de4072760c08d01263b0293ec08f24f910a604d86bb0852563a20cc409083248ca8bcc09722f25d843b75315960a2bc42c98ae6a57f05f4b5e445da26e1174893525f8a7216ec62b8d8919ea529c6c54f7d8d924c527bcc4d10a024afc051492788224a1214fc29f0a8614e4881429fa20a14ec887414faeb2092c7bc89271f72092c029806d1f560a7c0a7828101b250447be49279ef25d64125925f1f565d3c49381672a65249e7bc824b2eb2249c7be5533af063df292fcf7924bd4a1603584e125093de612580531ef254cc1259731291e0f6432d402d80da05640a7802d00753de60298f78aec31aecbafc5270a4a00ea92fd75904963ee602982810bd23df27bcc24b24bd116e3a587512506204c22d85011f7217147bc575d8a76430a42ac24b10aa0a02badc3f71f4214ec8804b1b96360c7c5b1575980a6092c2228280ae970b3c7ad56e980a60a02b60c5e103f61762b5bc5eb2796391ab5ac5eb1c8d5a9613a84f127f15a7602c8280acef1bf43808d1a856b091417d82b4ac870894bc080789dc70354771561f8bf20b0c33655e187660b14175441988320eba9e8d3d12761419604c9064a547023c95155d78a724462aeac1ff07426072707c0d101ca14423b5c76b1c1e2b02ae7c5e504d61812ae1cc710b26315aad9d5e11b5d56b62c485871ab956562fb85f925e145ce1d883a68dcf1b9c8b99576a85f1bf4a17412d825a0222ac7c06d00a25ecaabad5d7166609a41358baeaae7471488c4079807e03d403c555d80c24c4aaadc09105e64a1aa98c2c507b14a9695293c49dbf3c6476f852caa5714d429c8f9eaa471acc35b8646aa4313246fa84c4aa3b09ac401550f896e4f02a86c4270c9d540eadd86b5256553fe0bb8284a79f0eec1db93cf159d53f616185f904b953b62f28f90a9c7110433054c78d9a16243e04dc59b8a0fe2a62c6ff0e0230b2a45c6bf0cea3cca1c8c2b107215216a8695228a1f30ec549817d18510e3e3e88827071e1aac287419f8402067a901d4b324063dba3e7c3c10f9e3dbaa41c6cb1b8151fe56a85811abd51d635e952aa8d3106c2955467ae8633c26ffd1911bfd5166083930ca8930f1c95c5445a0be0a9c8454285850a0fe2a06c09505d14f3e1918a78a5730fe495c92aea79b19d464853cb8d1a4f029e3c17d298e4aaa9e1d3c30f1524be497901e8ed7383c3b547b981f60ca43dc821aa78749c488c4e0f9c1e2b441e88aa6a6bf03b49af53bf87f21f943f387bf10e250329d9c3cb078e305a9d0d75918694e5e614886b18314e4e1e397612eb53f6e6868583157d3f4607780a29edf0f0480f4e0f878e0f0455948839fa23f6c7b788831c1d4e46b98837ca36f46dc8a253618cd21aea17ec30105fa41fa9acc25f272d4d4e0d39746a69f5d74c1b5349824a62c299dc12903414cce28a85930a894cae1e88716a63f0f4442b53158d961b1465b53098afe5652983c57f0f994af62bf92bca60b5b5c36b8cd2a5ff2e045c4858d16e94bee2158530a5ef5d446d452f1826a04f401d511b83c2446a970c4df318d170607e85c0a5bf1b3caea44b389665fda950c67525414b36048958ea14708e485152758dfa49d2961c71d2b85)))) (q (q (ReplayFast.packedGroup 6 0x85a3c0c01d0b331c7411c8a5a80df0074037806d047205ca192c8470f0103866ee91e681bf134c22c407388563e42015c2d122bd007601580df003a0384347807300de23dc489891d120a554c33e85990a6a14e47df402b80560c941c188f7123101c61dd82e6803b007419180708ca721143df97d91e0d01c601583250706246432986dd00e601c448e85f122ed194e192801d00e201bc1df97bd066a23dc47983c712390c96192865291ef0c8c00e429f853e3e92477c54d1eb90c96192802b070e5b4c031472b865a520a192c02b02ca4ff206ec3bb2881033e05d807a805700ac06e80cf00de01b43958173027608f2015c8f700e201bc0158e65244100ae015895900da01bc0b9872b041604bc00e898b2b6e287a015c8ef00da01bc0b9820b003a0c94038897b0056251c1b983bf257123be19286c900da01bc47b8173045e082c395812f00e623fc769890b11de5e2a485c07300de3e547cc85351f3523be00e820b121601bc038837311ee01cc03688ef0a7614e44ce8e4d210a437c897849f21b6111407c89932a0a3862485c07300de4efcbae8f9291ff00741df8232864b0c94037806d0e5605cc097820b143a0c944ba801d14be00ac9fb8999136e01c403783732b9a0efc9528a528057007406f80dd06960f2c1f8802a91ef00740e4807100de23dc1b98e65077e242c4a789f9041614b4097895507f21f943df88ff0691253e47b806f00e23994add490b80de01b40b948ff84d623fa47bc1c9130e0074037806d11ee0efc0b8817312aa04bc105952c91ef07244f5801d00560f2c50448ef805601cc0388f7f069e0de629d908a805701bc0158f930a764322192c07100de0c9473283792bd65c02192c3250ca700740e496fe805701cc038806f00550d7e36c86f6864b00741af83252a8623ba192c01d1216195406f80dd07e203843478471079601cc038806d219e430c724908106460c64193909e80573dfc7cf401d937e0c94038806d003a00ac32989e11216195c47b82811c4d242e8ea80628ca7194c4ed832500e201bc03688f72b8a389c437886d04be1efc8b8890b13060dcc1df93c513c9242eadf894e8ca7194c192807100da5c9c47b4653803a00ac32988f705020c94038806d1c4d22962f2968a913f16047994325864a27922cdd55f0d6a503a2ccc07300de1662192c0631386242c4e489e101c2037c039806f113e0c9430c867d0d1e166689e85431f950c962cc859b0d8a276c192867b1d150c96039806f064a3f242a1913a864b276c37188750e6a26fc452807300e201b432989d511ee19d434c832509f2127c215917b127639061568e409d1701c403688f71d9e3a2c15590ae9d9f161406f80dd00e601c403787110be2193c36e83f11d9b0a7c7d1489f921627244f086c50dc621b48b8889e939326fc07080df00e601bc91589db0d1e1b3433e89c3227a3f2c2a18ecd22a5242e4df80e101be01cc03789c3139227849158ecf13b61a3c29a8539121527264e18edd0d9e1b944369171113e164c4e4921d281226d40b284bd0bb5227e370807300e2506ca8f867b13b617c444f864e9dbb26fc769c0e101ba488c2d84ecf938626fc07080df2456276c347867d0d9e01cc0378ecd228614ec7e74ecd8cae275475588f69d931ae4baf8eb785960eb257dc05f2d2d24ae162942707561adc19a820725224fe2493c6bf2a4923ae28f9168910f1aec1d2934490ab1adc35986b90c965a8cc0347f98cc6192a395c06d11d518e6335867106164d12314c447125517b68d9943689471b6c8b5445f820e1176c09853288b75c342949216886b17b491b92ea885317bc125861286db0144044436babf65f6a1b3caeb15c2164c57d435182fa4cfa144c0972771053eb3a95c318c1052e77f81b3203104b643c92ae81930b44769402d80a6092c0a7808901a60354a44802d08c24d2c7dc402d80da014c125814f025a022406680d329121b7401686390c5e0a04c5597892e6900b61258053029e04b404480d32912186408480eb01aa0344a2c911d00da215431480c9315e0dac016836702960a2434a8ebb08523eca144c4d308f20d2c2e0853b06a2117c94188110a0216ccaa48ecd085240aa0a5c6dd0c320d2c07582891ef6409c764903d0a76104423a808d09c20d449429555207254cc7ea971302963c62144c6dd0c320d2c07580d501a210d41b6814b051214ecc1887711002116c270956324e5116e893847508b90a2630c8fc51d6e3eb40468475124e07940f08fa105123dca1b6c5db06da14d426f8d55142611d49398fac886b0d2c2d985bd2a920db67e1914f1e4214ec270808d24e50d9e029824b029e04b4044836b01a6522442a98af021203540689459086a40b41b385b30b7a5524899436780a6053c0448109086a44dca2c902d01a65224125812d10aa00b47db8629069603ac06a80d106ce138c26e9133225a0db488085b107ee15cc7c781171ff10d9e0368053029e02240699489049604b442a836b005a042421a8fb728b240b40f1911d1e1e023403380c90c521b741a580eb24e62014395927d0f0e04447fc82151bb23d640d2975b02ce0d9c8bc4435829e447421a86951e2d10d6029814f0112034ca44824b025a215401684350d2a3efa016c053029e092c0968089315e03340164435829e516421a86952069) (q (ReplayFast.packedGroup 6 0x19ec0a68d2483f321b48b88193003e0ed48a28585285a1ae4b6589dd03f21de400e512d8cea4abc436917107965e543e3886f0f7e2844a599147257209c419393409f97053462749fb93f628046b049fba07a433c6918c4d079627ec7e592af07da385c95c886d0d0219f42cb95f30f8e5a12867d03d1aea19d462997af29623ecc5f6503d86b232ac65289890cea433c60d93f113ea3f3c5da903d004202d412a503d931240f41f697ef077e3b4a867cca5195619d460d8a1113ea097c06e8bb4a07b19ec33e814d194d3e1e1e897950b1205f41c788909ee75edc6234d559aa616242c98d54936f0eec2cfc0b703b10d6619283591af635cc6548cef0d7e19d47b98adb215e3594855887f0b0635b42cf8ca91a4e42ac3de8333136e06d41a28c509ee70d646b98675195235ec7b98c5119de3e1c6b290ab0f7a40f2855c3d122e24a5c42b858522b13e1e67786bf07a21b446e38d6d0e3a3d727b9c3591ee628046b24f7386b2349c6288d73195235ec6ad8593240a097c06e8f729b8f16247c349b7a9a21f3c2c2915693471624a68459f8a3e4b0c76f943286b3167c4d189b71b8e0ccc81883d11c2e1614852886f0fa2407c0bb94050f7e0ccc35e83250cea0d649f8895d035e0d1462450318d960c9456e8c530cea53046e08581025e48746b34dc7934626dc6558c1b2062555c4868fce936f35d46528c4d07a2499c70b81771b8e42aa4d1cceb18fe30ac365832d20623704673890d825e48722cfc1a50b3e24344d189b7213e0d661e883330d964294a578e1710de21b434185850fa21f1ca9e886b06aa0d4c0bb81ed022e09141ac509f98a619d4b628b72936f433c65549a3877235d46528c4d07a2499caab8177025e08b40eb490d99d630ac33a890c8b3f06943cc89b7214a21bc43687d10f8e268c84f86cb0666407c1c6835506a605dc17d81e9022e09142cf8e170b0a0d66a028e17203e19d49f8855f189227d41ac459f8d96314c6948dc12fa25efc0978bed0416167a84fd0a510de1f446558c1b213e27d4aab93eb04162ed409781770b3d268e852886d0f8e45c43cc89a318fe30ac6788cd50cea0fb450896851c2e4f14bdf86812d1d42be0be8581215d08d605b8fbe810b1c7411a8084a2270ac451e50e38cea4fc2867cc1b2f6e2ce2857c87f252e21aa0e4c1c91c2d42aead08d60a14b1b9495786cb1955427e6558ca92572323a821c68b0d1a03a23ccd043191e410c3cc8cd4a0cb1a2ca7d84ed2781410ea3383c12e8632aa4edc9db278140f6aa28b70a073160c95b498f8bca1b1c35e898e837b06f42b650358856388a818c675064a4292815d21d1ac12b4e2bf8ad2a05327ac296501b8bc63e42809c4f92e353f5656185831a41328e5548583194533a655b858319d13f3e55485811941339e55b858119cd3f2e6b98c4d296232927e2c0d323393f0e0d6888a9f7f487429685232e41395e34a8e569f533ea45924fb9896e4e8a7dbd5bf1f67097c06e4fa984de2c3a7d2cc4b2fa22f927d1c57f2ad93e862bf88689f372f942bf8be29f2b312c2bf8c489f270eec05b97209f1f0b0c3384f739ee631424dbcceb1ae6348c65289b718993dfebfc84269ef71ad435c950c9ee709bc5f54f5f83fe59c27aed76d027608bc29984c30bc13b26a5a95ce803b0074764445b803a116a297c01d0a5d3d6e00e9064851300741444f57803a5d7a7aac01d2b293d4600e92169e7300749784e97803a3a5a734c01d1cd13c2e00e9012899f00742674eb9803a3ae2784c01d24ed3b7600e9450928700744a14ed3803a5fc264dc01d19353b3e00e97ec9d970074a0845ad803a16b2745c01d2d01237600e88dc9c3300749494df7803a5d521efc01d07bd377600e972296db0074b684a5f803a5cd252dc01d2af9294e00e9668943f0074b1e4a1d803a3b2a505c01d28b9282600e93d88447007411149f9803a4e02074c01d01d100ee00e803a93d700748b149e5803a459a4f0c90527f1276e8d9864e93ab4eb42bd49c9803a02dc9f495592f4623740ed49c3856253624dfc5e32abd26de1e086cb065e370493397bf025e05dc18f820b0b3e2f9a4d9c26b0bca0cb4ae89512933b17c4bc94999856219b24c9c32316d9262e33a92b6930f19d499f492b876624aa4bdc439089208aa4aac2c52c0209d2192c6fd0dfe359cc0a89550a3e0c942f586a512f6260e22381c092f700741da8193274612ecb3746a5889a539c29843258dfa1bfc6b3851f141660546ba84b728664e8c0bb819915ba095404e832484ab007412a844929bd0c9637e86ff1ace147c38287030d4a4874295812f085606fc192860092ab1bf437f8d67302a255428f897592b20e8ca194959896e074433785f126e1255637e86ff1ace605448cd40f280e1ad448c494f8d4e1a746e04947832650ca48ec4f70b5d246625b81d1266215ea489c01d2ebe26cc01d422b803a50cc0cc822a92171aec482c01d26410e2e18f8b0e80df0ac41c5406d8dfe460a031c01d012a00ec8b196de803b01b400e838500de018a47fc477213923de0978dc08f034374845861d21ed01b63c0806d2ad507262c292b080db1e04bd487810d92018c00e806d00de428c1bf812f03922554ac2898691e741e474382a921551e063c08062908f38fc1538e2e843b0a2c6fb42178dfe4ada05dc21d0176) (ReplayFast.packedGroup 6 0x59c45b5512b815a1442744d12b229612047445681890a11ec78856718b1a2dcab36ca49106a0f6284dd09b1c71559629597eb13d50d7e38d835e869b0d34b365255a366592c33950a1a3663dda84dd08508f64222825c0190cd90c2e18582cc9c8319b4337809b120938ee71d82a7055638c271dce4120953556077925491ff23fc71d8e3e9aa735546a995ad1add38ee71d84731c7923fe47f848108f6426a47fc8ff2141375607a821a873b0e746ea524f89d217724f2c6b50d6227927bbd24f1eee55947274417882e393c23c8e4c882f11f420b566dacda43527bbcf7708e6392ab37c09b098d59b6728847721b920de41b86e4acd34c3c2ed422384461de2b27caa30b0231a2aa5c13b2a952bde57b85811b3558f653a85811701580ea278eb919354d4ebb493532555580612f82dc955b2ab42c08cb8abc73df437255d18dca21bc43888450ee9573e04c809505d55736bd584472daa09e429755c3a23a38e2ad9c25f296156866cc858115e94926a678441249214242558a450e62127aacac6e10cc1564e88e82eeaac71454a5654cd8e3e461a1e4c13b07665334ab18f3882870f240a18354ab1f0f047b781a72f7d07260e48a94ab0f5facabed6d522c656eaab6ca45093d55ae1d9956386760b041d698290edd55563869551876a3d72aa5c22f27d1552602e827eaa8709acadf553f84be04bcbd55533863a2f4aa96c13f026e3b2aa92d7ab256604fc09b97eb1d95548e1458c409bef55646fb971c961b2c34c0c8269173d54664f582c12a154f8622b90e0a693109429549af8d8226ba982c6c926094cce36793329d571b347554e7181da39c22d0c69d0b413e8e2a68fa2946303f4518421981fa08624aac3b312a93b060478ec086d30da49a445178a425b221b0c6cf06c1046608c85169d471c0475147758d7e1dd244ec6ff1139499603292648e5b01a43964a058dfa2812785c58327c13a5e19c8e9687370e6c78545c98afe172277ac6511de91ab635f86ac8b431c0c2d0479583ce1e52a89c0fb312d01de0f3807684ab529412a4ecfb01e3b3a3dbc0f70f6d52b636095d09463134c518421983ce0862769c70129591e9e3d38ed29d1759b47454f7b8d623deaa86c5290d75541e2c08c02aa0b2b042c08d06a9f7144426354f98afe160c5765483955e160465d54699596160469c5467950216045e3545d94fe160c5dd54539efa4adaa28cd850b062b8aa20c70d05cd50b628a85931d454aee38e92baa823330c2c18aaea7b305d408d8172a7a307fc94853c9887e133293bc6b90d6653dca9144378a5a10dc79c4c99ab2649da0cbc197193215ec35c90549933065c2be4c899912326224ac4950b1253e2287c50f272d2796b4889e4810b1b8404253c78cf655ba9dfd22f2c994ee6920921ca763130c29549a9935222429d6c6c50e294e8e1e58b72a7172d14aa88b32a7073d5c0ca857ca703523c1734127824e0dda9a2c37f06e94cc602c805d03b94c2e2f495190836593221ec43d26154c864f59156a627039c2375311ac9e460a985c5e9089a460a978c4f70bb13c8e7919001035240fa1ffd48f07fd4bae222962e87c70dfc1f1815106e54b860ff932ca573111c9c5423d81aa039411e52b1878e566a20ec41d1e714a4eb9f8b82a50b0ee4af15277ab663662939c15706e5096e12d866ea4cf05bc0b9926380a2561a92fc1ad2001490628f97b0a46b582c59452178a3e1aea8f0c16d06ba05d28ced13d0075460e4f58c9aa2f34c2c1ba517387ca0f9c074516b8836592a8b3d1630a5a14ac21c8f38a2c714844f58f39089214ca2f9c5f50be545662d782010af917ce35a85f322af3ce4296514f8a4251a28a0c2e72d3a0baa89ed53f0a5944de362857f0b124782898c4e7084d44b608e81a0a19f164c91350a5866a0f6caa595bca13f097cb01503d8a2a40c62c093c69f9716044314fa58b024afa7cac33927052f8e14d977c93e717c464d49dda82604dc01d48c98dfa48d21acc3e301d107e61d997a68393160c625408593ba23248d289f303f20d6404281c927e2160c3ed8fa4810b4fc45f189f5010a3ee47ca4be3810a3e942bf8fb917c5072654a89f5150902160e483bf01092f9e25d827491932324852886f13e60d640fc86bd064a19d44208be71f962b643ed85831ad53f2e162944d076205349be868b0d1a4dfc1ef84b522e63c2cbfd4be790de2114c118a5491930d640fc89dd0fb60ec4116813b26a2505c0eb81dd1aaa063c05888c9283527ee98e8d6893e732941ac90a510de1efc62689f32d522f9a4f9cc4d214a21bc3df8ca513c30cb4c11834293bb427c6ba48c98cf627820fcc359207a07e44f989dd255e21bc3df83250cea23245618c37296653040978581243a347a464d2af10da1f1c8b8886f0f7e0c941e59577228a1154a6092b90cf6138c7e581e7296252ccb4281b5119257ca4eec9dd1a4527ce6ba8c53065a40c24eec3cb07da19ec33e83639ae2053418f8be683f327ec86781a5207a0d6495781f910de209c1b18d1f186e27d45e889dd077e0ed416289550756129c0bb856f1a390d8e957886d22e24514abb84e30cf60f2c3e3867508aa3f2ca58912d228e5a14b62826513e607c41b14fcb9f960c7c5d041f983260ed495781f9186e27d45e889dd077e0b141d549dda55e21b48b883ed278a))) (q (ReplayFast.packedGroup 6 0x2feaad0d7d11781525635f8841292a531413795a0aadf0efcb2d54db81fe465a221c0b50886537aa33c67b2781517633d814c8b9f55bc2e794da923312dc13a89550d6a2462556c2c51f125a94a2683de94eb2ab42c1945c80e7519c957886f0f7e01cc53a90e32c1e550c767d63d0b06581a53ac07328ce4abc43787d10f7e1bf435f8ecf076e19d4420960f19fe284412f82e705620b1455d92ab27ca06bc53a945d8afe2aaa767d0e328ba27d4b074073a55e21b48b8886f108a1b1425b8ecf0a3e5024b8f85850bc61f04a0d83bf0cf607e4039888e9d9f3b3ca3ac5f130613b3e25b92af10da45c443788450d8a5e7435a85e30bee17e4a0785850f820efc87187090c0210ac44784cb0a620ec402b8ece977f4abc436917130665f44a8f8bbea8cf4c7437e92af10de1afc33a88410f7e51d42f887db305a1604c1c8999307652ccbe8812f28cd60eec188c2cb07360dcbe89831177160de60e98318a3e5c7ac16d831133260b2b8fd55f281e19ecb8f582d950227d45484999a55e21bc3e894af2a7a19ec4cc54758dfa4abc43786bf0cea210438e87d10f7e1f6cc168581306e51d4a5997d1025e06bc4359467a43a519aa3ad2af10da51d463290ab186151d6957886d22e221d439a9474b06f4abc436917130665f445df898f176160ce60e8c232a3e5f8e28f97e2b05b60c42fd98332fa260b2c19ca9f268e2a42c18ca7f13ea2a3ac16ca7f14fa2a24a585827858a05343469700b043163456f581b894e536ac0ac5932d7a069ca68580f867639ca1b0d1710f8e0d82bf8c86f10f21efc3e887e926a55a3e158968eaf3f1af43f287e72f3e2102bdfc90d2aad48fe34f842b129e04bca1c97d127e25fc491f568f8cf65ee2af9d1f9078e444aae8c69f206a253a91fd7d127e248fc95b5491a9620cb4b759147079645148ed868103e257ccbdf469f8d7a574434f869d2921558e2f29562aacb0cd490b54cb8dfa218aa3ad6512a3e13e42c285d8929f253ca3a4e738bf239ca9ccc4472ac926ce01089b293930eec4e44ead8bea3ab29c1c5f72d1d42be38090aea4fb1bfc9cc4fbb8d9e3eea08cc067023108d61dd8234837b16040de406380ae018a4d9c0d7270525d636089b2924f1c044934913a996244a48cc975123107a60f4927cad6f039cb5b445f82c6117aa8ec6752a39485636792148737025c1cd580b84d652c2c03d7f925755ffe196832f16695d6e97c8c5e8b431684bad92b6affb4abc43786fd2bc952d6a5a9534aff71b94be89334aff346440b38532afef529428f8c9a9ef303cc7bc524fa49e1782bf8c6ff180548c60739230afdf39ac71e8e2aaa5b1ad4a968530afbf4fb4ade948f2fbd5fb6010813f2e415f7eaa383728c9f471c32757db8582460a756c3371d595f6611c837f08090a5e14b904aafaf52bc037c06f2a795f3e61a8c3108aa30a2be3c4fd226d5ef682f82ad1ca15ebe2c292c2acf35ebc2a8967893ab12dcaaf82751c8e13dc07289d485db0ecc16282ec8f730bdc1fb87b8af671d4c3cc845719115ebe62b854f18955ea610080e883ef05d40b881f702a95e9ec09810702dd5e7e34e91f0af3b12dcaaf8e4730fa13aca9054e39f0a0a9437094e2ab970a6c75695cb19be0544a0e579394f616045c4578d9b2e2b9c67d8f8719695e2e1139825040a3a4abb9c2c305d92c6ebb98b1aa51b4a3435d540d81325032bc3cb6d2ec228242f0528d84ba27aa923d247251a0ad27c6c1691f1938f673582a71c79276e2f889daaee70c8cbb95783896203a2bc0d82903395df621d8616aee70c745ee5771894e4db2bb6c6770cea2c5a532ca650b062c5236bc6b50cd51b5636a8cb50da6333a36ac6d50dae364a24eca45093959b6150966d0851568637f8701178d53e6a7c95a0980b19d4602576196da1322bafc2c52e455ae657f85831b593346b5c88628c6733446dd4041808218caa0ac5e328295d7636486c71b195d6e34f91b8aeb3178c18557558bca188aba5c4f71c8d55b6ab684c4ae733dbcb9c915e980b19dc60251bf8cee19d45ec4c95a37e608464a57438cf2371ab9cc2b102ee28dab9ac6fd0dfe36a2b91c3ad03fe1dbab89c43b00755c362c2867b0b35191e2f8866d215a191ab80c3a707e207fe1d381ff07595bfe29181a0adbf02d401d56d18cee19d460756cd80ae054ab65c52d0d625b32744ce891bc95b260fb8ea4990317e46405697ad965b24b4b56cba1f6396423e90fea9cb5ce4a7256c9890611d472d55a9ab52132a640c9051902026472056a9a9963d5c2bc55978326149425d857ca8db039cacb47238bee1c8cb4751bf9a1e35141e08cc69903241433280d9237d1d4ec0d875307a2320466b4db38dfa51b224ac4951b655a8e37e86ff19815a76730910508f64432231c42308c6391a185c671061619aa8dcc6bf2371540623495011156039c12d56979cbe11dc88156938c5e19b2964d2c91b455a461888018a4e749cc2024f438d9a3d0a8dfc5f71c8246fc347568f896a19c297bd7911209172628a85c89b4f5a4c2bc4495892a369c2c38d949b6712546d94729aea21ca497b85871b2d173627e85ccad0312d49b654fb812a026c06680db29f53e5ea4f89049e3f3e5c863834f21113a26b408f1e873b0e74bc64e6d9d1239b4241847f1d0539b6736848522495a2e0428b70ace3) (q (ReplayFast.packedGroup 6 0x5c4416a802a8e0b582cb53863986462ca2015c0ad0dc21c7c33a807329ea1b7c015851f096e504ca19863903223e5a287c3b5128e1ad4287402b90da21bc05694950e0a5f4401595d3063e3102015c86f0fa221942bf8c1d185a00ac61d486590de1f4461e8c1f005630ba382c705174a15fc5d347058e0a2eec2bf8bff131e2f1a430d6fd12251fe6431962523711f1e07384b108ca096a3d2c18f2de9157e165904a88cb12c427584c4815b01ccbf98073045a02b20ccc4e52a7102b6056871d00e653d47ae40ad80e60ee409c9351015a066419985212d9d118e2328462833301cc1dc86e10bf61c8c2af81dd033217c43d2843f09824f04338964b215a1f1c35887f88f8f17c4b588638833301cc1dc855f03ae07740cc886f108a1b8436f87a50856130480d86391c8e0394bbd47a58a66157e09d807287e727ac48540ad80e64d441dc813b2d564a1409c81d71ebe02b43d283f3031e3e5c2af43f380e60ee409d8f5f03ae4a141f9977b0a6213049e547a580e60ee409d81d7254e04e4b5587a5031e0f747cb904a8f4b01cc1dc813b03ae4a9c7af928507e65dec1888531098219ba0ccd2af0dd21b9436581988e0710dc7a845619c1219b4165803a8abf410c2af413982725aea1efc4b107bd157e336866b05925e0a287c4b72abe501c0cb891c886f00e4a744355a5563a849f543339816386212ac4b727710666663854d196d054e0cc813d02a60952183c51f294a0ec4911940f286616ac4bd8199233e041412a42b590c25c344464217a20e187484c4179a2c610da0a1c5170a3e18c41154119877a1c3a039c0730232050c36581792fa2085ca58872b04be04bc7018a8d0e0648fc90e9506842f01cc08c814302f21bf436580730dca5f4443c87e929621cac12f812f1c06085c33a94c10b0206d4a6b921d17a9085ebe886cb0dca21b43e391712b422a0a0bcc6cb0dca21b48b888710d7e05e410b8c450cea0c7c5d7891918d2593cb1a42178d961b944369171056a0b1433a93f10b02085c1e58a3d2cd6380a15ac6cb0dca21b48b8867527e2160410b91452aee161418f867b0b362e9210bcc3b096e147ca04971f0b0a17c4a8f8c4082f32a4c551957708aa0c7c33d8a9f029a29f20a1c11902865f4410b8179178219d448c96a319821604a2941798232050cbe8821702f2438c2c08bb9307212dc28f85770be216145df4217afa229fc0bcc675304628420a1c6bf266a309c54786e50dfa19d4436887110c645c42c098370be260ca08cc073060e0b3c199850f0d961cac372812f10de21e43e887e902860464ac781790cea574490e950482f3535c0da90e282331b2c372886f10da1f1c395812f2962099413886bf042e046433a889f243a34fa08cc7d1212a1c0419686cb07a22664a9e886b2d0a0d542f182b502f2219408c87a4842f19d4ae88581243a33620a1c0730d961b9443687c722e221bc3e894b104d61cac19682cf0ed65a142af88bd0e025ce48af8f6f10f617949e294ad0286158410b48bd95822314a48455f8d961b94436917115a22ad45d88acc8a1f0ccc18382cf0a1e21bcaf1450f8a1e24342af88bd126a33042c0948a926b5fc495748bdaec6323464186750d8a530a2afc90d0fa201cc3b58aa515662aac45e8e1727d619d42af979e921b1efc49a890d255524d64228c8d0a3e223cb8f842b203522f63e887bf0a1e01cc3b58aa5156622f41fc8e1707da4d8c95480fb0632079c34082650f45143e03986bf193a31f455392af2aae19d44378879025e227c3df87d10fd24874a1d4333860e0b3c03993350dca21bc436887910e21f448b887c70fd226cc287893d2ec62b7c8af8f6f078224d4199921107f201a412282fb01f61e8c5e181ab29152f0e55186812aed2b7e35f8c2d152219d47e5493d896e5ce461a96eb28ce5f3a287cc4518524e5c287899902ee24f24d9c073266a1b94436917110de30646138c17078e489c1f6948b0b0a19ec2cd89b2860f01cc5f886e510de21b443c87bf0fa245c43e387e9060e5f44ba48adf0e562f0c1fc95a12b1e06d48718bceab432a3445b949188aa52425e1cbdf1786568c5d8c5f113312b7e5e08a7f17664d4c5d8430780e62fc437288790fd221bc3e8886d060e2b7c28796072b423dbc1e0867507f206aca4a5607863e29f256fc7d115be5ce4ad0c31f17392b7e62290ab18510c1e60c831f1735050e55c8adf22be3dbc49a8143056a044c1835585aaee5c348a2543ba876324a287c50f1889525e1629700a877330464193531555302e1658e8a97e31b1436595a1266926ce5478581183925ee28f897b23c9110e2f88919088612dc25993cb27820744161803b1366410c52d943a93170b2cb9147038e061c244c5421795662bcc3658675042d01ce0398bf1263a302ca4b86752d8a57442c18b90a92f17ec55997dd2961302e35f8aa3266a31c42c186e50cea21bc7998c351232525c6344c0785620e4a5f8cbf1180e01ccbe88c0b151a19d42c1923e980f2fc40398c06aac7583ca4a4c078d7e31c45518baf2ff619dc2c1886f2fd21a7c37f842b18d2537c8f296cd28712fc65f887db00e65f445e78bc1151a1c04365898b2b0a1604097921d18052fc603987db266a30d438086e5131621bcb2788450a3e12dc44797f5085600d4bac8f909777301c5dd8bf12ac6) (ReplayFast.packedGroup 6 0x9f43ef83eb117a21ec20e87991aa641a243dc6732b462c5c08595391c1e21ea58bc7df0eb2574413e86730d1a568c29086b90d6a1ac458b870d0de6459c26484b12bf12c5e0b486b90d623efc11e842704e61bc438747dfaba209f434695a30d721ad41c195cb22cd1a3633995d12b46147c34683831d36117c1f785330fbe148c35a84491ce615823efc27d0b4e354c830841d11791a3634695a30fbd22f658b95e28fbf148c35a853308921582346d5a32ba21ae48b3868d0e1a0ecc3ef96568d1b1a3445e560d994a348ca688d74ac171afc3608c4c9ce71484238964b0d72459c238868b2a72578413987df84fa18bc73947598a46117c0fb46738a3e568c299960b231e1ac438c916d0d6a1f7c27792f10eb22924339560b844e493425e93cb16d9581e33a934eabf357e431782530cd957e6940981104b9578e5af831d17b15746ad195ab8a421ac435a93e70ca2593429186b90a66043c52c55a38136026435a8670839f073c1de55a1820e46629a9c7e90f8a1f649a9545b87660b149c253d3af0a30da853c27904ee00ea73bca53075d2d8e73b82ab214d020607a80808c7f2d8c5a983c717310d5e18793d30c7e18bc1ab88548ba30bd415385d0851f0904153945b05ea0a3a7d4c24128b60a9cbe54a839506606461f826717b12a3ec018a8e883b10747d4539b812a026c2644e3da82627ca64cce3d193236421cece6d27360e72ac7c54d2b55334633a8cd0977f2efca8f505593aa5e722d8d0550b6155bea1386b704e954ce13b891d1e725732a95c89911d102ce05982809d934db4b5b947088071b0413384029d1b3b24aa249dd816e3a3428f95cd2daa2772a83c3b30bd654c4162942527063a2c5298311292d3dfe7bf91c6aa0b1b0420154f58276555411781dca9e321bc436882722e2173a1ffc62d28e50a5ea47829707fd1f1e25b81c10a1e5e8c3e354e9ac664aa2a6bca492cfd4b2626891c887430e84a2b500f8fd63aca7c0d2690fee150c26f982b0c4139ae021807b2f8603d48074e3d99324b226fece6b1f020a9c71e853b1bf93e06715853b1bf539ae73582ad05563e0214fd52b053d530e29d8752a5cb4b94b9654c1a92a2c4418f8b58a92b0c8ca99549189d61a3a822c529093d1d6627b8758848b01a41224b1786460c7c58b503ba0761a5482254679b7618cc95f8d1285f717bc8ef852a848b091417d87a2a8c7523cba783a6a8c31624c10545384f2112c152444d84f2113430b45ef8bde09dc30a51df8d6a50944f546918dfa4be4b23854d0d22477a8f1c58523c550ee2a58a2e824f049c35d539782764cd62238532a5d323ac3b7852c8a932914a799239098907a60f48548a5971b6c4c749a993521c522dbd6510b6e547a947c67717594a162f5904aa47f12dcbfa46298c5217bcb1c523580b2576a314d7891e7218a2908c4a72c55458e28f95ef2c8917362a8941f10ee20fc446956f0b99457e2f5955e92e316342e389712a3d44fe37e86ff1b4544ae28f85eb242e12cc3528a5ea1c717c48569692a1431b0459650998876112c52f45c98b0e17225f3c5f717ce5d7a80dc26b172d390e1628f891e160efc44c871690a70cbc36785830dfa05f428a946b114619ec414882d10a61f642f18e42a01353c45064fcb971e160c53c4f6fafbe1b74852498f8e321bda20ec26b04d22e821f7c4a30db61be432e85f3083a1c3448a852d0a661ae42918521131e05447b7802305360dd432783ef2fb653649c24f6f8a461ae44f58edd00b60bba7afd60d175510762f9851f136a48749ff925d2bd61074bd84ea1a46a582c1348ba49b9f05f49f54da79e561f02646c13712152bee09f8afb0a610f561e983d51295320606a84b10a0a548263ecadf286606446404c27896a5e8a60bc6bf0cea2eea605d6e11bba112409f853297ff0ee4116813897e31bf4bb74bcf866a3e225e1c6fd227d1f1ea6f87c7225647924ddc58d13752eee369867d1775119e8d9846709952f062f887232c992efe94794ec977716346d94b0daa1614aa56fd40f2abe0744a198ee304023d6a568d00920ed2b3628f8da69583503c25b82d4956b25a42bf89609567069c96547f984de1fe2553c4b70615096e258825a8ff31afc3fc4347908a0d1cafc9534954b12dc8f285031c8e1ad4a19940f04024ea2547c3352c052a0e2fd8b0c939f410c33649b3858621824ccd11d261a0424266498faf4e05c224ec49d0989131e8c484c6928f02c4bf6493d8452273a327c0e70622193a48ed383087212d417084ca895f5e3c25780e88e0b0ed4b098333087212d426244178f7e1f441aa402b805602b403986e1082e1424286813b27fe14cc2919813070e07da20bc91d005602b403985fb0dc208bc09d96ab14024ffcb8c8533261e021433186b10d6a1ae4c098705070e105c8328426816702cca3149358166518248ec0ad00e61b842fd96ab0cc65ca2486c2c300e122f6165970090f7410c00a4865a1421312382c5e10bb6413c26082d5ae9619aa053c4b5007500ae03980ad034a1b842fd838700560b3c1dd80b702765aac0ed94470cc63e7477f8f4b28de044497480a680571b84056838700e617ec13e802b2d56021433196790aa2589c831402b8bf609f405686e1070e01cc35f86e910de19d4b5586631b9e418c1b588410afe1c1428f84b7281e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c0e0f2880494af17acb1c85eb284a5fac1dd8a5727d2167c08e8b0300e20a94161971296075fac3078c27214d295e118822101ba536430782bf2f463c24aac4a37adda193a0d5c1ab1bfa295cabe438da3be56ea0d5cdfd071a2c0c0d58d17123236942c08dbd0dfa36dc51b8c76871b06ac68b8c13071a59f2667cf2f253219ba63ec54b1ab5304eaa58dfc9257064c4959406835706ac6de4b97972e04bc95587bd252e270c9b14b97816e0eec9f481db041653fa4eed2ab2a7e4aa20d5c1ab18ed275628f923e926b16240be838e83570e346a689d52e0e0ac40d594d9126927561c68d4d03563ecc49ac31f182506ae1c68d4d078e1c0463b86c116064d4c44c893525564fdc3de929727d606ac3858f2b0d261c5249ac12f1b26369c2c9921d1b491c0e1e380b70e061f943df87d1255655a49f54703ae8e082c2cf80dd02ee4d621c6cdfd13aa345c1c6839b876e3e24162938307360eaa1eeca5b126a37da1c6c9d51a2e37f41ee838d1b6e0b14942438d93aa345c6de83dd18ee37f452b85fb058a406c82586b50bc61adc35785f923a20e3433d866f13ba380c0c789430e0614c24eec6750dfa37f41db8b031ab246e21c6c5e31b7a0e3466786d1077e31dc38a8891108a3c1c5cb49d59b7a27745818dfd18fa0edc1c68ccf0bd627546d28f871aad27766de8dfd18fa0e3466783d1276a39cc6bb8db109fa295c6c9854b13ba4852739d2eb18f927764ee857f1b4931f66de8db70cea31f46d286bf1bfa0e346678e89263a36c263ecdfd1b6e1afc380838d199e4c746d88dbd0cea31f47398b0298fb37f428f931d18f93a2636883d11b8d39ce2c18f8710fe42ac6d24dfd98260c745cb4c7da82631f21c6c12b1a2e0e3463b822d172e25941df831d182626dc0bb8fb310e5356e2c3857f110a5324415820b2d8d28de9e68b96871b0e341db8c771ab636dc581812b1a2e19d46ac901b1da50e360958d1718ee0cbc6ad8db71606304cb6c867925521ef494b8a37056242b4a43838d02ee05f41df8da528661ac435c9344946f04ac68b8dfd1b4a1a2451b81d1096e05dc9db86b70d5e19bc43983bf272137f60958d17160616047694d5b960604ac68b8c771ab60edc6ac8d93088e2c0c15281c104be3694954817d0a2a1ef4a4391fd1abb0ac4bb8856c9ab704ac6098b971606345c52b8c7704ce5cfc3de92971ab60ac4a47948726c605dc0be8da5038250cc84c86b1077e4d126adcb97182631dcb9f87bd23fa17ac9b681d1094e36942c0817d2c3215b26acc5831aaf16ac6d84d1d8d823cca672c0f524b1322e645802b269d327e9be9042988f4e8c59c4bffa1520aac73f4be19bfa38ea14fc29f1d992d9e877946f21d23de477f46e78d261b9a58bc58d2b324b7a452c6c7114a5712560d039153d290e2ad85a693df06a477f4365846203a2095c9ef07624fb4165833528c60f6c9d389ef27da0b2c19a98092b7a0f6c0918a430d621abc1b28ac11ede04ac5ff80a6948727bc1d893ed05960cd4a318fd693d327a4a4c412b87b60ec49f682cb066a27bca31837f0256337c16a857712ca3dba4f7c3db0dba22a41bf8965214927b609f89ea90f7586c43d49e990f65194b0d8bac915317c436e956490f72e4ca328c0e8fbf1b84bbe468d8d7a1a323adc20714151d6636c965e8deb19ec1f6468d8e16577c95b4673aace4aaa327c5eb284a0ecc48c82c527f209d4b408e8b14a65f94a138aad3052609c8b489f28c2b1b6432e45ed8a2a164c93e444d8b1a0f5a176c5eb05da0a9221ec6d106a65c3c42b430f8bd2194436c964d1fbe039c18791c72a51029605288e887af311c5b385ed087a35646ae86151a3a0f5c6ab89ef0c9e1c6c38e8d5b0cc21134aa9977713d61614a078d528c9f18548e58d1c87ab19d4aa9867d0d320f541f643d787ae185468e4507877e2f3a1ebcb6704d617ec6ae843d1ab20f5c521865d05161bd464f443d8c2a347421e88d90a0d18561918b66887b10f41eb45ed863a2f8221ec5ed0dba17a421e89ef188e5924317865107fe2d9c6ad831d17c250946ae92af22ee21bc1df87bf179e3394954825f0c2a426421d837d06ea53f4bb5803a8bdb141c64f85ed0ca2356ca9b886f0f7e3a7c12f95bf188d17b664f85e9087a184c308977704be311ca588d5b0db25a24985443d887a141e2838be0887b17b46ad97b9029a0ac4672843d193e54dc4378d5d0fa254f221ec5ed1ab6193c0a68ce52c3e311c21e825f294e357221ec9ef087a0a92327c3d70bdb2d9c2838be10646236468e4507863a2d9a20ed7b9081729244ed43ef8bda54a21ebcd5d1ab62d9c6ab80850cc60d2c95788750e6a0f5c33d867d1ab217c436e864523664f021ebc67513da27a41f6941b0d3207cc26a80ff05ee0c8c3ad840b1ee60f5a186c30d0c9d07ae9fe851f0ce6169c291868d2eea5744ad1820b0a421ae435a86b1083a08d411e8fc5084e54e4b8583ef0eb2057c0b481eb19324d3cb4e960c83d708f4a9c82cf03d6097c1748a490a0e4a020f5c23d2a725d8c2d381eb029e354c33a83fd10d210ac4018aba83d73f14b8581eb28b21f7cb4e8f4f1cc23c147e18ff48fbf1e643b58c950ea6152c798925f1d110fbe1c183ee83d741dc79f8edb20d23f6483780ff011a07ac17b88a900d6134c925441d8a3e19cc2d3868d2ba2) (q (ReplayFast.packedGroup 6 0x421c21191b326de18b425243ff87fe420c1288e390842028c84488b3259e1cec16987eb20fe1a54848866730fe421a1ffc25104ff38e421092cf059e0b64169904720fe018413f860f211d0ca62689086856f0adc7a042518146422412890850d2a4244847849307fd0946051908909a6041c80581011dc2422c0068421146220444079283100e1d246f88f4104a2002422c83138a7605647c5425182023b84083900b1be23d0407580d1014209440d281a90ab61dbc7ee425181d603446f880a1234e094203bc1032016040471c80a321124214269806b084203ac021930100f6186439d873f0fd61a54848937121020794c49987f101a41fa006c0a32112423400680418b76422a006c0a32112423426a8421001a42140208ee100ee402c0838e39007a083484380871ef20c4c971420d820e38e410680a32112135421080eb0a02203c3a4848910f901de046806b0146422426a842101d60ca403b931686530834051908909aa108417b82f3210241fc1948811101e4a0c4038667210e10543bf877b095a150c7ee855b1f160e8c0d1480d8cce421a22dc73f116501060069085211a028c844845b00821cbe34a90908083421c0808e390146422484681d30082420a0e9d2c9101e201cc3f4041a10e040c80581e7020238e40519089008241fc17981d30e5d010602d9087020238e40519089101a0104170827f0c1e5cea020ce391c4e0104823480d8146422439d87f703a64bca22dc1032016079c03580a321121354075880d0e7e556c34a845a901b040c80581e700d6028c84484d501d61a54848866720fe556c440928310192206081900b020238e421080091695203605190890d2a42440808e391102074e30c987c801b423400681d3210e0be4179845b88b642423ddc8130a01074e051908909aa0ca4407880705f2423c84880a32112074cc3f908286531084051908901d61402006c0a3211242340068ee10202040c71c87bb0d2a0ca4848908f210e074c96490828f7738e480580a32112108407580651022203439f8077000601ea194c0a321121a5484897a5211d00360519089211a135421080eb011a00347c5806703e2465a006c08d0146422484684d501d6003480581071c7201943dd92a3018e3f7484081231c7200f421080eb11661cf43a48328810f38e401e8065011a028c84484d5084203ac0698f790a024b8c16782d3101a389c83f92a3018e51c47ee83a32101003604680a32112423426a87bb0fd601dc00680870952421a043c0651c72021c8d947bb8842028c84480eb262d1086051908901aa11c4845847f08f2420c9a5908484a33d0415b9086841b424405186952111028e075810502123b8471c803d041a4244051807b26be0dc4b6e40a3841a4244084810b2016041477080eb0e7a1d24128842101463d023cdd4791fb9028e71c803d0f36535402f908f0e4a028c82382cf05a6183c3d0c27f20fd1e6e238874387fe423a1b8c48308fa420c84781d32109094639e8749021238e40828ee1007a042c80580eb04a207940f081e321020dc47ee42518e821e3439e87490e761dcc0848e390216402c0828ee101d6034c1288f41036638dc91e82131ce2411c16783f720fe51c412690810712510c9918fdc856f06940d48fdd023a2282128c2b704a118f68bf8fdc89c34b3c244c2d308b7199c83f42b78e7a1d2439d87a1041a42440848e390216402c0828ee101a2199c83f82f31ce20b4c0d281a9056e3f741c493d90335094639e8749021238e40828ee1210e116c8428251091e1224b939083275e3f3439282cf05a617ec823954920fd0946843845b04a2421222dd08b0e761fdc1069091021238e403281051dc20234085900b09b21dfc90495130a6a18648409371211909463a0878d0e7a1d241069091021238e4085900b020a3b84128845b0b66375418f93af2426420a128d72503a60944841445ba1160834848947307fe0f5c31e86f916d615345b844218e7a1d246f8420d841a422a128c31d275d0836106908305f2042471c8065020a3b8401e808d0216402c075848316961cec128908d09c6079c402425181d604240828ee10216402c10690831c7200f42418b4b0e7a1d241288fdd03520282128c73d0e921cec17c81091c7201940828ee1007a0234085900b01d60944a8988052102078c1b8cf8b02460ca605180a105a60694a3c907e84a3034406980cd09ba421c2b98b6d239d083617c81091c7201940828ee1007a0234085900b01d6484c84284e1211611f45a5873b0e7a1d0ca8988050e921eec84081e103c63f747c58251208e1e6c16c820d1c4e0ca2128c109021605d40918109021603440668f4706d20dc476e842104a2116a214c4292d1135de35f94009ab71e1c07b85c50646086a6acc67b07dd355e25b955f05aa391c2bd84eb241e1c3a6a6cf85096e3b22332c6b70d5e17e43328edd00e12e5e05b94df0322557cb0f86b70d5e3b74177459f83b60ac4ac1439187764abca2483c710de082c3e8859f02ee0e44a6c43c187822e5a0c8c1910a4e50ca68bc6db2e1126ce1dd82ef05ce02c44d94913840a4ea2225d5b5038217ac0e882cb0896244a63bc1c10bd60744161942b08963d5a613c6d90de524362589319286d10ee6098137087617aca1297eb214e243401d443b8876309a609d7eb2b99) (ReplayFast.packedGroup 6 0x866845848511661d1440980ed001a16cc28084d709a242442709086841b422c26184c12112421c26882191c7203e4242820d1022203c39f880700f60024254421980be00042468088841b130c844908b001a16cc07c84850249077e844908f09ce47020dbc00d0b665f0c97691c8828f464471c412589820ca42804117891a4d9a063c8b301da4e32062c78701430c5c10d409f85e203a203fce392e4e01fa03bc7f724d2116400b8146808f0db471c400d825e011c844908b001a027c84280a11f16028c0628e3901f201dc20d80c7027605cc6258ad5041602042a9881d104249a43a0911911664f748fa81b6810314e404040c7813e421403b841b008e4224845800d0b7602069b2908c80ef031471c80472112422c006809f210a420c4da80812f861d1440992c900ed0316006800106d9028e000847f090a420c71c805f0111028684580472112028424281591c71028684580472112003404f9085014642342dd813b23660282051d367136a4732050d087211a50246af9547120d027e8458047211211e400683d70a6a14ec8468f8b027a04d409d8157040a4ddc80585c513ee169c4da851f1d2e580c6b585af1ade13dc526400da116011c844908f087e420c4da809f210a127c189800c813f124c71c97c30e8a204c04092c9210e2914316909109ae4722006c43f136a420c84784712116011c844800d210a124c71c97c30e8220840408552801b10fc84184712116011c844844f24fe127c3fe88210aa6171400640818b8a16ec80591d7211901de8d99086808f011c84296e130be423a023d6e1211602048058047210626d423a84110f5201dc84685030b52077c1038201040a0dcc7ee8f8b022e14ec0a387690ee21fbc41184310056155a023c0812016422c25e9087082a011c0ac8e3908fa1ea4489908c810f11f40434047897a421c26c84c305063b84040806b21163e2c29d908f20163e2c0f180ef000204d409d8173264e411c023872505b21d2c3a3879324e2544c179911921021e6c83f4081a116020426184bd1dc2421c0b181571c723e2c23e853b010f5f4c4594081a116420c4da918f0386055c8468fdd1f1614e4ab9872680ef4d6c842847507ae14ec29a8f8b211a08148c640418a760f5a00ed213210900360b1900a800719fc848400187fe3b840808e3900ca000484682512016079c05190890b7e003426a8003084203ac068804120fe007416782e11c4e02043dc873b0e8242043c683a104363f7418c92a2808301940f385bf09aa4b34aad878d0e7e086c1918080803b0ffc77081011c720194000908d04a2402c0f380a3211216fc26a80030d6e1acc35c80eb01a609641668887073e3f74840808f25690036000855b280a00340d280a32112000484684d50006034409495d5033642041d281f320fe00747708101020638e480592cd0b7e0fdc3c68dd4803b000c00681a5025203440cd83a520fe575484082fd000242340f980a3211203ac169801d1c72041c80585bf00ee62b200ec0a32112000484684d501d6019401e8792801b028c8448001211a0104050900b020e00747708001211a00340628087041a421a006c0eb014642242108001211a135400e8ee10142402c0838e39013e031c84180030b3a04947c5836921020bdc006409f807a20c4417873f0e921d5c18e809e824b000484685392115031eb5f92568143000484681e7014642242df80eb042a01de000908d014642242df84d5084203ac3dd878e803b028c8448001211a000c0758101020638e480580650b7e00741b49081080a0fdc17b82190f0e031c2ed89d0803b028c8448001211a040c80585bf020238e421080eb01aa3e2c457878b0f0e1cfc7c08e6b003a421434a9083272a18b48484001a61e26d484581251c720404770800304a2402c15b84210146422407580d10b8a02840d281a904fe3f748438077303a13447bc8389074a000400385d720fd02860928e390006094480582b7014642246e9878f10260284148841b14624212050c0a3211209448058003056e374c3c48749024a38e40808ee101d6028215bc1e503c642041b48f8a8523040477080030d661ae40668047008a411c7a0811f253504961288075024a05ca13fc1b3056d049603a825102ea000c068812502aa0cdc19a83692102094480580a3211253bc84590870126134413f81a527724c3a13fc1e5014642242b8929c84a3094484180d501a603445048ee1020e09fa128c0cd01aa034c0688a091dc2041c71c80030d661ae421080a3211203ac1288fdd235e4b3c0d682cf05b23d04823811f00ba3d4499c840f0bf64eea128c0d101a603545048ee1020e38e421092cf00ef000c35b86b30d72034c16782d3110e41fa00ece3908425c9c040400d9c7200f40468003084203ac46597251c4e093ca2a40038146422439780a32112203484284d307fe3b8403b908300b6422c1288e390206402c006842105222d2c04080032e4a15c400e90808ae301940f295131ab50a46051908907fe3b8403b908300b6422c081900b0b8a003407587410f1a423c00e86272101007606a80d1019a4c3c14893430bc21894386871d265a15c400e480d80ee420c06a841b238e1226245908e80ef422c1288e3907fe3b84081900b014642242e2800d084210ac03b8e6b0e8a204c34a92c92122))) (q (ReplayFast.packedGroup 6 0x11f40794185824a3b8400b800d1e8203bc0b890830282420418281e5211a004c84380930ec242140358755211e1d2493c81b7247904960b89083211a049408f8184824b0504840830503ca004c8438093001a3d040928e3900ca00fc07a819fa48a2d2a092c1712106050484083052116423408b908500d604940c2c4c3211104960099087012603f42e281252a4d05ce0099087082600347a0804d08661fb43f987eb0eca12b4099855b034a069caa38fdc82e30034b61415780ca120c07a924504190506105800d02ea00347a0908d000205048488ded13f23b8404b8dd702263f720a0c157211a081c000814109d2282c009908720fe420c8479279208e512c3d5880b0fb9055e0a081470282422c0ab847d0039055e0068f41007e42341038001028213a4505907f16961cf43a484c31dc206cc7384125902604920a0c0171dc242248468001012a27e4397411fa11611c423f8479210603ce9b39084802f00347a081b3002d03b64038a431d65031e8ac85a6813b18842a1877110024de2040c021067a509c05c401380263b840069620802700347a0809d008a004c80580ef0366047c84680811fba031c7c593410b663832063c57302e6172a040c0132016047c846800d1e8206cc00b8121040a02043b1815681031e2c0a04013a11600347a080f31c7203b40098fdd035a10040408016802703cc2538219211a15cc8c784a701e6086484685731c72422c063908508fa13bc0769089002e06942e591ad00263e2a063c4a701e608648468e39001a031c7ee828d002e06942e58170818f00347a081ad0572031a079c19f0846462c0cf81e109da0274845800d1e82422400b81ad1fba05747c591b301e642342b984ab235903ce07984d50a7206120f0c00130b1067e845908503c2420c25e908908f2067a0f0d085211607840ae8f8b001a3d0423a81ef033e08568d0908c83c3003423881e1033d07be45c91c50e4d067e842908b001a3d04844801701e606940d68fdd02ba3e2c00987fb211a16ec10a40138a76134c00085b3042a42342b984cf0baa067c178801303de1c3c1cc9080842b134c7c09316823f129c10c800d1e82422c07781e7036616f400b8215097a1e2c84192830e4e047a10cce3901da422c843800d1e8238e401f8219211212142dd84d526d201ea10cc00d03c312f429941df801a3d0401f84e509ce421c842847d0a6a070ebe9807a836f0b648234017802e06dc03081df1c720784b938e7b059e070a0f0c1df1c72005c0db80610c1e078444582cf05a61e820f0ce392112121484541df802e06dc0009327211d06de84781b7002e00048cc41c385a64b5483f4017a112420c00b847f2115005e8449083001a3d0492b874b0ec603cca2f80170fe9031e0068f41008a031a0dbce39208e389cb734185811a00347a08001022207c4937975305e21da414487491be2402a0b9d8490345058e0068f41022206cc02287672f41055e0068f41034e044ca2f8080828300347a0811303c21ddc0c2855b01f6085484585b309ca16f42d4908c8243082c006816e823f622c842411b81f6158a040c4bd2105011e29a908a808300347a0820503f608047c5900b1fba069c457400d801a010408d9085008e3e2c04089b502ae176c10291748103046c84284e70102471c08d908500824d22040c11b210a01fe247908e808f046c84280412106422c0068047006e047c090811d1fba05040b18e39008605cc84481b700fe1cec93491190a1202020dbc4e7091e47020b9c1631c72011c08d90850082420c0db84d71f7a42420b1c047023642140b982190236421400681630bb613cc9ba4173808e00dc08d918b21090506090811f006e046c84280412106422c238847f03bd011e0209083211600040a084710906011a0a0c14102364214020800d038605cc71c852b0d621ae4b9e85db09e6109c10cc493211d05ce03a817283870104841813b001a00040e1908d0baa07ec2e9908902c638e410c81b71dc2135cb18909105ca3d6c58680628387070c7ee908b001a16cc29c889b2bad070e0208251136a070a128c251211a422c29c811b210a0104841800d0b66000480585db04b238e410687411042154a12cc05114810946020813b217e14aa106c0431695046e0209083211604ec00685b308ea14ac090811b1f1614ec914881d0fee49a47c0877f2232423431e908682370104841908b08ea055c80581591c72010c07a953b00f5028e9e1911a8083422c09d800d0b660004051908500d6083484484c31dc2023408d908709b209440208e39116603b4043873b0e8214d429d878d211a3e2c27485d3040a402ca72911b1fba025c30380e922e60bc45819080808309440519085041a4224845849702b201047c54251814642141069089211611f40a3411b841a422405190852116464471c847d041a42248c88e3909863b84051908511661d043c68821211604ec00685b32452154c7c585350236055c846917f04a10836051820c84a33f7488d900a841b42148458479001a16cc1068e3901f20944408873f103e423c9ee8559208e1b84307843f0cc5094607c908b08f2134c31b800c841b4214845847906260f5c24c908e8147422c20d820d1c7212340ac8f8b0102094484480a307ad09461068e390836462a106c20d24264222106c20d1dc2) (q (ReplayFast.packedGroup 6 0x1834298404d8b2634e2023c3bb016e167c03840418d8e20dc311403f8dfa4f3200ec6c106dd006e24592388027004c58d88bd2fa2005e18f831d1645004e58d88bd002619d400b832314222e7a00bca11160d004e13e8b1b15060c7c19188c3117a19d4009886f108a00acb7080170856112421f88251f22198c58c85e30dba4c4200bca83063e2c6c45e83230cea2c1c29989b5025e3a844a785812c5e2a22009c6e50d922c42006c65b0941002ebff83448007025404c807d12810006001800102e2122484140038006402c00e90890016003410a400b802e420c0058e390906422a006c00d1e82002c71c801301ee5cca009c013210e136c000801b238e00dc00b90830826000c805873b0fd612b43bd855b1fba07d40ce822f1aa500760099087002e420c0058e3909025f0c0e9873b0e7a16cc3f580ed1d6656b4846401b802e420c0058e390002004c84384e709e6422484684812f86074c1eb873b0b0e403a00bc0010836592c00092130e5e4222005c00103c2003429940018016000484280032016004c843800d1e82005c844815d1c72426c01f80f90385005e0058003201600040099087210a10540068f4102ba38e401f908b010e11f477080bf09861fbc092400b8006402c842800d211614d4846800b211248748c7400ba10a422c00080032016057471c847d0026421c0068f41007e03e403d873b0fd63892000d0851f160de40099087210a105426c80410026421c8428f8b002e1dfc238841509b2002c0068f41022201ac049800102924464be2834b1fba42049869047009612a4404801b04864a9c83f40178026421c20a84d90f21002e7c590850026421c0068f411c7200fc00b801d00161dfa00ec00d1e823e2c0888013210e421420a84d908e2426c00e908d0c4201063a78768803b000c8d0900a802f005c71c8f8b210a000c8058543211a007423891a1213500760068f41007e004c8439085082a136400e908901f2080c03d401da10a000c8058013210e463c2ad84c3234e3b8422d8808802f00347a08e391f16004c843908509b2420ca6a8379009a4de4005c7fd1002470c3a280cf2ea5000e00180171dc2007400580652b85002e0058003211216fc07e8013210e136c0f38093001a3d0403c92870eaa4964938928b034a069c7ee8047000601048419089083601fc7c580750e5d01fe0008003002e3b84020908300b602e416780950246551c9db803b0f4e0e241d1823f258e41fa03cc0412106007403c804722d6045a023c0032112421402384792115011e0099087082a4a0c0019089008e037a03cc003001642242df80fd03ce1e2c18c821a80eb00347a081110082420c00e800b0c4245ac8424041803a000c00b8ee1001642242df8013210e074cae1401d8016000c84485bf01fa004c84384db001a3d04238801d210601342098dea803b00742449084803b11c40099087082a002c00190890b7e03f426d85011022011c94180de8007422c00e90830026421c0068f41001601047ee809309b6079c00181571c72048403a855b2a8e068c84783b504163b9c0ee40758026421c049801d2106002c26d81e70006422c0ab8e390b7a01e440e807f08e201d42a9407fa11600347a08013210e002c00e908300823f7426d8413024201fc3ca882f100e12b203fc1fd0b0a004c29a9447210a139c9ad846d084a513c2bb840880f3004c843801d2106002c26d84130fd612b2020c113034e1594a2f8de90449000e00580010082000c71c8075008e52ec8424047808e002a03ac49100e9000e020800b000601fc03ac0472109000e00e800d2106002c001908531924d6a001c0bd05e2004c84384db26021864a488002808301047c5800105ee0bcc17c908120fe424404c932480830074841800d1e82002cbd080411c72058c770911d001a3d040888013210e136c2388491013a4212020d1c30e8249c43c580bd001a3d0400e9083009a002c0f3800100ea01ec03c94d508e2139c28885b30141007600581e7001a3d04020809f1f160074bd0927123861e2c3a080f3017a084c8c88e39062e01e2079c00b013e3e2c00e800d1e820444009908709b6024c3f0401d8a86007204fc041232238e40798fdd012e07f484580f500ca004c843800b09b6079c04980010b7a077c04f8ce4822f0be484840f39c7203d40068f4100ca010400990870016136c0f380930aca590c112876d0ee6032c3c38317042501060068f410366130c770400b8026421c846800b09b21344842908902e21d84841400ba11a002c020811f2111010607990912116002c1b88e3900824644841404181e64244845800b08e211d43a19084801703cc848814121020794845908d0026421c049800d1e8200040058e39007e03d45a581850e820bf43c68f5b023601041008ee10b8a3f7484481a70802130c841400b81e642440a09081211a082c006800101f6002c0a382fd033e3d6a005d08d00ce002c0358f8b210a045c0b99082833f08140b74147828242040f2908b0026421c049800d1e82000494388050fe21e1c08d8ee1009e0fdc10d85b30b8a02248449189092e4214092c5412105046e0f2800d1e8206cc08d40f3828242040f28013210e024c0068f41060a05c484181251dc20114077801701e6051c0c2c065033d03ce0b890832116423423881851c72) (ReplayFast.packedGroup 6 0x1ac435991ab0d5e466ca81827904360a341c18b38851b29bc592825f2b7e1f0c42487c50d82086c192828d041a19d452a870b16de160436c8b69243a147c9bd428d964a097cadf87bd22e20d2c10d82f116de0a341eb427996e6086c17b83d714de4b2c5b58583164a1b04367967105fa09e45878677177636cc6ac8b6e84f329bc59282f704364b2c5b5858312060f5c367967105fa097c13b827913d60c4c5a492a90f7a47f445185eb15be2da2189ca6f05ee086c9658b6b0b06240c1eb86cf2ce20bf413c827713d617acaf542fd964a1b0412f820d04fa19d49358ed3077e2f3c5a442f7964a097c59c95bf0f7a45c41eb8b3916e6086c1468b6f0db20bc41af91a90dee2d5c8e9962916d50a365b984552a3e2d5c2c292c32ce1086e10d8b71164a0a34481843b2b9a04bc5b9864f2aae2d22146cb0f164a19dc5b897d1041a0a345b58b7327e215fc22389b516d10a361468b2516e25f441068b730fb62d2459295572a7e529a146c163164a2dc45b992af16ae0a3453797f11692086c4818a36851b058c21d821b841a17ec5b88b730cea4fc4331968b0d8a240c47e8901064a0bdc5378581051a2da45b7851f24ba086c259915684372dc45b9890304350bde5b992af10da45c448183d700f62da4b29867b0cfa38245b786dd0be241949ae42f18ca23e143289789061d0b8695489af04be178c95942cd8cee10ec5f542b99ada35ec6778adb1a4e0ade10780a4851b4abc43a87350cfa0fb4aa9965120720a32149ccab041a0a4c59c820d056e0c745da88d90646323a15bc2b71952198495785e910de21c43df963313121b041928349025e111cae689b5176a3f3c74e42b7967210ec18e8bb48527262431442918d823a741339514833b3ebc0ce420d856e0a446528c4d1aea0f5c36782931ae61b944369171057235a410697bf19d50ae66ba96472d3619eca878d70856f35841498d731aea1b141488ca50dca21b48b8886f104e264c69183d72ca6145433d867d1ae204ac2f886dd278246cc2e789fb13390a4e1488ca5132648646914291852216144c98d231aea4b0c2268d688523264c691834b010a35cc148963b19d50a46626829115ae35d41e8931f11221efc3e892ab203e04bc0be902a8523264c691834b010a5acc6b94219865a55dc8a2942f23b6138c0f3893a841b35d419a83250d8a0864148820d256d0a466ba86c50dca21b48b88292843335d436286e510da45c419a829104320a4e1df83db07da4f14691867b06c50a466ba89fd15ae160410d8d60851b07cc26a82f729b5086e28f971f1eaa050a10cc9fd076a27c40c583a70e0a0b245b6420d9f1246920fec28d050631bc0f780ad18d6307c11289692a6e21bc3e88a3718e2055c14180ad18d65f5c60f41ef98de0a0c11297cd02ae07bc63685f118e2086c9578c6b10de19d410c81fd153507be14182250c321b1c0f7820d18d50a3614188d904490a260be91ff28690a0eb8b8c3c84ff179433a867d1122224c44a884510a21cd4a76848708e61a6212cc3b3292d094632892b8844b2e9c18e8b2a8437055c10d8c71255e21b48b8886f104e17a44b487090876509463b8a9b18c205f41128e090cf6053ca0d42258bd2326c289814f0ad1086e63892af10de17a40ab86bd12d210ec54d889f18c2514c25996d523050836372886d22e231b4638820d2a3d086635e889f30623182106c5eb14ae41540a741ef98da5a0c43786750dc207bc21581570d7a083454d889f111e3182106d5d304be03742fd836a83fb1b8433a81fd0cea4abc43691710dc20ee44b480f90be20834630894718ae594c10ac67b1c12587c8c1420d841a31ba109c4b72a1e404cb8e420d859e03e40ab83f512c6259c638820d28ea31b2106d2af10ea1cd42f295d307aa19f41538040840757bc14041fd98de17ec0fe820318da17c4c188c70840731ac637836b2ba5080628f943929be223c0e3943283fb31bc07c81fd18da31c40a7955283fb31844b485f118e24abc9f8886d2c1e45c43918e3d18ae594c33d866d002a42b4b558f7a83df19d44128c6e83c31c6c20341df8d8219dc44241d3a96631d20e6c43f0a1214ac266851f2c620734b34419f863a061618f8b6482c70e2c5ab4157969e067c68481b7030a074c68681572cba058a0e9c1b7190a602c61741b783a634340db921919b5074e617818503a633d436486e510de1efc1a4825f2a063424be886751792253c06e92231575074e09793fd0309070e12f9502836f0c8c5a74185830a067e5a7831d2b0e2f220c2c1851a1a34246178d0f0dfa1b145a7867519fe4ada0c2c173122a0e1435886b30d5e466c8d5417382c62d3a0b8d5b32565055e0ab8b4e82c70c8c66d41579a1630bcb82824682931efcaa141478a5614cc35c852113163ce20a0c67b162d04961fe89b522e9048e4b887092cb1048627c91e2823f355c82a411b8ca2309a08bc6750d7e218a07cc12b015903cebab861281db3fc44f7901881bf1b343698d96819f0e1c1a640bf83562df422b8b70817b45ccaf340a1a8622c7c584826f1681027eaba8b951822099c63a409d95120dac1078a82812b5b848ce40879aa236d41078b0480ff58e422397eb2a5901f62ba916880f7147c0c898312826241203cc6c91f46563c27c84a723d501d62c985152ca60a4c2b340718d6a)))) (q (q (ReplayFast.packedGroup 6 0x254c2bf807b187514c629886c50dfa140433c89f5255e4adc4369171152607f454885b90b6a489a2a0c42b040114c6280853113ea0c7c54945318dc259f214cc3b50a3e565c0c9829915f6294a12dc0e704b5140633c97d10a6209a4280869f085615022a6d3f1136a31a437f975a8a8314040fe89b516521bfc97c8b268a635f4433c85a10a03160c0fe43e18c3a3ea21acc3e106b113ce33b8ba8880b10140fe422b80be08ac25b97b089df02dcad4955889db17e4bb944e1a5b20bba26dc03b14a65eb2267d5ed0501029e04d80a6892f1c2c90087c5065e0d245a9826717990156299805520511246b6b93051b2d123677482ab1bcd1226127824d2f0247621edc3670b1a0f6a231c5bd15a11116222936488b7122c9b244598a3e4bf2226ca4905cd1116279936f0caa46c2220d4b52b8110f6b788c308863285c218443387a20872139c273247239b21c2c3850e361bdc35895bb08661c6c37b86af0d661ac437d843f233510ce38d8fb48863457433644298cee0072210c6b12b7510566c794671b41104e35f90a0882308dc28685e0881f08342a895fd04191016955815687df15442a696ab07ad0f6e2c38af287270c8c565436386c62cfa1c0c2ad20b50ade0b1831d2d41049e196920507960a9c21e4123a552055a08fc123023e1634093838107260adc91183db11224c7c1f74393856e049c1c086550db24df408f8583034a1bf41c984432a1e19ec96f86f311221c6c1d288bc8727049c1c085f1023e160c37e840502fa228ca35882d23fa19ec3ec866d05620e4c34d869310fd101632a863b080a597469c44058b061afc33a8fbb2cba324a1c0c1270b06163436786fd0702101436c840f0d7e19d41d282f124d636cc41d83c70cf6107420885c709fa31249e681628823152c90c8d1e881f049c1c084050db200542f8811f0b060e242c6820d09fa152c90a8b170b8e0f1c33d883b1c1219b43359281104e471ca8890e31146236469c44058246047c2c683db11224c7c47483ef87de1afc33a82f11a76486465e43ef9a8e486466443db8246047c2c186fd104e0e944518d9e870306941c48254824f048c08f83ff0b6606ac2f883ef06d20ffc2c1858d0d9e16cc2d38381107622443e0931f024e1afc33a82f107b635921f7c12307fe06ac2f8811f0b06163436786fd0b66488c2d3838111221f0498f81270d7e19d41788b87279a319a093c3bf034a0e246d08633199605f436e837f1fde068499d812687030ffc2c186fd104e0e944518da08247047c2c1969b182e048c448820d0f7e209c451922327fa04bc9558c62823f047c9f3811f299e11041ff85b303565a6c448882711462a9415ccb872b0e06b618e8c00823f10141e383d107fe160c2c685b3023e13f4091854b162e171c33d883b0f7e1f4441388a30572103c2f5915f0cda50dc1f785a7056232f463293e507024aac0d690ed097e3bf2207c7bf03560e248af943718ce32fc8d992ab0dba2674204c12f18250ae633d82b922be34f215cc67b22be0fbc69d411f880a0f1c1e883ff034a0e242c686cf0b66047c448969b0e2619ec20482b907de3492204c67b0bd6457c3369437056246cc204817d114620b43ec93e518a254a462744099942359474c8d62823f1efc4ee8827114610141ff8389023e4f4a202c3ff0b06163436787171122225c3df87d1126a20fc2029797242a28bc27e8407186e047e1c48c5118921c6c46c811e880f4fac0d392aa880b1c5c44889350f7e152ca81844704be26d49548c488803152c5f843ff8b06163434843db89fa152c2e341238a96048a1ead1d50c2a263a017c035005e459a1d3c8eb0a590e9635f932e823f17ac6a68651023d0e8e5598a0c874310ec63b439f8d9647c21ccc5e52a8609aca5b439784fe4f121c5d1f310e253841a143798d823b4c385825f0fb256041734373885647ccabf437187a25a1a1b7c84504d6553a1b6c7532d2e0f5a1b4c51f15bd086637e884111221f9443187cb07960fe41938218824713f4367858d02450d8e59b820f14d10d7e41a842885f7111417d434d8776251a194c3b50f490c5e2fa8be281bf1b1c06f4313acf61b5200ac68b00290bf60468d5485ef1264ac942f18dfe50b213cc5f708c508d627592f084234e5c00941e1a3aa45b46fc85dd29ca126c8d1926700424b4a0b1c279272e086c13c813b243a2da4b598b5702c62dac59281e116920f5c360820d046a2dcc58786cf078e5d0a0b1c21b0e321c3c13c83b90776058a0f0c27904360ed4abd8b7316d60f5c17881e10e2e22443df8b25167259c413c82f716ae5344a59820b025e505c5b4857f04210bde13c96b30435078613c83b504360efc6238b57070a0782178c21b2432058c5b5827916e60f5c367967105e22da42bf843b016e0bf432142f18a3e0e5a108cb73164a240c4808325063e2c3c108828d8cea28dc10642118d82210496887390f922244108821884f309e43608b2484f30bc459c828d16d609e45ab8a6f041e2dcc1eb80a516920cd4b3886cf0b060c9417b86771c862c3a17bd20b0d2a36ca178c3d714de0a345b58b7304f22d5cb388eae851b2c9413c8b57043645b46238b390e322dcc14695b72966082c3de85dd22e2528a146c21b22da2ce413c8b57188e2dcc537812f243a2da41eb8581302909e610d8385122a) (q (ReplayFast.packedGroup 6 0x4e3a0edc00f0e1a0ecc0ee81db118a071c46687d92a55076e06181bb011e02449f1877d22e24a5ca1a89a70e2e58a40ed41dd818606ec4a889a1138a42543ec88990e2e4cac0edc4a30311072e48c800f04a9071e00781bb011e02444629435118d07160dd85be831b45b44c0416f8bc214cc29684c3097a177485f8ec0801f003c061c1bb13c60c8c48d40c1a8ba06e2007c1bb0ae6071c00780c1001e071c0e580c3031a40940b7418d92620c6c484416f82de04fc14a416f8afe023c049899f124605bc4a4413f8796023c049923b255a5e52061c0c3031a0b2c19a86db011604fc6ee803707e504fe09f805b2c5d04fe061813f031a0b241da8093011a07740ed83831dee2374b09413f8186063416583350db6022c4f6813f1919063606181cb07060cd41da83ad0126023404890b31dd64a640e290b90122024c859808d1dd612fc0c68a4b0b72289a0e5c0c301160a620e3c0c3038e3ee44e541c793a2003c49489510afe1bfc047809313ce05be0ef882b2475030e0b781c70186003c0e58383011e024c0488feb2166562c86283c70b41072e007835c838f003c0e381cb06bb0c7c49241cb801e071c14a800f038e023c04894350fb222640e5899111d226320e5c08f012250d43ec8899063e24dcb14892c838f023c4d089e713a2261443587d911324cac4e240c38186161400781cb02df003c49489a1011e02441ae40c3801e1684048816f0186071c4d0834f07d626041e590bc869f0e0c85c41c7801e030c04881c7011e0d3c36792c506bb2544a43835b84ce23e21a7c9c5001e030c0e5c31f038f023c0488929124a251496286cf1259030e00785a1018624dc2c6892c8347055c2c689a68187003c061800f0b42162418f84b71395063668c90b4831326141e3898082df06240078667215a19a41a7818d02de071c0d181b9148a42c20e3d5ff037222ac858416f83961c3c33386690de205ba0c6c667069e06340468f290d2a3c820c6c34f0cd2199c0c484e5097e0234794800f215a063479381c706b614420e3c08d0346123c2d481b8831b003c061818d1c1e40949f381a3037219f451c8a510afe16d20d1c6d928f905be0e281c702de557c0d1435b81a6557c776434f801e030c2d0858d125a0c7c4e24295863e25120c4c1890cce023c04682951d86400c25f86951ffd0a560c48669001e030c14a831f13ce1624aaf89ca852b2514aaf858912610626007808f01223af47f484bf1fca3f9c2dd80c393a2030618f89368023022c074834b011e024475e8fe1141204041ae835b1105003e2ce80b703123b04046809301223bc4b76800f1e064d34734400f8126062404680b7001e3c7450096ed0bae17d478d400f816e023404981892dda3b049708f030b3a28040d18eb50bae3c6c2e785431e1a003c046809301223914778400f811a024c008800f0182030c30c86411dca0d3c9cf82948b6b16d46bb459d94025bb405b81890bae023404980e71d82068c75a8f1b2b123c0c2fb84f50b3a3c322fbc093011a3c6c2fa8f1c83130624a6c459d8a86173a0c4c5d72dda280405b808d0cce062436d86d907d606e4522915d0b3a16a40d185f683135bb45008667031250742ce94571cde4d822cec5d72dda280405b808f011a3b0c76285f51d7d06262eb96ed0cce02dc1dd808f011a5de40c48ec31d8a076c75f8711025e16720c4c3bb1c12587c05b808b03ea06240ee803b00ba03722fbc5f70b9e02342fa8f170a863aea2fbc08d1e0a3c047588543142628842c48a0e8beb1c442e78a4b0b0e28e22ebca010b4d16764de859d12f9173e4e28a21078e269a2e5c1d9280a07ec56645bf934242544a845b98b26284a2dbc08f01224a5c2da89cb147250d44d545b5a52e47f40478093012248ec2b69423137916a67748f290c3a3c4a2d0c945063e279a2cfd43512f915ceabd87192aa106ee1c289770b3e24fc046809103760ec44dc90950faa1ec48088a4f0ae60a9433b9600837716ac0dd459fa63a06ea2bad0112bd21eba0ddc38514c206ec2ba838512ee28cc047809324761624414882d105647cc3ec8897212a26e4095899b0da25e5438983bf0cf607e449f964112351676a0c90948aeb0e1452341bb870a06ec46f8fb90aea293c4bb81bb11be0ee40468091137242543ea87b1202224fc045851f040206445cb866515bd15d60dd88df087624fc18e891a837725dc523858314c21bf4047808d0d8215d449f859d0e161e143d981bf0ae606ea2cec677127d15d65238583011e024448c82011372111c99f8675149d15ce04680912022111c52745718c5e5cc22b1c5570982250c3214557858a2554ab793d10cdd14c69ef853122b5154e2fd854d8dc2004a298c177094e55ba280d61f077626cc998886087df16343629306844b0fbc33c82cf00561404298812b2fa208942a9842b0a9a15fc1008c688aa700acbe8897f0cf258b434f8c790afe31a428f925d181514c61f797d1063e3112280c3ef0a025f4455143ef8a624abc43788450cf20fbc28f80f904025054b8f43ef8a6202b44fa83ef255e21bc33c82cf0256558a1f7c6c50dfa19e495b85530a6202b44fa82cf044a04ac957886d22e221d439a86790afe2ad439185b718ca1b7471e85132ce60fbc62a941b103619ec227899c8aa752a403d45318a620c7c4fa97fd0506) (ReplayFast.packedGroup 6 0x79c87c93672366436423f8b6680ef4384028810921de134c083901901d6447404190f50b8a11e40b180bb02b23e7429d85c103c601dc06240bba032171477f8f4b027e052c91e874d0f1a0c8c05d413f9dfe030e16782d929a64b5483140518112014422e40c189c25ba205cca79063a2a2a049cb7d063a2fda048c1ad170d023e27497a8811b12dc91181910a3e05147cb8ade811704bc02340118be20742007c00f002221bc09f4011802204fc007401181160234008886d22e20b14060800f12b625f43648189077e0f2c5e78948811b00443e880c1011e02442cf894c81170044060831f124100463e880c1212a00441ae80110fa2023412f808b2a06030a045c011011a1f4484a808a811b1f4484a800f104e1efc422808f01260d241a1812f0d521aac3518c13018618148be842b0e1208042b689aa811709ac47a4011832e0044045844704f9022e3df801104be388c1a44057896211943354011832e1efc045801100461124152957f00ae12dc60588270f5a023c049808d012202e202bc7bf089255fc41387ad011e024c0468091028a132c02b9439017306748088931017222da0cec08f012628ac46b80b98b0215b2008d6e101161efc0ce81970376068c19686a9011606f405c80111d7a0474482803b256606e40df40b98116023c04980911fc619c408e89048023022c25884c1054a06fc0dc803b026e047405c9243075e034c00841bf838a003a0dec32d0d52003c04597ab037a06fc260852f037207160158994837f024c048905306823d220dec08d01223b441a080048373003c0458035301e17e47568561050e06e433d80408377065c060800f0f7e0fd43708345025e5eac00941a38596022c990419d8d720cac1a2812f0a2e18c4529419790f21fa43df8e0307662464060816f058a097c1a48343025e0caca138f8903fe0efc1fc818d84164fa40ce416f85da097c20483488183003c060813f8dca003c36286c91441030e4b590951361030606080c310de04fc00780ad0fa205bc4ca8a51032e06344d841898e2a4f140c44197811e02441ca418d90de209c0478093263a28fc48c923b1455062633d97b9037105be09f808b2af904fe00780ad027e24e449185eb256621bc3df825f2b7e248209fc16f0cee003c056886f0fa21eb40468091212a0b7418e825f027e062425b890f11ea538c1d88fb9032e00543ed85af08950626a818a2a827f003c43786bd0dfe21042bf950313621f6c51f40c3801e0304061813f2fa205be18e88ec827f21bc06080c30fa204fc0b7812b10de003c41387d10116023c0498189212a26f44d3856f00f626aa0c4c86f018619d4436917110ea1cd4413808f01264c744be895b03fa15bcb4d895f042606e20b7c0c110de030c33a87d1027e04ac0b788bb129a522c2c1931d03f905be00790952d8a23d209fc00f01f2249484a8920818721bc061813f11da05bc18e892082df25f4437886d22e2209c007808b011e024c98e81fd24760e844af413f90de030c3e89095027e04ac3e8909511ea05bc18e892482df05bc33e81b90dba1f4484a88270116023c049843b263a44ac0ab923b135505be3e8909511ea003c18e941b124a4c740d1413f825626f2061c7d112d6425409589b08183254406089290cee0234048813f10de1eb41ad82dc8183030c007813f10da45c44f3816f179e0efc1f693c5018105be09f886f0fa216fa09fc00f0dca1b244e240c392a22614007808d012204fc49480c30cee275c2f5839f0f5e58cc16e413f930a003c045813f13ae0e7c3e995070b7d04fe015800e818702340488574801f030c0dd88f9018606ec007831d1251030e18f800f0646239a007c0c3027e06245258719001e238c0e58a390b02023c049808d144214542b681bd105a082c3c281bf025e05ba0c4c13f0396023c0498189144e06343be91fd0389063609f81890396071c513858103762744047818d02e60f1cb5e8a12838b15bc509418d827e06240e3808f011a072c5138581037e04bc1d9800f01160a520c4c1c7039606ec0c4818d139616040dd81cb1396030c38c808f03b651ac08d867d0371063606181c7011e024c046809103be16040c681c5286a0a243eb85130f0606fc097852c838b030c38c81c483bf072c19189088313072c0dd808f012206244e58a2b03be0ecc4af89ab286a1f4c8f99545121106260c481c6838b0d3c387418d811e024c2b7882b112e164c28a858101220a248a296bd28d60efc33d81f90319062606181bb011e024c0c4957b076607144e287d7105615ba0c4c581018606ec0478091091220b441587d9112e50d40ef83b3069e164cb5e916d228a0622244c08f012602442b781df069e256c4c38a14869f0ecc4d341db837627120e3c00f027e234c0e5800f119e076c41581c683b7023c049856f1199071e06187190fae4fec0e3413f8396030c00781bb011e024c04885b30912231c47188cf03b648ec2c4813f105a23043ec81c7066a0b147c48ccf069d12260dd81cb011e024c04684891472279c10781bd0a2a2882244c1cb011e024c0dd848927c61df48fe923b0b0616dc3c281cb204a003c045864f03ba28aa244c1db0b06072c00781bb0116023c049808d12a2272c91d882d0f0a1f640df9095025e268414ad1670a6600d424484ec83bf55ec06141dd8d7e))) (q (ReplayFast.packedGroup 6 0x12266e88be486ab0f1c1aa406f80de052422ec5eb06e301d4330963882e311541ca406f843605242fd82932a6e0c74436917110de1f440a485eb02e22e8462983a1185601bc1b843a1afd628da007c6c10e72003a189c66100fd0b361918162829305246938323043505260a48beb051b0c740b1414982924c746b641499af60b3456d858318a21b041eb83a10d9e047c677828d177605246d942cd88ba33bc0958ca9062608349da8d6d059a31447dc8d6508ca5bb45f544658d8257048f9838a8627117467793b51ada0b3462886c1064a04ac654832d1f7235942bf838b240247cc189445d82c6314422e848908ca4aa2244c26b08760832232d3b51ada0b3462886c123e60e2c0468d6488bb0c745f5431b8636058a189d53f2b7d0b3633a82cd04190a36503828c82df05bc189831f17360a2c58343418bd61b84a7186610681026604c809b0ce1113619d8eb688974d8c0ab40c9a09a1ffc06444198dfe2572118c3b9046253748f74123824607f21edc00b14cd0f068ca94c6842f0a7c0618217222d0d9e1ed836728c22ba21d0c3d70b1a35ea1a7c1fd255205ca189c34f16450a4e1498c1a82df07f40b785830afe2a7c63284472c4505be5d5867702de1bf463c416f8d7a218c43882952a6e308a061c0c31b1a05bc50d957c8187030c0d58c5b0a8e2dea061c0c30bf645b46c3863b1b2a1bf45bd865d18b64f342bf92231afd030e6ca8cb3018634c462d816f0dfa0c4c6c3802b03561c649fd8cf907822b949a98899228a16142ee820b27ee1f3c0d781dc872b55dc8a284e307960cb43f487c50e6e0fe4adf91db01f6079c0e343139966316c18980c31a6205bc44888990f7e1fa47db95f115c90c4e0618d3107965614bca8d7e82df2fd40618d3106362dea061c38503560e846c6816f19660c4c62d9493018656fa0b7c3a11b1a06ac1ca829510de1efc62d8c13025e4aac0b78cf8872b2fd41ca8c5a874306ac62d802b052a21bc3df8b7b04d64aa40958cf8872b0e7c1ca8cb2873f0cb436594b104be23dcbd54395835a538a1c5c6ff271106fe366867d0bca21244268a550ba2188a020c67d0bca19d41a582950082554cae983ed10ea174442687350f2e121cb2884d301fe06fa199c3b50665031613780c486bb1b648f3435ba22a16f4811434faa4630621a0c0f325a90c8612f870906923b242538677174a15b453e817d17390b7633a84f280eb01d414a886f0f7e17a4959825f04ef0d24097933480eb533c2f492b300ea09dc00b8b9f06462c1a13bc5e9284a09dc9cc407586424c742f492b30dba0a54436917110de209c43886bd06820d3c09594c510c619dc5d78ba300ea0b721a7c7090bd24acc1a083210e3a1b7414a886d22e221d439a812b1d924ed48d9964f133a19ec34c956109f21614bb392350bbd0d0636e9162864317a495997eb06425094b6a891d23050c860fe85e925661b7414a886f0d7a458c0958315298a19dc420857f06330c745944315974601e416e42edaa664aca16ed16317490b662c994c0852b4abc37286c918be0a545fc82d91b2219d4b628b7e85b31b9495786c9144655f214ad2af0dca1b24be88d91051306b4a81421996a62d441128b0a835b0c7c16793d704be0c741c5889310ba19dc10c82d905ba0f6433d8699062a0c840d693b516ca0a249d68335076a571a0d6c4f907b219ec2f5825f0716224c1a582ed2f260a542239639275a506c30c94cf0c5a18bc4cc81f309aa058c0d688fe85db17ac0e842dd859e0b7216cd3d705b20b7696a805d00c214ca16cc25f04320e2c42e83d90cf61a649b684b709f20a54a6784471332058c43284fd06fe2d7214ac3d926da13c412f868f2fca038c20c95e705125f644b28ece85132d94a538b4684331a3434e86a72529003e00782188427003c93241df801e1cb20edc00f24b5072e007894a838f003c49d41c5801e1f820dfc00f253d06f600787208377003c3ae40cb801e032a0dcc00f24f506b6007926c8347003c3da419fa1a6183c82e419d833e2f7c1918b1c832f09ac0b14191889227aa026c04d1a9506362c0929723fa05f46ae93e483133eac226414baf7206aa0a4d45d035504feb1b88a281db08b44db40eb8b12164c65740c58cf221a2061c25f29c502eea8e8b8680ef5a7cb4c8bd480cf2e2402880671b51014663480771ace0144041c12f27f9014602883490f8a21e4041405180a25a54601405180a2368c03b8d6714760bea041d6090dc901de05d8b8900ee36a4374886f0f7e030c6d18083198231a4135864d2552353c0978d0718060cd407c82c5284e2f3c69f9829077e380c0c691608107030c6d18b8900ee36a405d86e9010621ba061c0771b5202ec374886f0f7e030ca81825f2b7e31a2061ccc1018a030ca8140c59a7e0c8c5c440c384be01dc6d480bb0dd221bc3df8c69255204ac68340bb80ee36a42a78d828107052463440779712019e1c283231a7d014633a96c51711012616982d920a1002688e8eff00a2034406a80eb0212041c8778077010602ec0ac80c3001e40647ce81e300ce43d42e28eff00920694076876f2366156c87484d100121e243aa83191bb100264038749095a00247e8404983c64b74024934b21b102ee028808300ee041c80c8109223a3d2c09f814b1dfe3d2c91e874d0f1a43bc87a85c51ba6) (q (ReplayFast.packedGroup 6 0x319a175c3252b0e0baa192c2eb00ce0c94198839f153207f41c8c3ff18a90cc636286fd155632e45dc867720710c960e6806f064a30745dc87db195a320c197922516790c96175839f00ce1f6c62a8c2d0a9e0f44bd7888c85d701cc6318cbb05d62ff4aec94b086370ffc6be42eb876e2bb40338d7d07fe16ac6cc42cdae2a2e0215bc65b093907360e693fc8533147c149d40f0b0a1f32128c34b04a201cc5658d2f13b2459c6a582930e1a074466e934f04aa34e4a3492be83a317e401a82cb067611340e895ae852709441a5807313b2352c8b385f90e1e0a3433d829307660b2c8df81d128d24fc2149c251069601cc6a594af19b90a362fc80350046587c2b083bc84a31b2ca5f8251069601cc63a828d16021b2c3df87d12b7e097c701934f1a2a101c119428d869601cc128831f182109461e5834b00e61b2c35e86e507da385c4378251072629da128c5850cf61a4c19184190b362e0a124c6c50dfa094412483b3177a19dc95b424984922ef4162942707561adc1df86f527f109261248251ab1a520a124c6fd0cee4e1a115c41515fd08362f880151c12535c33641c594925ee20ddc1091cf9065e23f806e82c713d49ab4149900206ea055c2bf05d501fe1e392d080df01bc1c282cd01562b0c037807f0e32461c15b40ab849208ac055806f032e052403f871902c6071495487c30f7a21248b8929722da046c3cc820d26c6444c78342498456058c1918cd48457058c1668149015601fc03781c5045656fc8b68c8e84570b340a4806f015601fc38c87c323e62124115858127f6347c5e889b5023610aca9a820c845727040cb81490d820c949e694cb0cee083451b8bd0838b01bc12f826b14b20832055c0ab1a4a01fc03780ab038a0c6c70d8be8838b02ac5018ad9038a16046b181c9a43a147c4da96e104550716037807f0e32065c0a480ab064a071410680c517d24fec676935303b907160558163063a561c5f4419780de058c1c283231a5101fe03f814983923a5203fc0ab00fe01bc16683851a4901fe1668197041a05240e283250cea01fc124807f02c60b340e28197041a0c949e68583011a2b0a03fc06f243201fa124cfa11a3d065e037807f0ca218ea0a4c06f04be29640cb407f80de0e140a482cd1a4201fc124820d1586160c69483d70b1a1afc64786d100de1b6433a8db30cf6107203fc14900de0944106865100fd09461668c370d82323c6908d2904a233545008d1f0cea3a22128c3b502920b3461b8c8f1382348414c8d1f0afe0944b57982684a31b041928bd12b9257020cbc197041909260a4825100dd086e420870b11220e520a4c06f070a02ac62780ab1af20f5c6538d6b1a4a163409381628157052410d8e030492083435f80ab064a097c668421b82c6086c6298cf1065e092410683251d1a551421587c507ae1ab428a820100cd0926ac38148843705241248675041a10ec0a482490cea08340b181c90742086c146832300de45b4690428d864633541c88ac2849301bc12482930e360a34198918518562a541c8c11f07ad0cc6149867d0d9a052405583a10736582c1df88c885273a54146c6c1049202ac5dd83d68493072474a824902c602ac19293cc849307240a4806f041a07141d0916d0437058c3cc821d052507160b181c9064634820a4c2cd0291045635f870b0f8a210444887c90d9a1794124957729660f2c8a3914525a2045434386850a7e07120a4c14903930e1403741bf8cfa1b34a6588c9294236cc42881f32eaa0c040e54149851a2f42055c0ab029206fc03385810afe2b74aa58d6e837f314c03781bf0e324fec678851f136a56ec215820d1d1a058a0dfcd6f0a3e160c9ff8adc8293058c055831d17d902ae03783851d2a02ac0a4843302c50526055832d051a01bc0a48bc52c762f441e58455254a224410587bf068a38140da8a85076a55eca0b8f9a829302ac0df80ab03921c2421d8148839301bc1d9957b2c763f541e5821d02c506fe1a5806f02c6087446c8798829308341cc816281570a3403780ab176a0b345e8814922da12220a4d6b300dd02ae0a481bf230e072410d8c7f155202ac98e8c8e843745b403741c999460724a3f858315a507261eb8ce900de236410d41bf829201bc38c871b037e328c1eb81c919d2086e7ea949f00de1b6c33e86cd01560cc456a85c30b1a44ac950820c83932b24673947f01562b4a0dfc06f0e3210ec046820d1aa64a84abc8bbe82930a34037963b059a2f449fd83b30e3234842c1857f1586347c05b81930b9502c62f2867d0e1251dc9528f431126225407d81bf0b8621443ce848710265f22055d70326a62262042c0ab01622f3c19a9173284e5a940c7890480df0524192806f041a021414a886f074a0e4410d895718a607f40e4857f00f631221c8c14900de083433a839102c65b1498e831d17410e460a484ad09a613b46298c3718560c7c1c88ba089db05240378085052a0834192886f04360e921aad44904160d52269c4ad029201bc042820d09a62b7454a8ac3156e01048fc96f72d1e2b62269c20d064a0a5443783a50b02134c12a8c4889a70834192829510de0e942c0887904aa339c03393531a3d134625b9240895b01bc25694ab0292021419a8013058a509c1d9982925d223ac90e89b517ce08aa256c06f2a96004a10dccff0435) (ReplayFast.packedGroup 6 0x45c43f2916f2289003e18c806702f6009c00786d107960cb403f871906460c9c0da84552aee451434085850bba082c6e283f90e661f9c0e387cb03e2451a0dac02700ce0f2c18c889111321efc3f494b307f206d45394027804e30ec03f80511a7a45b4649832d04ee01bc9158d3b27ce34e41238b5a84ef009c61d807f00a234f48b68c93065a2d6c1448d39048e09dc1ae8d3a8513009c5ad8067004e01fc0288d3d22da324c38c811b1a760c745ea843327f6336213bc02716b611c461d807f00a234f48b68c930e3227342fd80670636197436888912af6459c208828d0cf6410c3898585304905ee192805100fe009c0bd87191a7a086e1918b8682f74fec028807f004e05ec69e8cd922da324c33a8d3902362d6c69d843300cd05eeac38675022b0c8c5c140a58dfa1af4437886d108245c434993ac80a3009c05285fb0dc2004c0139609014a01cc14a886f00a20c6c3df886d022a4aac097852d0a2626bc0338b5b052a21b48b895f2822b0294039829510de01446a797d504be04548b38337018a0c6c5a64115a81a24ca028c0a500e625848b3817b04be0144632821b0229014605280730082014210dc337053653f20bdc0a50cea01cc4b09167066e009c61d829510da45c4b04917d00ce045406282c3185a0f1c51e4115804e154a052c027014a30ec6319587063e2e92052d609014a2bb4a81825f0dca21bc3df8276814b0294ac39609088e045403392af073e21bc43687bf2afe0b846418289178d045603f8027019f111cbf586e12a064ae48b392492dc217ac16592550cc226640378075019d029601386e1002602945169167066e0a5443c80271a720314680935300a103168b3803500465b841e482c109b660a41d340b1822a086a052c02704a201cc65d407f80ce031403f802701623364563811f1a5501fe06280b100fe2a646168c55023e019a03fc0b1018a05ec03f8067041e0d14052832f078e1ccc12f95031af90d161918b4c80ff083c2c186c10cea019cbb1807f279a2d32058c0b1018b2e0401383231a6d02c603386fd018a160c058802706320d145ad93cd085234e41d08bd4868b160caf8800f0fc645c434995768633009c31c8c3a816302c40138c93036f0c8c59e40c5804e05ec56340b1816203145e78a87063a29ca0d8d3e700dd05ee1918a72818b02c45758027158e031418f8a86818b0f9c1f283bf15321b040138ac711a2019c19a9427146e516c8b48aed004200dc33a89f315de1b3433e92a510b2170c46440b180ce1bf4013833502f602c44e68ac917aa2f3c1df83e507ce509c51b945b22d234e40108037074a27cc44893c51a7502c6062817b066a06dc6ce8bfb0db602c4a849547063102c60db83451b3219d40bd8bfb145206c4360802700ce0cd41a583bf07ca0f9ca13945b22d2008401b89f31b361b3433e8397016223221a2c17b036e2fec5148a36836f06c40bd81b7064a600451b4325804e01da0dbc58300ce1bf40db8bfd279a2c4a18cc38306ed06dec0083b3041e160c03386fd066a009c5e79427058a0efc1f283e71e164e14952916903ba008401b89f31b3d06c60bd80670dfa009c19a896103fa2e9461d960f146e0b146318f0b03b905ee013969e818b009c370871f27f6019c0628bfb150e0ffc5f740c580ce009c062831f158d031606286fd052a21bc35e86772fd1031618f8d36804f009c1c280c5052a019c437886d0d8a1efc0d8817b06320c945fd89f51b32111cabf82e1025606da198d7b7178d0c960bd8385018a009c19285eb039a0dc2192c02702560c640bd8027070a031414a886f0f7e0c945fe92931a010c9618c817b070a031475097d4847704ac36e872319024df43238bc1238e19eca0d83ed0b0a0efc11d9043045224f47e982092dfe0d5a18cc17b035f0c645d2417b82f606bc16781b1004e0e14062829510ea1cd443787bf00ce0fd40fe8a25064a07cc388833102ae10141e9812f1826366418d81cb1b7d0cc60958026864b0a54436917110de1f4403393ad278a19ec6cd97b902560ac422541af804e0e140628067283619ec0d8829510de1bf4aa981af074a4c746cd80751b3106be013812b03620e14062829510de1f443df931d03fa2bac0ab84051b360cbc0d78c072f710c6e135865285d72e941128c628363009c09581b10b660e14062806705d6555ca53812f04be0c6c38485832f562bb4b628ece86370e1406281b1004e019c17594a704be555c09786fd052a21bc1d297ab06362bb2175c385018a019c55c83ff19e506c61c280c500ce0e4454c40c5818a02440bdc3b7004e0dfc20640c59b3a03146828af100ce047c6c040c581225f34013c38524a20bac6338cbf064a368433a8067018a300401396152bd2532a013c0c5004e073403740c585d60e146c08cbf00ce1b441928da10cea2bc4928931d1b3a5854ba88bbb023e36cc0d5945d1a09009e0138067070a0bac1928da10cea494498e8d9d2c2a13f42008d80804f0e141759735064a36846338c01018a0e1417583251b423004633826f197e019c3688675065a2bc4b0a871d27de34141e8896f1a9e200c43987c9085e10b40d881af02f60d4c18e83fb004d0c961c282eb01220e141758cbf0812019c368838505d6319c65f832d146a28dc68283d1064a0ac41ec867b2a9a0d12192c3d10ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x4ae4bf58f7d0dca21bc3df80ef2a664f5c330860b029a097c0d6812f29ce219c1a4856103a218ac1d88677062a033e0678282835b4cd403d413381de053403d86e1088e4ae4bf581c1001e3df4372886f104e1efc3309533026619dc711800f04be0d241908515174504ce3df86bd083204cc299831d025e0f6a0cac46709ce59920b5c44700de47ac8d983fc829b4e5c03d4133951a29fc5d88a8081df01ec74f95951f0902ee16c819c80f700ac022404d82764ffca7a822f2c5e5554a4d86b50982016c26181d70ce240a42ed82cb1e310116022807b1a5e011403d8c970d9601bc0268d410aa21b8c43682512612003c2878cdd2156352a026c04500f630fc03780bb17b2325c6a58251034a1b2c4e992af29621cac436826d04c604bc40a921d1a5e003c026854f266614640998451037a1d7a05dc04500f6325caa5825080f701142a6804500de01ec1288aaf1842333405d8c872fe20534a0f40bb84a232c41288ccd0a9e0b6c43788270aae09242538177123215bc007407b808a01bc1dd80ef00f621bc43687bf0fa245c440a80bb184233346588355190e24ac007921f2ca6517466440efaa96103a05dcf7d07760114372886f10da45c40778233041602ec0b5819518ea105c68a419590ae0fb42c285930cf61404007416b98b2105c67b40bb8dca21b48b8892b001e05ac63a80bb18b105aec1194b081df01141df934f07963e2463a86b906760cf43958563209102ee2c9885680f7507cc1a404580f60114a5281c880ef2abc6668cc307fe32c2022c07b00ee0114056806f01761c7411c85e125864bf4088812f01de1cac0a6c54f1961044638e978b0a6503be0569429177a3334a418677266d02ee056807b00ee0114037840f015a32647be94f9227e003c05d963f0f9a301203dc22d26a24ed403d40bb815a333465883ef198501ee056840f0dc201dc022806f04fa198c05d807b001e32642d397c72bf641f205dcccd013e52c203bd7f3015a011403780770aa202ec6668b010d960cb42c191651b8221bc43b8827107e36441d18299001d02ee0378077008a4c74bf983b7297202b436292bd001e147c05d9411052502ee03785510176246415a83d1157902ee0378551283e21b443787bf296642ac09783ff028633da03bc06f008a4c741db94b9015a330c6d7872b255e04bc4369171102a103c6c280bb001e594c90f867b00ed02ee855814302ad01de6618dab029a2ec40ab4045815a01bc03b81fd276a01142a78c5880ef02b463a806f12da1544be3804500f6003a022c06f015a011461086cb18ea2a7405d812f214601da05dc0ad165a1b843318c751eda02ec0fe871d063a472c5d440bb80de5f1c007830709a101de62c81fd0b1a05aa022c6e1017601dc88e92c1001205840b480448177059c058c663001101de3708663001202b4c03840e808b0fd47b690411f923c9402281b301de078c088930280cf16940ca96a8808f0d7c0e2400f8176011c0338d39016210ac61d8067008e2d6c007951d19b25bb403b4047870a011a0c7cf7700dd052e13f951e816358bc007407f8cae1842033c63900ce0fd403b4067808e019c03f800f230e1c6409d832325fe534410593e8814f1bf436080b080ff06dc03f8323008e0e0c8b68047001e169c0338b8116ea0b3405390f3170a152c74d806e814f5ab45df407f801e58bc053844700fd029e033800f008e029c08ad3ff0d721c64aaa822f1eba4a2492785b0814f02ec64c80a681774e5c00740a7824e2e0a03fc07f197502461e3837880ff01fc18f80a70122011c0d8804707062fec03385a717de4c6c2a590f2814f003c18f8bfd0776019c05b87032bc2340203fd16d008d0146957886d22e221bc3e8976923f2512491396f703da0bfc07d84e30f45011e023805100fe045469c407f801e10ec023807680a3011c2fd8013008e003c8c3871f2a96003a023c05100ce011c056804100a2011c03380a700fe2c4c4fa8b2880ff014402380f9169a014402380ad052a21bc3e88067001e2ca403f95570117097c04540a7814e0144023814b00ce1b1400780f9263a037412f917b085655642778e0f0461029e05380bb00a2011c0a5c5fb00ce003c07c93b5044a0cc417540bb808e014403380bb02962584bdb89ac829702ec0a58051008e02b4033800f263a17c40f7834d2ce60854a0d414b80a2011c03386c5001e09acb56917a8177014402380ad001e60049f695bd05820af40c7818b07b9029e028804700ce3194bdb80f91a05011e05d800f008e024402881af02962f1c0958bb9014e52c20a5c0470122003c02881af2a4a0e7c0d6831d167902ee0238091035e003c023805100ce529c053c25f2a49024621d800e80ff01440338b29294e2d32023c0471a0201fc0958cbb17fa2e0c02880670d8a1b9443787bf2c82318a03fc0471a0204ac65d8c6300a2019c36286e510de1efc4f0404798c62e0c0288067008e2ff413394a6808f019c028800f255e555ca53886f025e097c3e8804680a3014415c8da080a3014442d867500ce003c03f80912f460374aac84f90d3219ec062961f057e272402e8137014d01fe215807f1a0a02ec63340c58cf619f40a5407f81225bb4007405198ce0c6c5c34027818a004a007c051001e086c013400f804e01fc8b6800f036d05ee1e587bd0f7e) (q (ReplayFast.packedGroup 6 0x5e60fc82c50cde51341ef416f8a2a4b7ca35889102ee209cc0d956e82c750ec037415987ea004a0a7d0091145051e07587db1a91049604680eb1a9102369da808c822b4ed46a4401d803a2e4a075c323172502e62f19216811701bc38c924d0bc25b0422f812480ff0ff424f806e80ef07943dc406380ee34b40458b59292a018c2c1857f158a003ca6c80dd049a080a031c08b1a5e19d461c826b00c621a203bc08b1a5e30e45ac94c100fe1c649fd807681271a54a8d408b8bd6271c1768bd3063a2d6203fc08b1a5e34cc00680cf052a01fc437408b9a66003422e80ce810701d4189407f98720c6c5ac4079a552022c955407784d634d466b97b7255234cc8f98077158a547421580790402003a03cc6750d7e156c1c581151a5901de69a86fd00ee003c2c093cc80ef335c2a0951c80e7003403740638dfa34d2006c00d00c6488435893fd0e325a34b69400d887e58bc006406d87d6085c3a98c951912161c858400d80c60e1491086b10a264ff491193e7001a10fc03986f71d365e44386814700fe003c37f812f225a01b40a78c99092a1b046bb85e519a252b413580eb168901b603f85a7001e01e404181fd00ee41840c4806c81070fac2d3808325ca432a041c3eb21964184135934e80ff003c37f8a750afe583ca7c8ecf12ea2bda03cc25f07d61bfc03c90cb2c0e541203ccfab00ef0fac8658fef00021dac972817d087901ce031922324421ac421f80730de61c34bc88147087e018c91080732f2205e49fe8167094a1484250815b02ca0e1491185a7001a0fac896820923ba296a039c06327fa059c0ad8165070a488c2d39221025e4f9c006843f08e2195437897912ada1c3c0bc84f9091e01cc16793fb07d644b403f820914b60aec03b8079259e3eac172848d25ca3c1203cc6b50862542a03bc3eb1d0e398470594c31ce901ce031838524421ad49f3800d04fa0ef4218980e80db027c54180a11d5e2a22031d3fd025e01cc031800d012601b403b97052cc6370203bc06d001a01cc049802b087e5aac9fe813d00ee061c25380630a56144c0979223001e15fc03c80830ace20a48f995a480f3024c911800f0afe01b49fe8077025e1bfc006839f00f22edc1488b3a80db024c9fe807303fa488cb55960f0d7a10fc09e8077030e129c29586b50d62144c007814f00da0b7433b83152565024e03196ab00e6488c007800d012607f45508c33184a3e1c63d40938126488cb5580732c2a10fc9fe813d00ee061c253852b0a2604bc007887b017253ac2b340b980e6488c3944093887e5aac9fe813d00ee061c25380630a561ad4289812f00e6488c00792b30126097c05c83490f7a47f40c6915b02ad01de21f979100ee05e20a8cc7b065e346a03bc073001a488c21f85ef27fa14ac35a8513025e5aac161961f0ce219ec25380832b22003c03b84912c2a159c036882b112e1c4c45f4077801e00aca7c80770ace20a441591f3112e55840e94073ad5610fc9fe8509035a01cc2f781cc80e710fc9fe812f00c61424b5585b3001a11c495d83eb056e0e1c30c8c8b218e430486480730ab2207441087f70e821654be190c31c92124c866407380e609446668c872aae3082041c72900563262031d6ab244610fc04193fd039a14ac255956b0a46018a041d223087e5e4404183b1087e051a041c0832dde2c6a041c43f24460034015815127f64fbc0ac94cf054a59b41c3960504be0004437816f0f7e020c1a4415984a253e464c8aaf198632c464b820f11dd0546386843f2f2207440bc414d91e247ec298411996fa00ac5bc40bd8cea106203fc00f1932053c1b384950d7e378413585810cea2f0ca4e8b54801b10fcb1789b527fa04d429596e1001e04bc09e85130d621ad435c809907e600349e484c5094e12c403f92d70cce0b2c161825328f61cc4ab69281002656441bf85991c4e046410c80bd2eda4aac202967500d901fe00693c927fa04f4b70843f0a5604d4b178e4100fe1cc48228163094901fe9fe8135027a10fc00693c90a561ad404c86b10d720fccb7089b5079201fcab6816702b20a5c73241199d9e5854b078cff29f101fe05786b501321ae435891dd139e3ab414d83e302a20b94732837d07060594bbf85db0e3d00369fe8135087e14ac35a8099027a1ac435c83f32c5e142c0069631097e3e3a006c50927fa04d421f852b0d6a026409e86b10d720fcc289812f2dc226d4b1784cb094e06bc12f824b00fe429c1e4800d07c60544732838302321c24b0a960f142253e208cd591001e02f420283492cea159c0368675105208ac4388294817b003c3de87c523fa21e42b382950e5100369fe8135035e5b8421f852b0d6a026403f90a7027a1ac435c83f3049a390412584cb0a163c2464f83111a2e45e4006407fa7fa04d409e843f0a561ad404c86b10d720fcc1268e4104961424281850b136a58bc13e807f299e05340d89169017a1c7c08c41b181c652420d7c43f27fa04d429586b5013204f435886b907e651ec0d782c70586094c52d803302a2004c1c18e64835f0fcc9468ead052d06b6b7081351e72018cb37414d86fe0d64939400dadc210fc00641339232003a067c14d01de01ec2238f7d0dca21bc43887bf026606b429984470382003cbf5953304be1af4097886703a20ec41c58349019d06b6099807b0dc2) (ReplayFast.packedGroup 6 0x1c6052800d019e0a5443787bf13ba2d54052800d019e0a5443787bf2a06097c1a4812f06861aac020844700e250e4a78800e81d3010405cc55100e50296599800d00820294223806f0aa216ccbe380b18f8e003a052c021165901e600680a48083010403c80ad801a1b8422e40a58cc24ae203cc04100422cb45c58079014a04ac5a840a5852a21bc3df86e1255604bc006837f0162428a03cc079004229dc5968041052a21e45af80a516a24d4c5ca40a5804201e453b80410dc2004c5ca80830b0204ca041c2950a0e029203cc04100421b840418b2d015a004c14a886f0fa21efc0108079016e57845a840ada76a02b2041c0410dc2003404140ad80820a5443787bf00421b845c580ad2cfa070c1a740ad80422e2c02081fd052a21bc3df812b0bd653a40ab4041808202b458f8b3316424d1c5d88b2e815b5ffc00680ef04be0d0ca5887c5025a2d12046c0210089010602087db011901160068044811b00840fe80ad1715010604680410042603417d80ce815b0e7c59f408d815a0104046831f161102b60208b23073e2cda046c39f063e2c1a020c021165a2d040108b5f011a2e52015d439001d0086020802b052a21bc05685fb0042097c32697e1025e10ac7d780bd017202b41d9833501f20b14afa81ff1392516a05cc5fb015a0104010802b052a21bc12f97e1085602f47d7864d025e3e4c05c40bd835e537c05a82808173003c015829510de0104010825f0f7e4aa407540afaf2214ba010c0ad1c0617ec056818901d200ac14a886f108a02f428b80af13aa147c01089f3031a19d405c40af815e0104074802b052a21b48b8886f0f7e1af400786ff01d64aa41358675074a10645388a6d219e5e4a075c04100560a5443786bd0cea0c6c20c8a6a817b0104074802b052a21bc3df86bd025e04d432692ab13aa09ac53580bd001d03a606e80ac815f003437085fb0cc602b4a5583b707ea00ac16782ef05ce02bc88e82bf06fe00cc8318e5501d21edc00a82f527020002020c02b052a21c405685fb008203ac08a86750312044c0d6800f035e04940c385f10a4e2b7a0c4cf37281904960c680ad035e12dc33a829510de211408981870a4e5ec405c411581d6010401580ad0bf619d409283b303623cdc16f81890d1204520d8c041015a04941d980eb0cea00ac14a886f0d7a50340c4961f05860cdc2fc825d035e19ec7568287001e229420c8a9e831319d4b7080ad030e008419c81890a4e019c25b9433281e27cc15f93b712b206349c8866e824b19d40758041005602b42fd94b90226045409281af85861a22092c0ad0bf652e40898675030e019c15f914081d700ac14a886f108a02b42fd83bb016e037433a825f0c1210ac05589c900ba4b6a020c0412fe602b2020c02b015a4c740fe94ab01f20a5443a873510de19d407586fd0d8a010456081250886543c037867b09fa36fa092c8710d7a0e2c0074115801e0a54436917110de1af409284192c9e045454941ad8d7a0e2c141418d8d5e41520c4c6bd052a21bc33a811310da45c40c441878d7a0a5443796e110da45c443a8735007602d40c38189801e10645498a971522433c5514187896e48fc26486b509f25c6caaf4067804212dc7ab80672ec202bc2574113852a21bc42280ad058a0ecc19a95f52b620eb448c97232706516c8b4802113e6412c2f192fb1f2103ae61a8aa30b06522a056c553015a0dfc2fd8553015a03ac14a886f0fa21efc43681872aea1b14020812b2a823d7c0c48001054e2c1c08992aa8313154c0568187025642b4aba80eb052a21b48b888750e6a5ee487180110cf6190485d800f1b7e558487082430b2e0bcc07f84d500d61e8a0c3c5fb0dc209f4831800d0cc5044e025834b0002491c9f2936302ee044c1df81df19be179ca1989af0a36003a0b8c577001d03ae0b8867b0aa60894056829510de353c33c88450d7a03ac30185e3276a557c007831d0832299a075c5fb0aa602b433d829510de353c11286790d7a09a4aba8041165e543c00793b501d505c60b88553015a0a5418e886f1a9e2cca0b8c553015a0a54436917110ea1cd437e95610b0a010418e8dbf09f2154c112900d0e3a02b414a886f1a9e19e44228a67165e57942c086dd0bbe003c1149405017222a43034147a80a003a05cc51f294a50e428b86310856297c05c8600824b1af442093f12ec9045654890cf152d03ae20c8a88811b4abc436917102e221e200ec08d003a03ac08a401d824a2bfc00e8d1318e61b046dd8147001e0bc46c74147811a03ac6a492bb003a26d425e93b8824b03ac6a4808d263a5b42046cdad18e61b0400e8d131b76363c046800f024a214c57f41259b5a363c046800f024a31cc36080eb1a9236ec37e83b902760034b688c7d00dd04966d68d8f003a344c0758d491b76047cbf98afe811b363c6d6801d1a2636ec092811f15fd00766c780eb1a92023400e8515060e003a046c1872da10076046959101d635240958ccb1b76363c36786fd003a003c0a38dad2d7216344318db30cf631cc4df9260803b023457f85811b76061c60780eb1a9204ac66586fd003a31ca046c0eb1a9204ac6658187181e023463996d1276a36ec37e961d0039061e63995911b1e03ac6a4812b19960cb448c931d001e0b146dd86cf1b5a58740b7867b0cde129c9fc85e30bd9))) (q (ReplayFast.packedGroup 6 0x172039c31d00e502d605a8074818b16340db40a5887601d40528183016b047c0db40a580220b14062816f036d01e6191807280bb4b7c0db4027877e0f1cabb8183179e05e2008c011001a01bc0a1937d002a459cb708255047e471c0078581017a02b41198079004e029402e40278b02018436781df02a61c2498f83d111221f44a9e901f056205fc062885909f213fc27d82f325761e8c18f80c08023054c3ed814326fa459c165833b002201e40134049816a01241688eee8287003403781ab00f200640a1800f0b0206c4056414384aa01e400c81ab0382050c007858100c2003c006806f0b26052a0a1d4a5028507060e680ad0b02003c0a1c1431eaa41520d8c233029506be9e081aa80cf06bc033803a80f301e42238e9f2fd6070400795330b02063418e81b082a7054c4c181ee82a707bc10c851f294a2464a19814302a625ea10cc01903de1c2410c8229043609ac2a0880284bb444429d8fa682e7018c5bf83cb16750476139806e8107128404140b5a0a20b4c76b40af83fa47b40b940818766074404d80b5098200ec057811d01010946200806e8493501c007401d91221f0200cc0190039054600c8150818b0064062424780325e32121c0192e8108ee00c84908473006424b40038032000a05fc019017d08ce00c9314810f006404341ab803206aa118c01913d108be00c863e84570064947422980323f2a112c0192c35086e00c95f6843300647ed421580325b42104c0192ced080e00c8b1a840300649e741f18032585a0f7c0192c2907b600c897883cb00644b941df8032236a0e9c01913bd073600c8a628393006452e41c7803215520e2c0191969070e00c8cfa837b00646c441b7803231720dac01919c106ce00c8d428363006453c41ad80322be20c6c0191515061e00c8c42830700646194179803230920a6c019171d04ce00c8b98825b006448b41258032302208cc01917b9045600c8c148227006466240fd8032354207cc0191a3503ce00c8d9681df00646da40eb8032334a067c0191799032e00c8c7a8183006456740bd80322afa056c019160902ae00c8bf6810b00645be407b80322eb203ac019154101ce00c8b3080e300645a1406180322b9a02ec01915610116b7e800e8043147c0074019808a008421d801880a30c8c64e401980a200840228075077602dc06e80191f5e0a04030805d017a5c8200cc5f92c3e0b0c055801880a3003401083b500a201ecc018071010a5782038c05100f604ac2a6405180420ed403a86e10bd65bb405683410cc24a141ec80f306223a2a010c00d00ea1b8433092b900410106bf1800e804301cc020829510da45c40288045263a008403a975d0dc20034037865f0a9201c406094511b0a1f342c2940b1931030601084571b720ffc6d5407186fe4382028c045263a01d40108b0115fa2b8cb4d8af4808301cc14a886f0f7e008403a80c1019e01046a380511a5d010614a802100ea01c402097f11a2233dc028c0750dc20034037865f0a92032a020c29510de1efc0388045059e010401088d5157a4aa41308050819f01c403a80210dc236e468a8d91255604bc006851700de197c23580cb8a9e115c89d40c18042010406083231a9503060398045179e0efc1d982c507da19ecb0f9140817344740604071804201c463a8a9d008a010405c931d03fa0ffc62c4045808200840228071063a2ea2022c0cb01d6008403880cf008a008403a804104ce3034370865b02561c8c006837f00de54049f08bf2819f010401094a729620c745de812b1795032e07580752c0a21bc3df807500820084370800d019e198409592b9019631d41978d1481d701d43708079002503a618e832317b502561918bb2811b17c404c80d301c60b244e74075812a01d404640b980420c8c61f40958be2026405c8339066e1ae404a40cb80423044b2a8c74817300342f886dd00ea008437080cb081e485c05c86630b4e4542065c0150dba109c06585f100ea1b84009866301d204ac18b8aa681d3032c03a804100421b840098663276a08ec18e8c10819717c436e86bb00ea1b849be80150a4600343318427062e19141f98191016a132c33382e900ba14ca05cc07500423262052c663062d01d603a80a4815b48dc3ef40a5a99e033a041c39d00dd01ce00680ce80e3003405680ce80830104006806f0aa2020c0398071163a0c7c5b2812b01de097c9c5408380e2010448c800f029a2dfc039c07101062464039808300e2010400785892a6219eca0d4083810601042d98071014a003c28780730d8a1b84006844700de185ca1c8551213e299a052c041017201042c4857f010601cc0388389283e44dc44689ff10de21dc27c84d7077e0c14413883f287e03f40f291eb094e026c2b3856b0a3a060c3b680cb0e0a22c2041c041010619dc1ff8b10810701042c193f080e7010401080e9172a020c00797c700e5020e010808314ee01c402085b30a1d020e0108b9501d2507c43786fd0106415c020408380422e54074941f01d200840528b5f0e1201c4010976d0dce020c5a040a590da45c4010891100e20104bb6891902f24f1c007407180e200845ca8041001a01bc075802100e22d44052886d22e22de42c688e916be01041bf85cc81d700840388b51014a21b48b8804116824cac5bc40a580821b8414a88f10231) (q (ReplayFast.packedGroup 6 0x2d421a8145005600ec37f86a500b25d9c48680a5008e13e47bd86c12e5500ce039800d293e04cc74f8447037e2664047837f088e00340c780731d3e1b7405a843500664ea401581f121be435c1198e52805700847a8802a82a3394486a823321b904ce006866300e60dfc00a812d03e2290c87c412d804206c406380bf836209b2058c1df302d01ce0068072810b148429540738cc24ae432d8225035600642f28073004e02140998f07052219d442587c5255203e409580b0810b08940d5865b00e6009c167959100320fd437e8085002219d40968011007e0062042c2250356196c0398027001e06ac00c85e5010a3c1c1488eab109626941214085835602140a689bb001a02fa039c0190bca08c413e821500e6372430191b91086212c00891710f8a003c1a192a902a2090ca8f4145828a00848da421181c648320d7c67b0cfa06ba022c21100890a56be0809884b306c40a381bb0d6a0b52125c1b10be24f04338867b056226a20fbc1f702ad00760be801c849306c4723422d906606ea0fbc20f017905d60e688a6821f388470f82551c3902de36c870f2b9e02dc8b3948d236a510205bc70f0de22364ae784490db21ad435c85230a52064408780b7251a0bdca8c82bb02ea07dcb858d16816f573c21c86b90322195432885290a461ad436c80b9016e0c341ba81f6816f194432a80b90042148c35c817503ee345c0f5970b016e0512087d5cf021e094c1734223a282092ca2041bfa3660654262412d825a06fa0b7d5e1295600bc16296ed076607449c196de81530b14a5583b304461adc19e8671045a0eac124808101a202a4977816f14a5092619d86b9099e190a116c2c504461adc33896db01025782111c2c504b23e2406983112bc219bc040c4b50101045e0088116844306c40dd42118dfa03ba038d3f500e107060f78124833307bc0fe4145806a0cec8ec824d03fe4bba04eca8306d6027c050809d134504de73c85651d0103ae0f28e4c81bb3c441158de481b303646ef81e51e1d036612a82291bc503160628ff903ca3842062c255018901267798ddb0452012205ad3d71d3d00762bf8589016a0e3c350801c818b08a47094045822610a40a6400fa72e5bb402680c500320114137800f148607c4006827d0cc641f204dc09b0375031602680a5814a032a058c0eb073204ca04cc5dd249e4e92022d6ed04224ed400796ed2cfa0494006804503de05dc0558057839a5082007c0c5001d0116ade83b5089a011411681d70ef2026400a94ab0dbe04dc482803b1216107c02b4099a9561adc529843900ad0116a558199028a481a007c00f0136033406b80d901b6007c06e93b50b59003e1da870f008a070422680b1001e1ae404c83a9075a00ec1848222801f0ed4058844d001e17543bc8329007507060a98248808b0ed43878199008a064c06e81bb09ee1b5a0ccc3b505920eb41d586b72fcd011605883b5089a06643bc8e1914a600ec1d680451dc61d6a0ccc71f028b08841b240b1816205bc0dd4139852a439206ec0c5038102ce00680dd077610ec15a8281016604e40cc8144856b02dc1dd84e0844b4c740d58019022201cc1128de0831b04443ed8677019f0634067903d01550a9633b811485334f3400c4111a58604bc95d852d0222116214ad0ed0aca3fb2094c171037604a480b41d589860752149cea502d9089e2968227304a425c0b64291803209ac01382308513073458b4283804214b20f8c1f101de161c079427f83620c2c0dd8171006a405a13bc58d039a5e5a139c02700e509b6010817080df1144037426788a601ba131c47300dd098627d806e84ab11e4037423388ee01ba115c47b00dd08a623e806e843712040374219890601ba0f7c4fd00dd07b623a806e83cb121403741df88ae01ba0e6c54b00dd072e2ad92328343156c0d0400f8af2003a0e0c57b001d06ee2be800e836312dc00741938972003a0b7c4bb001d054e2d1800e8297169400740c58326003a058c525001d0266293800e8127082c231408fafd654ca03cc49b0375011e023966c80eb025c04740678836116a02ec0990ac1016ec048aac804f019c06586fd00ea564403c805d0162009c2f88093123212dc25994a1030613e4bdd91e5099205e402d97f6804f019c06586fd00ea564403c88411122213c01380188163019c06586fd00ea564403c805d012612dcb8e84f9294101e6008805d00f219ec03a801900ce02dc25b94df2e3a10ac27c869910b621147d9860880f300441dd805d03da2e5a02ec05d03fa01e498e818680bb003c06580752b221bf4033857f0b12210443f889123fa547c0d5805d2782129c8ad81b68127032c33d867d2a1e06aa013c2cf03ca06ac36685e50cfa2f0c6688623278a547c049830103e6009c0e5407583da55f2033c1ed00ea06941158675003217ac51b9425019602c4062806703f901d603a822b0cea050e21d8018818b003c0c187090cea08ac00c80b1087607f403a931d030e0f1c95f81b6816b15a4416882b0fb2225c9c94067896e415425993cb00cd02c611581ed0cea006451b8183087602d2052c1fd018a00340a1822b0cea006422380a50161050e00681fd0286111c3e3800f014a01ce039807a828707f4006806f09fa006495081ab0be2050c1b4800e8287003403784fd2b2222740db405d8cf6) (ReplayFast.packedGroup 6 0x70a013c00302de0074008802b001e07c4009800d008e145401380ef01f2021c0e6814e804f0f1c3678157039a520413b401d8056003c0f88013001a011c0018063018203f40d98889036a1454367813f0a890046001816f001e004c0088063018203f47d281b4802305bc00980270056003c0f8800d006600ec00881c3003a06f201dc00301f2021c0be8284802300447d286cf02ae07dc0b14033806605bc00980270056003c0f880190d7e018405680bd035a1454367832f11d2281444885fd0bfe5f82019c00302de004c013800f0dfe00ac00880190d7e02d49688059010e07dc9588060801f003c0b780210056004c0d880bf03763b8c10880752a41003e006800f00ae00ac0238003017e005490d85490cbe441a007c02b011e000c015871f0e1e080416780190cea000c00982090056004400680190d7e1c2c00780ab00b200ec1e380ef010e00ca02cc01125a2016c0fb400f8006003c031402b804e016403b4027804e00aa02cc013005605bc1048019002235dc8fe83a5112219d405a81dd059e1afc0408059064e02ac28a80a50ace3a8c25380f9035e3ec2055c0f326a6070a052c1f30032082443482650b22164c0e480f906a20f0c3d1408182de082400880190d7e02d402c805b01f2566c0e14077817e00ac0b780131dbe01dc052808080ef004c015816f1dbe01dc040c021044101de009802b02de00642c280270cea02d41048011001a0204434832704be01dc27c82610bc202ac38688b4816b006435f800300c6030407e82f1036902ae015816f0412004c00c8011004e35dc8fe83a5102e19d402386bf015601641a880f903861b3c28a9805014e49ac1e681e88157004400180c106a206d203bc02b02de08240098027002200649e6800d2dc24d9404082cf0b66011ca0680ab232640b403b91008157459c0158003002605bc104801100321afc33a94a10cf60a32052c0032462081c9d24091851a459a040c02b0baa1c3c0098003225e4e6c0b78edf03f610448b3828d208608d49d282588027000c0408012811f02fc09684f704b5020604082d6811b0e2c40c9332808f000c046802b299a011a046c0470103552c015407b8d9e1f042c28593028d016e38587d910c647cc20392d080b305bc1048011015a080404880bc80831b3cacd804124d5011e023802a80af000c0658187078e060a023c01100b2015c02c804702de082400680110032016c013832f0cb2020403d80210be2092c0d886c302521aea040c011040219d41bc407b9b9e4a5c6bb407389c2015202dc059004e02b400180fd02de082400880190d7e045c33a8d7725a247cc94b840680b3000c0b78209001a0044035802700b601cc07e80f3015a099c03783c3078a016400c407380b6000c013801100321afc1e38063018219d4a4e82f100e304bc141405b801a000c0b78027041200440358019036a070c07c80bd079a099c03783cf00b319d40ee88690f8a099413883270262076a02bc16f01f2070c00c86bf00ae19d4acd4057817e03e40e186cf00321afc2c2867524d5011e008800302de009c1048047053208ba023c0470356113c0b7937d00ae0c5c8b3405780060fac1c390cc808f05bc006801103be070c0db80df00320cbc38085e50d7e19d4493886306e64602022c4a70b9206c2007c0030d7e074c44481b503661c0468e81ef192220ec2e394a1114e163c2c580fb001d00ee008815703ee00ce0f781748057000c009400f85f2068a001c0030fb601cc2f8802b001e008401d827e801f000c98e80030fb600cc001800f022a164c03d871d0222461406740338076000c019812b00221bfc08882730d82011411c403384e600cc022c00f00060a942c9818c8067004437f8003022200ca01dd3b5000500ce2018070801f00ac05580f3036e000c38e81110cee003c09581c3293a4614008400f815619dc0db86c1038a0cb400781c3215e4ed4030400f836e1bfc0889201001e0042015d31d000700cc001802b008a00ec0db81bd01e6071412386c11d1219dc33a8143015500ee022800d005607c400182090076032c07786c1039a15fc0f7805706f605dc0be82a501da02b201dc045001a00ac0f88033047601cc02c80470076044c1e8931f1f4a22440d687d1138654f202cc1fd02f206640e6857f303d011e0198045001a00ac0f880730076044c092931f11221efcb20814c808b0034015800300e6055c0e180f9007707bc0e6857f0512598433d84a7278100ae0398015802a04b2001c073001e000c006949f001a17c416296a504ea016c9c1944d14a6020471696108007000c35786b1001e00ec01586c1014900ee1d88073042a1a9474f81d104f500ae0078011006600ac0fe8045024900ae006800f002200ec01581ef04a100ae007801100761bf40238019036e02ac13791bd206a00aa023c0030d5e1ac402380728077003400186af0d62003c0088073019603cc08a81cd03de00ec00c80479d3e4ae405a95ed0c56017201dc347107600542e381f1025900ae00c87f90149000e0078011006601cc01d802b001a5fac79b8663000500ee10a82a50cee533c02381c1015604944ed81cd028100ae0078011076200cc039800d00560064118827d0cc637248dd808d03a2083400a842b053a06fc9b5402b801a003c00883b1006601cc2f48e9f088e)))) (q (q (ReplayFast.packedGroup 6 0x4934001419d9d52000a0ccc08d269d064e0469748831f0234541418da3ce000a0c3cdf90005007e046801e830b02349a64183811a5b6a0bcd657000505d6940800282c7569c0014159aa2e000a0a9c08d2839053e0469372829b0234897414b811a4a420a2d3290005050e8f4800282834754001413fa352000a09cc08d077904de37d800282671bcc00141318de2000a096c719000504ae377800282531bb400141258dd6000a090c6db0005047e36c80028233023459b4117811a338a08ac08d16bd044e04688fa822302341f540fd811a0fa207dc08d07e103e60468c4481e7194400140f18caa000a077c08d16b903b60468b6081bf195c00140cb8df2000a051c6f7000501a61c18002804b19f40524005801a000c01b8f670de23d8c01280691eb208a46f995a1223a46640b08f3b000a034406a8f2d0a760a0c29685e111ca148c9d592ef1eca3cd42de80a280d3009491c80031ece00940348df3006e1bc431a8f4505064d9c7b285d9055602942c9858916ed01a68cc80d52695009600180371ece3d8c7a981ed1eb208646f984611e8a0bd488e800501e201a4377802502d202240b08f3b01a63cb40f180df084a108c7b080ed1ed218b406540eda7b613743a393bd0e4a0b3c9f98f3c81bf3d8c7a982191be6022406a81ed238e3d62012cf671ec63d4c10c8df3223a00140f68f5908c23d1401280531e7a4e747d440cf859e1e4a060d3e70005018e0468062817f02349d996f280cf15c450b804784ae0a5a01bc00d000600dc36c87590dee1c34033911d01720bbc001808d006e1d6403386d90dee1c3405c905d131e43ac023836a817302e413e4067811a000c01b86d90dee46a48758e4f043208a486990db005e00449a58067236604e407292ef27fe04ecba681eb209d00de87580c1006e02fc7274037811a0304159800101be4174067834b08da11ac072946d006e055478f40df818211b406a930c819f44741478ef8819713d434740c1a1d6436c1148e4f223a43ac1148e4f03da434c77c981321de034cc3e865d21e2067c1f08001291e4a1205fc2192472434a05eca43016502ae21080aa817755ec00140b3811a004c05680b301760ecc0068021227a0a0c09a80a9000618ec547865c817700840098283026a06c411640b5a91a3d4417440b3804256ea008d367002102c683d8e35045241c2052c08d008a061458e4045811a2d940528b91016229ec1078b7f123e00348b381cd0bf20b0c02286708163029405940ad811a0672052c08d014a2d9418f9587163902960468b9516ca19d4052831f163902960018b3322da2d1470d8a7b015a04bc05294b2815b14cc001808d08562d94599916d168a1c642b9844716fe00bc53d8b9508822c749fd8b5507d64b94056812f0a52480c0bb817d044102b600187190a5a0a0cbc585130b0205f40d08ea7125e3fcc29c8f70814b247c8b387c3109202942c080210a5610ac30486012aea178c0d88f8e814b1f14052852b00421bfc0ee40a58f8621248f9842b0ee901060468d4506462e4200ac015011a31141918b32802b000c0468015008202948b68c18814b0234001800d00822c8c00a80a501621b3c38c834b016a160405685d909f2141405d88910e26547c33d8c412f721b6420540bb811a1b3c37e8827074a02ec61f80bd2d6902b6046800301621b3c38c86fd015a02ec41591fd112e35dca8f8c3f02363102056c003011a1c643878953015a039c0728c81046a5d84171866e815b000c04687192dc2111459180b5274a038cb6084f9017a310416a868f0cfa17ac05640bd8006023408d93c1187e19eca9740b5800602344a98719004256ec2958c3f01223aac0a9814b188206c49e597868083010405240b18b0a164c05f409180061c642ec808b897a09b2020c0030d9e005438c800d00821c242c08021050656ec05883d502ca37e409085dc8083000c04680150e320034020867b0121010600186cf00821c1c05a84472b76022c01084f92df102d6191841280830104001808d0e321c3ca559167051a17e411a8e47094e06c4ace92ad1f610106001871902360c7c1918b2d160e19d49fd96fb008102c6001808d0cf6005438c80918e1e52ac0484015814a02340fe8583001a16340e680b5041e09dc8db883b107a20e4413881922e24b7c33d8015017650dc337866b0cba523c35b86af016204b405f823d09d240ea058c6cf0162455461140bb894e58ac0d840158cf607f42c685832782484400a40b5811a07f40e6858d0d9e160c59181ef023e0a24bcd8c290cf60efc0fc831d173d02b6001865d07aa03848a1915302ce08a474740ab931e000a052c08d00c60c8c593409b84aa5fba047c19302e102361c28002810f04dc7094081a23e15947fb4077818632bc6c5821d16ed018603080771cb60864881407783da08cc72f4061a1fe396411490fa80b70a7ca60405984f260ba02bc0bb20f9011e0e694c080771acc8cd403394ee2d7c5c58b41172a5774596402b82ce0472013d133229208a4740401d80061bcc36c811c801f00840dd84bd0a55000e00795870005006604b809a8007000c101401380424ffa008d1b304d9003e02380190d7e000c006802b001e0044009806301fa06cc44481190cf20232009c1590023004c0b78011003a00cc01380ad078e02f2019c0f3078e) (q (ReplayFast.packedGroup 6 0x197475c919a8027004c01dc04902020424bb380490076059c01d80d50072012408481010992001c0c380d12756471c29686b111ca01740bc870d03a201f412986672a2207840b0806c80fb01740248101000e034401180390a5a239406a810902f21c3427081870d6200c401a89052756471c0698e4120964dac18b802d013a015a02ec0d1009204040038023007214b44728109099201f401d80d5030e4eac8e3803102621c3c0f881ab02c2199c0c18e7701b20a7c6e18ec715c100ee0118031006a035401c8049021204042648905000e061c8e380d300ba00ec29686b101461c3403f8e41209618bc05c950a80ff00e406a91c704a6199c7ba405d804600c401a890501aa03449d580d3027e032c347904b02420174129815500d900ee03f8529004600c401a8039120a034c01d8a5305960374312904a807701fc2948049004600c401a8905000e024c01d80a2812706140688035039604240c381010e1a049427081d90d7652348da8337013a03240c9905880ff012408481010999012603f82cb004600c401a89050092024a06ec0350062008c48282cb0cd9036e0118031006a24142af409b83ca0954726407f8092026c06a80d30d1e061401c846901a200d40f08155054601fc2d78217036a07a45b1409b80921974a81824d004600c401a8ecb0127034c825407f800e14340c3404980920a6c01180390062297c0df8049053601fc082809301e60614c0795e104f901fe024829b004600e40188a5f006a3ae408f800701aa471c03f86bb0a5247840df404981aa00e48e3809b000e034402485290525012604d800701aa0344069803500fe041402484e10e1a0eec1d9819b01fa018401080d9835e068c04c93a5010e3c8c0e681b0809301fc082809b012603cc069818300c203640da8199032609a4024827d2fde38ec11481ed1c5101265248fdf009103660c186b901e600c401a80231d72035406880d3007209f406c8163149206b473b922d0e1a01f485f94bd2ccd0366317980e818b043c0f2822b205d02c605880dd03523fec1158e14816303640d480c4813700c401a80231d72047c00380d501a2034c01c922f0d7652348da8a53238e05540ba937f0306026c26084bd0219026e0e2806117c206d2049c031006a008c75c811f00724efc06a80390126471c18b4093823e04cc3868093025a00c401a80231d72035401c91c72c9a27940d08a4905ce008404e80b081271ae408f81330e1a00c401a80231d72001c06a80d101a600e404991c72c9a191418b8a4926fe06b473740938d7204cc38680d503ae0764082950d238e01fa003c03901aa471c003810b020e040c06a80d3006a00c401181e101261a3c08f813f10aa242c0b281c0812700d40188023023a3ae40ac40078216041c03f80070c1e540a013c027012639d412a8e86812707941159138800f001c32e40878b0e164c02040078216041c03f810301a600e401a80310046047c040852d24ba52348da94f7143e04bc05a81bb0306001c00281b503de3b5405d8b14810314a40e04007800e026c71d4043a5ee19aa005d075045241aa003cbff2fde08a44234005806e00140b28187000a010c02f800b006e00340b380db003a04ac0038069010203cc294802f006602dc0c493fb143a0cfc08881b1245e424c72e82a920cd02060068037000a059c06d801d02d61972021c087000d002e005800d006e00140b380db003a001c0408037025600140b2800d02ce14a401980431c5e401c049822926ce41aa021c0050a5200340e68063006e04ac003816500d2059c1568e1f054e0fdc71f97b51cb9002e01b800d000a059c06d801d0256001c73f800b224214a401982ad20e900ce307937a8017003401b800502ce036c00e800708560202003c037001a00140b3816b014a003401b800502ce059406d801d02b6001c002813b006e01a40b28187006619d40028043006e05940c380db027601a4019842b115a029437e86c10e1e50f44318a65076606d408897ff001640740f9910b0f7a0d840e74043827600545334007806e059c03f865d0c3218b431a80431cce409c8938fad213a078c07a83030d0206e40038212808700dc0b381f70086387c71f8e8503c60c0c34081f92b3e06e20fcc23f04824f5471740438432010c81b90a9229a078c07a83030d02084a043c00d006e00140b380db003a020601b812b02ce01fc09d852b0a9246cc35c80210c6a109c52180e511d62ffc0408219010d07de70382191f81036e0068005006e04c4094803700d2059c09e813500563a0c8a58229043244d4892841b2696592c29480db01ce49dc50e41f396ee018cadc8a70811b11bc99e8084810302048914051811a014202dc08d00b502de0468bd680af023402b4033811a00ca04ec08d0139000e05b800282e702340b940af811a02ba054c08d01510256046809481d3023407441f1811a0a320f5ca19000501b6046806c83d30234bd941e18c76000a0efc08d2981076e22280028237046c00141d3811a155a0e7c08d06c507260f08002838b02341b64017811a005a0e1d5ab00050706001808d03d506fe68b8002837b023445e41bb811a073a0dbc30f000506d604692e483671d6400141b1811a32520d7c08d0ea506b6046970081c3038400141ab8946000a0d1c08d0ed5068677a8002833f) (ReplayFast.packedGroup 6 0xa0c2968227013208dc6fa8080803b0004006802f0036197497a801d0262003c0ef80b7037a01347c680ad003e061c22481652bb60204296401f8cea10ac304884510b6210c8b884f9098612f434c86830d02007c76c8e3120da41cc03784a91012202c39f875126be0c7443e401f8d9e007c03282291dae008c048859320dd008e2c2814d01a21f048028f8307ee078c17e401f9c5614d429d8e3301a237ea00ec00d001e00749b39213033e02da00ec01b001a15248d9862d0a5614cc291813d0085006e006801b0506008429580190022007c00e802500fd0076000852b027a04d40b38069003a00ac09488551439007e000801b050605940c6811f025a493c0a182488037000400d80e1031a050c0b286b1023e032c0c3852b097a0b5200dc00f2572290c13e836b00ad005e141802100fe04bc002400f8002005c2d98069001a07bc012800f029e025ca239167004600d4044816d025e0014707919f0a224bbc475808e801f009400681ef002e16cc0078533025e58c4ad48004801f000400681ef002e16cc034842b088e007c0978005001e1bfc2bf801a804b0034012401f80020a0c2bf86ff088e10ac00b85b300d2006e04e91bd0379005e00d8017076a007c2269166802f000400d85b3002e4ffc0108a43027658bc0348193022200b40af8031001a07bc0568589221900c6909805a805b07546e1401b800216cc00b93ff0042290c09d962f00d2511c00d819302225dec10f816d2322370a00dc001012e4ffc35a80690316006c0188c0a803703ec95397e6802f0c7c00093ff004219dc2bf813b00d2018c056831d002e044c08c86c108ca2eec08a81c301d9004e3868a4904450026273808c800700ecc098012800300340018009000204b40a0865d00fa0722004c0030012006c055865c8013050400d4003823e04fc07880a3025a0006001911d000200b401c8037001100e68d984c6806f447412a8037021256a2004c003005a53ec00090d1032e00dc00491a30046459a016d813004b033400391668007000c00dc025006e006c08e4025800253cc04984470cba43841148e54800704fc00080030c5a065401b81e51cad000e08f80a30e1a04fc0d980010126000c04d80371c1e4ea401284c305de00b41c08e4c805b08a4729853503bd0096000809b006e383c9d480930e1a029426182ef004a08a40758e52804b03ac86f4003800609f2000c025023e06cc09f80a301e21c3400096e3006e383c6ff819527520544879802d014a000c075402dadba5574bde4001804a04fc31690dd00d618bc000811f01461c3407881b30c320bd40168e512dba054405f80f7014a00dc2758e0f2a7212f49d484c3202a439c8798efb03ce1364075803d019d00b688e80b91df63ea482f4025804a43cc06496e51dc60844521807504b100960238025018601740748039005a0144b6e81092dc900b6a47804f005a5e62027d7bd21ea522400d80d301ce144401b4039808e0094061805d0b0a014c02797bd21ea217c06f97450071013e01280c3008e014ca47805d01d200b41749441009e016409b405380ba5b74a22805321ea01668d196e4808f0094061805d30fa016486e806b09be150c7cc804700020bd402896dd21ea126c24c815d006e435480a859501fe079c0a4405d814a16345c64047942e011cb984051adba4c34a224025804a014486e805980b251ca028d0f5004a019c000987d09be035406d80512dba5114145831d00f246649868053012a00dc0f5828101fe0b0c12790b700ba5cdc122405181b643d4012806700020354028861b01d6037406c817303a65f9486440dd8a7a16340fe8b3f01de49d4449845481b743d401280670002035402881250c36187c06d80dd01d7077c2c680b681bb0d2c00085851b9a372c1679247216e391433382c501ca13ac8738153006e337c1ba869702e20cac2ae40dba956019cc3e96dd288a4664986805303d63e54140935504fa241406d4051824a52ac033987d014a02b4b6e944505164664986805300a23e540f5890505024d5406dc2c32d22337a06ad0f5004a019c00080a302420354052828b00a10356051812101aa077c9fd80d9822206bc86440d5824216142a185931f32511c0a34025a1ee00943c0867d291e0f6401cd48f0072028c357866c80731c34a4782230159009687b90f50b0a035409080a30e1a0364236846f004a037c01c84372e9e4e04ba280ac81ab43dc87a80d5004a036627396e4804b11b423780df092610dcb97802481ab0a84151803926250346102819c819704b42ee40c98422265a00dc0c9017e006c07590dc819303240cb81e51c95032686a821b1ca102fe12a822b1ca1024e0498e4d04324342049c1ed0452392a013c03b004e021c0d7407f9c1e4ea428884e502e101f6083812d0282028cad0930d28050176386811103fe052a01dc05d0076079412a8e5a80db08ac156906c80bb397488082292215012605f93a101f100ee72f822b220500c601c803100460cca009c0132206442c13190fe8027004c88081ed21f9004e0cb825521f5001e0248109000e035406880d3006a061c01d82830b5e004c0a3819b02ce017409f80da80bb00e40118031006a0344024803b0506004c06a8109000e061c2d781470336294c0b3802101a6017476581b30abd017601a80310046))) (q (ReplayFast.packedGroup 5 0xa0c299852d097a00b4020802f00350106884910f0aca3fca016c1f52ef5006e0e3881d24d2006c11491051f3e22e47a6401b9cc2380445c8dee802f0034088801b002e032c01a8029005a498c01e8e63222208a48834035819614cc29690971d21006e0c380178012018c6c58caf03fa004c00b80768013003400d8111001200d201cc4e9097a031a01ac01302661ac408f852d0a9200d2004c1110046002429585330d7244c401640098012484c08880370056008414193ff026a12f4116402b9486021c730910f04524412004c111002600240658029005600e401e852d212e3a4a01ec0230a52017c7e38033276204d40079503031202d4990403981c200d6883803504b900ae0888009019600a400985330a560084290809901ae038c01594911e72587c007402da4c60182015c5330026051401880608053004c909808503b5002600185d32d92002414f401b80360444001800d004b1524017803a8037061c0fe818702ae0444b8280250052006c015817d02fe0604020859300f6443c810910d11221efc091840500964b9c6e9402b9fe63fd49f585930a6e14e43e991f7198d006e0c3801302ee511c00d829f025e494c299852d02f25dec24580e5238d00a60c38147050605dc097801a804b290c2c280bd0d9e1f0444887bf00e2101200dcdc3015d004e006801f0e1a00b400d800f2b9e009401485f30056004c8a7964c804b0094386800f2b9e00b408e8001223a01ca015c70d003e003cae7802d003600a42f980130c950096386801f001e573c016812d006e065495c91672dc2009400984e10a22130c2758649010500a601680c12ae25e240db4017828a0cb41e580030236005c2ee85e102f6161401b94b311c204bc0144017802e0c8c5bb401787961b44360802503de005c6e385890cea049c5bc40018056000201bd7f9000100d60ad80008063059c000402f82d20002016c1310001008e0958000803704a4000400b82ca0002001c00100d20004011801b01e203cc0988165001e0094296853327f61c3c0c481c1032210ac17282e32a160a1c31a8111000606d4024819904d60dbc3cf82af00160794036401b8002059429984c30035008e08f8133001e1c34ae780232eee0e32011c01f023e04cc00780130002059400696ca803f01a4000401d9efe009a00dc1c10a5900562c081a50dfe4f3433a804503ba029c9a980a91669003e000800f003604c400a852b2c5e14cc010852102ca04f405b85dd01320a5406b9321217e1ae4387813905960eba00ac01b25ea540c000800d003604c400780690cba0074050818f06d601347c6809f151205ec00a94b3025e) (q (ReplayFast.packedGroup 4 0x47c2a486b10a5600242d981110072001c0d781e9039a44ea003c35b2221001600485b30222005400280071486370c008803702da383c7524011802a00242d980050222001c521803d1b85001e00485b3022200841418011006200ec01c808a800b005401180090b6606bc0e680070042006414180111f8e04bc0188033036a04ec09a8f39045a068c91784c1002e00e476f80050162031200bc00911e616340594007801206bc00a85b31486161c00b801b302603340038054803700240d781cd0b0e16cc5218015207e005c7b58023022205b4a238ea5200203940d3801d03aa068a00bc009035e073401180310a523a1c01981b5055a41e200ac023001216cc088852b0a661ae40108031148600540d781cd0b0e3a1c894821b046645248989138802b370c89880608013004c00481b1002e061c0658585009200d4097801b036a00f4295804d0a2600840d185812062009408d800f0332005401f8116804b00240d88017030e006c009800d006a00f42958021013204f406b89eb009a02ec09c85ef0cb9006e00481b1002e061c00680cb0052004c09986b1023e07a4819804d2762068c76f8f1503523ff200bc00d001206c400b800b01c1005e0058003001e304c32e400982220024006801700065b242a4801b0006009200dd1a10016) (ReplayFast.packedGroup 2 0x1e05bc00f80050002000c10580090b660444017800b0506290c0068549004e00ac27c806301860f0465b8cfd290a0292002c0090b6600040d78003001a07a40e6800b0a920a0c5218087227100060068013000a04cc358811f0a5a000400980050266)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41101 : (runProg 6 (evenMask 217) (s41101,get4 s41101 0) p41101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h52 h56 h64 h76 h84 h90 h102 h106 h107 h108 h110 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R Z7392 u108 108),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z4495,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1642,Z5290,Z1642,Z1642⟩,⟨(R Z2581 u52 52),Z6755,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R Z166 u12 12),Z3874,(R Z7588 u28 28),(R Z166 u12 12)⟩,⟨(R (R Z914 u84 84) u90 90),Z4923,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,(R Z5422 u107 107),Z1831,Z1831⟩,⟨(R u56 Z2833 56),Z6875,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4143 u84 84),Z7777,(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R Z5046 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2052 u38 38),Z5560,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7002,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z618,Z4315,Z618,Z618⟩,⟨Z1427,(R Z5165 u84 84),Z1427,Z1427⟩,⟨(R u62 Z2358 62),(R Z5794 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3454,Z7202,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3729,Z7458,(R u65 Z21 65)⟩,⟨Z787,(R (R Z4619 u107 107) u127 127),Z787,Z787⟩,⟨(R u65 Z1695 65),(R Z5321 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),(R Z6789 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z269 u38 38),Z3915,Z7613,(R Z269 u38 38)⟩,⟨(R Z967 u84 84),(R Z4950 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1868 u108 108),Z5446,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2940 57),Z6893,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4191 u90 90),(R Z7808 u108 108),(R u65 Z422 65)⟩,⟨(R u56 (R u24 Z1198 24) 56),(R (R Z5074 u84 84) u90 90),(R u56 (R u24 Z1198 24) 56),(R u56 (R u24 Z1198 24) 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5591,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3317,Z7028,Z3317,Z3317⟩⟩,⟨⟨Z650,Z4371,Z650,Z650⟩,⟨Z1485,(R Z5196 u90 90),Z1485,Z1485⟩,⟨Z2427,Z5826,Z2427,Z2427⟩,⟨Z3517,Z7260,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R (R Z7484 u52 52) u108 108),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z4654,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1750 102),(R Z5347 u90 90),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2658,(R Z6814 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z308 7),Z4063,(R Z7733 u28 28),(R u7 Z308 7)⟩,⟨Z1054,(R Z4978 u127 127),Z1054,Z1054⟩,⟨(R u102 Z1957 102),(R Z5487 u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6926,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z493,Z4248,Z7831,Z493⟩,⟨Z1296,(R Z5096 u84 84),Z1296,Z1296⟩,⟨Z2204,Z5632,Z2204,Z2204⟩,⟨Z3355,(R Z7097 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z678 u30 30),Z4424,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1554,(R Z5221 u127 127),Z1554,Z1554⟩,⟨Z2467,(R Z6013 u108 108),Z2467,Z2467⟩,⟨Z3566,(R Z7283 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R Z7528 u28 28),(R u65 Z71 65)⟩,⟨Z866,(R Z4731 u127 127),Z866,Z866⟩,⟨Z1791,(R Z5390 u90 90),Z1791,Z1791⟩,⟨(R (R Z2717 u84 84) u120 120),Z6853,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4118 u127 127),(R (R Z7752 u28 28) u52 52),(R u71 Z329 71)⟩,⟨Z1108,(R Z5022 u107 107),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z5519,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z6961 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z580 76),(R Z4284 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1375,(R Z5122 u84 84),Z1375,Z1375⟩,⟨Z2302,Z5681,Z2302,Z2302⟩,⟨Z3413,Z7158,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z707 7),Z4462,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1584,(R Z5249 u107 107),Z1584,Z1584⟩,⟨(R (R Z2506 u108 108) u110 110),Z6725,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3613,(R Z7333 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3665,Z7408,(R u1 Z7 1)⟩,⟨Z754,(R Z4510 u127 127),Z754,Z754⟩,⟨(R Z1656 u88 88),Z5296,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2586 u52 52),(R Z6760 u108 108),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R Z190 u84 84),Z3878,(R Z7592 u28 28),(R Z190 u84 84)⟩,⟨Z924,Z4931,Z924,Z924⟩,⟨Z1845,Z5426,Z1845,Z1845⟩,⟨(R Z2851 u53 53),(R (R Z6879 u52 52) u108 108),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4159 u84 84),(R Z7783 u108 108),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R Z5058 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2067 102),Z5566,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u62 Z3191 62),(R Z7012 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z626,Z4324,Z626,Z626⟩,⟨Z1447,(R (R Z5171 u84 84) u127 127),Z1447,Z1447⟩,⟨Z2404,(R Z5800 u107 107),Z2404,Z2404⟩,⟨Z3470,(R Z7213 u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R Z7464 u108 108),(R u65 Z25 65)⟩,⟨Z794,Z4624,Z794,Z794⟩,⟨(R u65 Z1703 65),(R Z5327 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,Z6798,Z2643,Z2643⟩⟩,⟨⟨Z285,Z3947,(R Z7623 u108 108),Z285⟩,⟨Z973,Z4954,Z973,Z973⟩,⟨(R (R Z1894 u38 38) u53 53),Z5452,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z2946 57),(R Z6897 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4203,(R Z7812 u108 108),(R u65 Z430 65)⟩,⟨(R u24 Z1203 24),(R (R Z5080 u84 84) u90 90),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 Z2171 106),(R Z5597 u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3322,Z7035,Z3322,Z3322⟩⟩,⟨⟨Z654,Z4390,Z654,Z654⟩,⟨(R Z1496 u125 125),(R Z5202 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2449 u107 107),(R Z5837 u127 127),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3524,Z7264,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,Z7494,(R u1 Z42 1)⟩,⟨(R u1 Z827 1),(R Z4670 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5355 u90 90),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2662,(R Z6839 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z316 7),Z4075,(R (R Z7737 u28 28) u108 108),(R u7 Z316 7)⟩,⟨(R u117 Z1064 117),Z4984,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5494,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u57 Z3021 57),Z6941,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4255 u90 90),(R Z7843 u108 108),(R Z517 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5103 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2215,Z5641,Z2215,Z2215⟩,⟨Z3373,Z7112,Z3373,Z3373⟩⟩,⟨⟨Z684,Z4438,Z684,Z684⟩,⟨Z1559,Z5228,Z1559,Z1559⟩,⟨(R Z2477 u64 64),(R Z6395 u52 52),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3574,(R (R Z7288 u52 52) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,Z7536,(R u7 (R u1 Z100 1) 7)⟩,⟨Z877,(R Z4906 u84 84),Z877,Z877⟩,⟨Z1814,(R (R Z5396 u90 90) u127 127),Z1814,Z1814⟩,⟨(R u117 Z2764 117),(R Z6859 u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4124 u84 84),(R (R Z7757 u28 28) u52 52),(R u71 Z333 71)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5028 u107 107) u127 127),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u71 Z2012 71),Z5525,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6968,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4288 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1379,(R Z5130 u84 84),Z1379,Z1379⟩,⟨Z2318,Z5687,Z2318,Z2318⟩,⟨Z3424,Z7166,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z716 7),(R Z4477 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1600,Z5253,Z1600,Z1600⟩,⟨(R u121 Z2535 121),Z6731,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z7340,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R Z7419 u108 108),(R u1 Z13 1)⟩,⟨Z778,(R Z4594 u107 107),Z778,Z778⟩,⟨(R u1 Z1663 1),(R Z5302 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6772,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R Z7596 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z940,(R Z4938 u90 90),Z940,Z940⟩,⟨Z1851,(R Z5434 u107 107),Z1851,Z1851⟩,⟨(R u56 Z2881 56),Z6884,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4168 u84 84),(R (R Z7792 u52 52) u108 108),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R (R Z5064 u84 84) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),Z5572,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3231,(R Z7018 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z632,Z4343,Z632,Z632⟩,⟨(R Z1471 u30 30),(R (R Z5177 u84 84) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2412,(R (R Z5806 u107 107) u127 127),Z2412,Z2412⟩,⟨Z3489,Z7224,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,Z7471,(R u65 Z29 65)⟩,⟨Z798,Z4642,Z798,Z798⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5335 u90 90),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2647,(R Z6802 u108 108),Z2647,Z2647⟩⟩,⟨⟨Z290,(R Z4049 u84 84),(R Z7630 u52 52),Z290⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5475 u107 107),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u121 Z2956 121),Z6908,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z446,Z4223,(R Z7823 u108 108),Z446⟩,⟨(R u57 Z1245 57),(R (R Z5086 u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5620 u107 107),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3328,Z7050,Z3328,Z3328⟩⟩,⟨⟨Z661,Z4399,Z661,Z661⟩,⟨(R u126 Z1530 126),Z5208,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2453 u107 107) u127 127),Z5845,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3531,Z7269,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,Z7505,(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R Z4691 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,(R Z5361 u90 90),Z1767,Z1767⟩,⟨Z2694,(R (R Z6844 u28 28) u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z320 71),Z4092,(R Z7741 u28 28),(R u71 Z320 71)⟩,⟨(R u24 Z1077 24),(R Z4990 u127 127),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u7 Z1981 7),(R Z5502 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),Z6947,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4263 u90 90),(R (R Z7849 u52 52) u108 108),(R u76 Z525 76)⟩,⟨Z1361,(R Z5109 u84 84),Z1361,Z1361⟩,⟨Z2259,(R Z5652 u127 127),Z2259,Z2259⟩,⟨Z3380,Z7145,Z3380,Z3380⟩⟩,⟨⟨Z692,Z4443,Z692,Z692⟩,⟨Z1566,Z5235,Z1566,Z1566⟩,⟨Z2488,Z6713,Z2488,Z2488⟩,⟨Z3591,Z7295,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R Z7550 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z884,(R (R Z4912 u84 84) u107 107),Z884,Z884⟩,⟨Z1818,(R (R Z5402 u90 90) u127 127),Z1818,Z1818⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6864,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4131 u84 84),(R Z7762 u28 28),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1129,Z5034,Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z5531 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3115,Z6976,Z3115,Z3115⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4295 u90 90),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1386,(R Z5136 u84 84),Z1386,Z1386⟩,⟨Z2334,Z5693,Z2334,Z2334⟩,⟨Z3430,Z7179,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z723 7),Z4482,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1604 u127 127),(R Z5278 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6741,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3635,(R (R Z7360 u28 28) u52 52),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R (R Z7451 u28 28) u52 52),(R u1 Z17 1)⟩,⟨Z782,(R Z4603 u107 107),Z782,Z782⟩,⟨(R u1 Z1675 1),(R Z5314 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,Z6779,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3886,(R Z7603 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z956,(R Z4944 u90 90),Z956,Z956⟩,⟨Z1860,Z5438,Z1860,Z1860⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6888,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4182 u84 84),Z7798,(R u1 Z402 1)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z5068 u84 84),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R u57 Z2099 57),(R Z5580 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3302 126),(R Z7023 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z644,Z4362,Z644,Z644⟩,⟨Z1476,(R (R Z5192 u84 84) u127 127),Z1476,Z1476⟩,⟨Z2418,Z5817,Z2418,Z2418⟩,⟨Z3503,(R (R Z7253 u28 28) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,Z7480,(R u65 Z33 65)⟩,⟨(R u76 Z803 76),(R Z4647 u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z5343 u90 90) u107 107),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2652,(R Z6808 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z294,(R Z4058 u90 90),(R Z7649 u28 28),Z294⟩,⟨(R Z1049 u53 53),Z4971,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1911 117),Z5481,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2963 121),(R Z6913 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4231,(R Z7827 u108 108),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),(R Z5090 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z5626,Z2196,Z2196⟩,⟨Z3341,Z7075,Z3341,Z3341⟩⟩,⟨⟨Z674,Z4415,Z674,Z674⟩,⟨(R u126 Z1542 126),Z5214,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2458,(R Z5856 u127 127),Z2458,Z2458⟩,⟨Z3548,(R Z7274 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R Z7522 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R Z4706 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R (R Z5384 u90 90) u107 107),Z1787,Z1787⟩,⟨(R Z2713 u120 120),Z6848,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4103,(R (R Z7746 u28 28) u52 52),(R u71 Z325 71)⟩,⟨(R u24 Z1088 24),Z4997,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u7 Z1990 7),Z5513,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z6955 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4278 u90 90) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1370,(R (R Z5118 u84 84) u107 107),Z1370,Z1370⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z5675 u107 107),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3386,Z7153,Z3386,Z3386⟩⟩,⟨⟨(R Z702 u110 110),Z4448,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1579,Z5241,Z1579,Z1579⟩,⟨(R (R Z2501 u108 108) u110 110),Z6718,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3596,Z7317,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3864,(R Z7561 u108 108),(R Z162 u12 12)⟩,⟨Z909,(R Z4919 u84 84),Z909,Z909⟩,⟨Z1823,(R (R Z5411 u90 90) u127 127),Z1823,Z1823⟩,⟨(R u62 Z2790 62),Z6869,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4139 u84 84),(R (R Z7766 u28 28) u52 52),(R u7 Z341 7)⟩,⟨(R u24 (R u7 Z1139 7) 24),Z5040,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2030,(R Z5554 u107 107),Z2030,Z2030⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6996 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z602,(R Z4308 u90 90),Z602,Z602⟩,⟨Z1391,(R (R Z5159 u84 84) u107 107),Z1391,Z1391⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5701 u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3446,Z7195,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),Z4490,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5284 u107 107) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6749,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3644,Z7378,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,Z7396,(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z4496,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1644,(R Z5291 u127 127),Z1644,Z1644⟩,⟨(R Z2582 u52 52),Z6756,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u76 Z178 76),Z3875,(R Z7589 u28 28),(R u76 Z178 76)⟩,⟨(R Z915 u90 90),Z4924,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1833,Z5423,Z1833,Z1833⟩,⟨(R u56 Z2834 56),(R Z6876 u52 52),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4144 u84 84),(R Z7778 u108 108),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z5049,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2057 102),Z5561,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u62 Z3181 62),Z7003,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z620,Z4318,Z620,Z620⟩,⟨(R u76 Z1430 76),(R Z5166 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2364 62),(R (R Z5795 u107 107) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3456,Z7208,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3732,(R Z7459 u52 52),(R u65 Z22 65)⟩,⟨Z788,(R (R Z4620 u107 107) u127 127),Z788,Z788⟩,⟨(R u65 Z1698 65),(R Z5322 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),(R Z6791 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z270 u38 38),Z3919,(R Z7614 u108 108),(R Z270 u38 38)⟩,⟨(R Z968 u84 84),(R (R Z4951 u90 90) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1869 u108 108),Z5447,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2941 57),Z6894,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4195,Z7809,(R u65 Z424 65)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R (R Z5075 u84 84) u90 90),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5592,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3318,(R Z7031 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z651,Z4375,Z651,Z651⟩,⟨Z1487,(R (R Z5199 u90 90) u107 107),Z1487,Z1487⟩,⟨Z2429,(R Z5827 u127 127),Z2429,Z2429⟩,⟨Z3519,(R Z7261 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R Z7485 u108 108),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4655,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1751 102),(R Z5350 u90 90),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2659,Z6815,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z309 7),Z4066,(R Z7734 u28 28),(R u7 Z309 7)⟩,⟨(R u117 Z1056 117),Z4979,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1963 102),Z5488,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3018,Z6929,Z3018,Z3018⟩⟩,⟨⟨Z512,(R Z4250 u127 127),(R Z7832 u52 52),Z512⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5100 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2207,Z5636,Z2207,Z2207⟩,⟨Z3357,Z7100,Z3357,Z3357⟩⟩,⟨⟨Z679,(R Z4434 u107 107),Z679,Z679⟩,⟨Z1555,Z5222,Z1555,Z1555⟩,⟨Z2469,(R Z6015 u108 108),Z2469,Z2469⟩,⟨Z3568,Z7284,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z88,Z3833,(R (R Z7529 u28 28) u52 52),Z88⟩,⟨Z869,(R Z4732 u127 127),Z869,Z869⟩,⟨Z1792,(R Z5391 u90 90),Z1792,Z1792⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6854 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4119 u127 127),(R Z7753 u28 28),(R u71 Z330 71)⟩,⟨Z1110,(R Z5023 u107 107),Z1110,Z1110⟩,⟨(R u7 Z1997 7),(R Z5520 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6964,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4285 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1376,(R Z5125 u84 84),Z1376,Z1376⟩,⟨Z2306,Z5682,Z2306,Z2306⟩,⟨Z3415,(R Z7163 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z710 7),Z4463,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1585,Z5250,Z1585,Z1585⟩,⟨Z2507,Z6726,Z2507,Z2507⟩,⟨Z3614,Z7337,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R Z7413 u28 28),(R u1 Z9 1)⟩,⟨Z758,(R Z4512 u127 127),Z758,Z758⟩,⟨(R Z1657 u88 88),(R Z5297 u127 127),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2590,Z6761,Z2590,Z2590⟩⟩,⟨⟨Z194,Z3879,(R (R Z7593 u28 28) u108 108),Z194⟩,⟨Z926,Z4935,Z926,Z926⟩,⟨Z1847,Z5429,Z1847,Z1847⟩,⟨(R u117 Z2863 117),(R Z6880 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4162 u84 84),(R Z7787 u108 108),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R Z5059 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2069 102),Z5567,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7015,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z628,(R Z4334 u107 107),Z628,Z628⟩,⟨Z1461,(R Z5172 u84 84),Z1461,Z1461⟩,⟨Z2406,(R (R Z5801 u107 107) u127 127),Z2406,Z2406⟩,⟨Z3471,(R Z7217 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,Z7465,(R u65 Z26 65)⟩,⟨(R u76 Z795 76),Z4627,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1712,(R Z5328 u90 90),Z1712,Z1712⟩,⟨Z2644,Z6799,Z2644,Z2644⟩⟩,⟨⟨Z287,Z3955,(R Z7627 u108 108),Z287⟩,⟨(R u24 Z976 24),Z4958,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z5453 u127 127),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u57 Z2947 57),Z6898,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4218 u107 107),(R (R Z7813 u52 52) u108 108),(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5081 u84 84) u90 90),Z1235,Z1235⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5617 u107 107),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3324,Z7046,Z3324,Z3324⟩⟩,⟨⟨Z656,Z4391,Z656,Z656⟩,⟨(R Z1497 u125 125),(R Z5203 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2450 u107 107) u127 127),Z5838,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3525,Z7265,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,(R Z7497 u108 108),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),(R Z4671 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1757 102),(R Z5356 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2663,(R Z6840 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z317 7),(R Z4086 u107 107),(R Z7738 u28 28),(R u7 Z317 7)⟩,⟨(R u117 Z1067 117),Z4985,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5497,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z3022 57),(R Z6942 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4258 u90 90),(R (R Z7844 u52 52) u108 108),(R Z518 u12 12)⟩,⟨Z1341,(R (R Z5106 u84 84) u107 107),Z1341,Z1341⟩,⟨Z2247,(R Z5642 u127 127),Z2247,Z2247⟩,⟨Z3375,(R (R Z7135 u28 28) u52 52),Z3375,Z3375⟩⟩,⟨⟨Z686,Z4439,Z686,Z686⟩,⟨Z1560,Z5229,Z1560,Z1560⟩,⟨(R Z2478 u64 64),(R (R Z6553 u28 28) u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3575,(R Z7289 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,Z7547,(R u7 (R u1 Z101 1) 7)⟩,⟨Z879,(R Z4907 u84 84),Z879,Z879⟩,⟨(R Z1815 u107 107),(R Z5397 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6860,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z334,(R (R Z4126 u84 84) u90 90),(R (R Z7759 u28 28) u108 108),Z334⟩,⟨(R (R Z1126 u88 88) u118 118),Z5029,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u71 Z2013 71),Z5526,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3102,(R Z6972 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z593 76),(R Z4291 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1381,(R Z5131 u84 84),Z1381,Z1381⟩,⟨Z2319,Z5688,Z2319,Z2319⟩,⟨Z3425,(R Z7167 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),(R Z4478 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1601 u127 127),Z5256,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6733,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,(R Z7356 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R Z7424 u28 28),(R u1 Z14 1)⟩,⟨(R Z779 u12 12),(R Z4595 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1666 1),Z5305,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6774,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,Z7600,(R u7 (R u1 Z207 1) 7)⟩,⟨Z942,(R Z4939 u90 90),Z942,Z942⟩,⟨Z1854,Z5435,Z1854,Z1854⟩,⟨(R u56 (R u24 Z2882 24) 56),Z6885,(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4170 u84 84),(R Z7793 u108 108),(R u1 Z392 1)⟩,⟨(R u24 Z1183 24),(R Z5065 u84 84),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2083,Z5575,Z2083,Z2083⟩,⟨(R Z3232 u64 64),Z7019,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z635,Z4346,Z635,Z635⟩,⟨(R Z1472 u30 30),(R Z5181 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2413,(R Z5809 u107 107),Z2413,Z2413⟩,⟨Z3498,(R Z7248 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R Z7472 u52 52),(R u65 Z30 65)⟩,⟨Z799,Z4643,Z799,Z799⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5338 u90 90),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2648,Z6803,Z2648,Z2648⟩⟩,⟨⟨(R u102 Z291 102),(R Z4050 u84 84),(R Z7646 u28 28),(R u102 Z291 102)⟩,⟨Z1044,(R Z4965 u127 127),Z1044,Z1044⟩,⟨(R u102 Z1902 102),(R Z5476 u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2957 121),Z6910,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4224,Z7824,(R (R Z462 u12 12) u42 42)⟩,⟨(R u57 Z1248 57),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5623 u107 107),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3333,Z7059,Z3333,Z3333⟩⟩,⟨⟨Z663,Z4402,Z663,Z663⟩,⟨(R u126 Z1535 126),Z5209,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,(R Z5846 u127 127),Z2454,Z2454⟩,⟨Z3534,Z7271,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,Z7506,(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4702,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,(R (R Z5362 u90 90) u127 127),Z1770,Z1770⟩,⟨Z2695,(R Z6845 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z321 71),Z4095,(R Z7743 u28 28),(R u71 Z321 71)⟩,⟨(R u24 Z1079 24),Z4994,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u7 Z1984 7),(R Z5508 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R Z6949 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z531,(R Z4264 u90 90),(R (R Z7851 u52 52) u108 108),Z531⟩,⟨(R Z1363 u28 28),(R Z5113 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5672 u107 107),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3382,Z7147,Z3382,Z3382⟩⟩,⟨⟨Z695,Z4445,Z695,Z695⟩,⟨Z1568,(R Z5238 u107 107),Z1568,Z1568⟩,⟨Z2489,Z6714,Z2489,Z2489⟩,⟨Z3593,Z7298,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R Z7553 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z885,(R Z4913 u84 84),Z885,Z885⟩,⟨Z1819,(R Z5406 u90 90),Z1819,Z1819⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6865 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4134 u84 84),(R (R Z7763 u28 28) u108 108),(R u7 Z338 7)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5035 u127 127),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u71 Z2021 71),(R Z5551 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6978 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4305 u90 90),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1388,(R (R Z5137 u84 84) u127 127),Z1388,Z1388⟩,⟨Z2336,Z5696,Z2336,Z2336⟩,⟨Z3441,Z7183,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z725 7),Z4483,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u127 127),(R Z5279 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2547 121),Z6743,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3637,(R Z7366 u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,Z7454,(R u1 Z18 1)⟩,⟨(R Z783 u12 12),(R Z4604 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5315 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,Z6780,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3899,Z7605,(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,(R Z4945 u90 90),Z958,Z958⟩,⟨Z1863,Z5441,Z1863,Z1863⟩,⟨(R u57 Z2937 57),Z6889,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4183 u84 84),(R Z7799 u108 108),(R u65 Z415 65)⟩,⟨(R u24 Z1193 24),(R Z5071 u84 84),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u57 Z2100 57),(R Z5586 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3303 126),Z7024,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z646,Z4363,Z646,Z646⟩,⟨Z1479,(R Z5193 u90 90),Z1479,Z1479⟩,⟨Z2420,Z5818,Z2420,Z2420⟩,⟨Z3505,(R Z7254 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R Z7481 u52 52),(R u65 Z34 65)⟩,⟨Z804,(R Z4648 u127 127),Z804,Z804⟩,⟨(R u102 Z1744 102),(R Z5344 u90 90),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2655,Z6810,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),(R Z4059 u90 90),(R (R Z7650 u28 28) u52 52),(R u7 Z304 7)⟩,⟨Z1050,Z4972,Z1050,Z1050⟩,⟨(R u117 Z1914 117),Z5482,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6916,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4234,(R (R Z7828 u52 52) u108 108),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u121 Z1279 121),(R (R Z5093 u84 84) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z5627,Z2198,Z2198⟩,⟨Z3351,Z7077,Z3351,Z3351⟩⟩,⟨⟨(R Z675 u30 30),(R Z4418 u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u126 Z1546 126),Z5215,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,(R Z5862 u127 127),Z2459,Z2459⟩,⟨Z3550,Z7275,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R Z7524 u28 28),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R Z4707 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R (R Z5385 u90 90) u107 107),Z1788,Z1788⟩,⟨(R (R Z2714 u84 84) u120 120),Z6849,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4113,(R Z7749 u28 28),(R u71 Z326 71)⟩,⟨(R u24 Z1089 24),Z5000,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u7 Z1992 7),Z5514,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z6956,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4279 u90 90) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1372,(R Z5119 u84 84),Z1372,Z1372⟩,⟨Z2295,(R Z5678 u107 107),Z2295,Z2295⟩,⟨Z3388,(R Z7154 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z703 u110 110),Z4450,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1580,Z5242,Z1580,Z1580⟩,⟨(R (R Z2502 u108 108) u110 110),Z6719,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3609,Z7320,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3866,(R (R Z7562 u52 52) u108 108),(R Z163 u12 12)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4920 u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,(R (R Z5417 u90 90) u127 127),Z1825,Z1825⟩,⟨Z2825,(R Z6870 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4140 u84 84),Z7769,(R u24 (R u7 Z342 7) 24)⟩,⟨(R u7 Z1141 7),(R Z5041 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2036 56),(R Z5557 u107 107),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z6997 u28 28) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z605,(R (R Z4310 u90 90) u127 127),Z605,Z605⟩,⟨Z1392,(R (R Z5160 u84 84) u107 107),Z1392,Z1392⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5707 u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3447,Z7197,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z740 71),Z4491,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1633,Z5285,Z1633,Z1633⟩,⟨Z2560,Z6750,Z2560,Z2560⟩,⟨Z3645,(R Z7379 u108 108),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z7404,(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4506,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1653 u88 88),Z5292,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2584 u52 52),Z6757,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u76 Z182 76),Z3876,(R Z7590 u28 28),(R u76 Z182 76)⟩,⟨(R (R Z916 u84 84) u90 90),Z4925,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1836,Z5424,Z1836,Z1836⟩,⟨Z2842,Z6877,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4154 u84 84) u107 107),Z7779,(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R Z5056 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z2058 102),Z5564,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u62 Z3182 62),Z7006,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z621,Z4319,Z621,Z621⟩,⟨(R u76 Z1439 76),(R Z5167 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2401,(R Z5796 u107 107),Z2401,Z2401⟩,⟨Z3458,(R Z7211 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3733,Z7461,(R u65 Z23 65)⟩,⟨(R u76 Z790 76),Z4621,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1700 65),(R Z5325 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,Z6794,Z2640,Z2640⟩⟩,⟨⟨(R Z271 u38 38),Z3923,Z7615,(R Z271 u38 38)⟩,⟨Z969,Z4952,Z969,Z969⟩,⟨(R Z1870 u108 108),Z5448,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2942 57),Z6895,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4199,(R Z7810 u52 52),(R u65 Z427 65)⟩,⟨(R u56 (R u24 Z1201 24) 56),(R (R Z5076 u84 84) u90 90),(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨(R u121 Z2126 121),Z5593,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R (R Z7032 u52 52) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z652,(R Z4386 u107 107),Z652,Z652⟩,⟨Z1490,(R Z5200 u90 90),Z1490,Z1490⟩,⟨Z2431,Z5830,Z2431,Z2431⟩,⟨Z3521,Z7262,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R Z7488 u52 52),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4666,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1752 106),(R (R Z5351 u90 90) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2660,(R Z6816 u52 52),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z314 7),Z4067,(R Z7735 u28 28),(R u7 Z314 7)⟩,⟨(R u117 Z1058 117),(R Z4982 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5492,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u57 Z3019 57),Z6931,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4251 u127 127),(R Z7837 u108 108),(R Z514 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5101 u84 84) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2210,(R Z5637 u127 127),Z2210,Z2210⟩,⟨Z3359,Z7102,Z3359,Z3359⟩⟩,⟨⟨Z680,(R Z4435 u107 107),Z680,Z680⟩,⟨Z1556,Z5223,Z1556,Z1556⟩,⟨Z2472,Z6029,Z2472,Z2472⟩,⟨Z3570,Z7286,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,Z7532,(R u7 (R u1 Z89 1) 7)⟩,⟨Z873,(R Z4904 u84 84),Z873,Z873⟩,⟨Z1794,(R Z5392 u90 90),Z1794,Z1794⟩,⟨(R u117 Z2758 117),Z6856,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4122 u84 84),(R Z7754 u28 28),(R u71 Z331 71)⟩,⟨Z1119,(R Z5024 u107 107),Z1119,Z1119⟩,⟨(R u71 Z2007 71),(R Z5523 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6965,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4286 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1377,(R (R Z5126 u84 84) u127 127),Z1377,Z1377⟩,⟨Z2310,Z5685,Z2310,Z2310⟩,⟨Z3417,Z7164,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z713 7),(R Z4466 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1590,Z5251,Z1590,Z1590⟩,⟨(R u57 Z2509 57),(R Z6727 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z7338,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3689,Z7416,(R u1 Z11 1)⟩,⟨Z761,(R Z4590 u107 107),Z761,Z761⟩,⟨(R Z1658 u88 88),Z5298,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2596,(R Z6762 u52 52),Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R Z7594 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,(R Z4936 u127 127),Z935,Z935⟩,⟨Z1848,(R Z5430 u127 127),Z1848,Z1848⟩,⟨(R u117 Z2864 117),(R Z6881 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4166 u84 84),Z7788,(R Z386 u88 88)⟩,⟨(R u71 Z1172 71),(R Z5060 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z2071 102),Z5570,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3203 126),Z7016,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z629,(R Z4335 u107 107),Z629,Z629⟩,⟨(R Z1469 u30 30),(R Z5173 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2407,(R Z5802 u107 107),Z2407,Z2407⟩,⟨Z3472,Z7220,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,Z7469,(R u65 Z27 65)⟩,⟨(R u76 Z796 76),Z4628,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1715,(R Z5332 u90 90),Z1715,Z1715⟩,⟨Z2645,Z6800,Z2645,Z2645⟩⟩,⟨⟨(R u102 Z288 102),Z3967,(R (R Z7628 u52 52) u108 108),(R u102 Z288 102)⟩,⟨(R u24 Z982 24),Z4959,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1897 u53 53),(R Z5473 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2948 57),(R Z6899 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z436,(R Z4219 u107 107),Z7818,Z436⟩,⟨(R u57 Z1239 57),(R (R Z5082 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5618 u107 107),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3325,Z7048,Z3325,Z3325⟩⟩,⟨⟨Z657,Z4392,Z657,Z657⟩,⟨(R Z1498 u125 125),(R Z5206 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2451 u127 127),Z5841,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3528,Z7267,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R Z7502 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z843 65),Z4675,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1758 106),(R Z5357 u90 90),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2664,(R Z6841 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z318 71),(R Z4087 u107 107),(R (R Z7739 u28 28) u52 52),(R u71 Z318 71)⟩,⟨Z1070,Z4986,Z1070,Z1070⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z5498 u127 127),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u57 Z3029 57),Z6943,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z519,(R Z4259 u90 90),(R Z7845 u108 108),Z519⟩,⟨Z1355,(R Z5107 u84 84),Z1355,Z1355⟩,⟨Z2248,Z5645,Z2248,Z2248⟩,⟨Z3376,Z7138,Z3376,Z3376⟩⟩,⟨⟨Z689,Z4440,Z689,Z689⟩,⟨Z1562,Z5233,Z1562,Z1562⟩,⟨(R Z2479 u64 64),(R (R Z6555 u28 28) u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3579,(R Z7290 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R Z7548 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z881,(R Z4908 u84 84),Z881,Z881⟩,⟨(R Z1816 u107 107),(R Z5398 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6861 u52 52),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4127 u84 84) u90 90),(R Z7760 u28 28),(R u7 Z335 7)⟩,⟨(R Z1127 u118 118),Z5030,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2016 71),Z5527,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3104,Z6973,Z3104,Z3104⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4292 u90 90),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1384,(R Z5132 u84 84),Z1384,Z1384⟩,⟨Z2320,Z5691,Z2320,Z2320⟩,⟨Z3427,(R (R Z7168 u52 52) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),(R Z4479 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1602 u127 127),(R Z5257 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2541 121),(R Z6738 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z7357 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R (R Z7449 u28 28) u108 108),(R u1 Z15 1)⟩,⟨(R Z780 u12 12),(R Z4599 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5312 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6775 u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3884,(R Z7601 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z943,(R Z4940 u90 90),Z943,Z943⟩,⟨Z1856,Z5436,Z1856,Z1856⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6886,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4171 u84 84),(R Z7794 u52 52),(R u1 Z396 1)⟩,⟨(R u56 (R u24 Z1186 24) 56),(R Z5066 u84 84),(R u56 (R u24 Z1186 24) 56),(R u56 (R u24 Z1186 24) 56)⟩,⟨(R u57 Z2095 57),(R Z5576 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3233 u64 64),(R Z7020 u52 52),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z638,Z4347,Z638,Z638⟩,⟨Z1473,(R (R Z5182 u84 84) u127 127),Z1473,Z1473⟩,⟨Z2415,(R (R Z5810 u107 107) u127 127),Z2415,Z2415⟩,⟨Z3500,(R Z7250 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7473,(R u65 Z31 65)⟩,⟨Z800,Z4644,Z800,Z800⟩,⟨(R Z1735 u38 38),(R (R Z5339 u90 90) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2649,(R Z6804 u52 52),Z2649,Z2649⟩⟩,⟨⟨(R u102 Z292 102),Z4054,(R Z7647 u28 28),(R u102 Z292 102)⟩,⟨(R Z1046 u53 53),Z4966,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5479 u107 107),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u121 Z2961 121),Z6911,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4226,(R Z7825 u52 52),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u121 Z1274 121),(R Z5088 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,(R (R Z5624 u107 107) u127 127),Z2194,Z2194⟩,⟨Z3335,Z7063,Z3335,Z3335⟩⟩,⟨⟨Z665,Z4403,Z665,Z665⟩,⟨(R u126 Z1536 126),Z5210,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2455,(R Z5852 u127 127),Z2455,Z2455⟩,⟨Z3545,Z7272,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R Z7508 u108 108),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z4703,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,(R (R Z5382 u90 90) u107 107),Z1771,Z1771⟩,⟨Z2700,(R (R Z6846 u28 28) u52 52),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z322 71),Z4097,(R (R Z7744 u28 28) u108 108),(R u71 Z322 71)⟩,⟨(R u24 Z1080 24),Z4995,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u7 Z1986 7),Z5509,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),Z6950,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4266 u90 90),(R Z7852 u52 52),(R Z545 u107 107)⟩,⟨(R Z1364 u28 28),(R (R Z5114 u84 84) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z5673 u107 107),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3384,(R Z7148 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z700 u110 110),Z4446,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1569,Z5239,Z1569,Z1569⟩,⟨Z2490,Z6716,Z2490,Z2490⟩,⟨Z3594,Z7302,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R Z7557 u108 108),Z141⟩,⟨Z888,(R Z4914 u84 84),Z888,Z888⟩,⟨Z1820,(R (R Z5407 u90 90) u127 127),Z1820,Z1820⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6866,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4135 u84 84),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u7 Z339 7)⟩,⟨(R u24 (R u7 Z1135 7) 24),Z5036,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u71 Z2022 71),(R Z5552 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3119 u122 122),(R Z6980 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4306 u90 90),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1389,(R (R Z5157 u84 84) u107 107),Z1389,Z1389⟩,⟨Z2339,(R Z5697 u127 127),Z2339,Z2339⟩,⟨Z3443,(R Z7184 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z733 71),Z4486,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,(R Z5280 u107 107),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z6744 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,Z7367,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,Z7456,(R u65 Z19 65)⟩,⟨(R Z784 u12 12),(R Z4614 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5319 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6786,Z2632,Z2632⟩⟩,⟨⟨Z247,(R Z3903 u84 84),Z7607,Z247⟩,⟨(R Z964 u84 84),(R Z4946 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1865 u108 108),(R Z5442 u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2938 57),(R Z6891 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4186 u84 84) u127 127),(R Z7801 u52 52),(R u65 Z418 65)⟩,⟨(R u56 (R u24 Z1195 24) 56),(R (R Z5072 u84 84) u127 127),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R u57 Z2102 57),(R Z5589 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3306 126),Z7026,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z647,(R Z4366 u127 127),Z647,Z647⟩,⟨Z1481,(R Z5194 u90 90),Z1481,Z1481⟩,⟨Z2423,Z5821,Z2423,Z2423⟩,⟨Z3506,(R (R Z7255 u28 28) u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,Z7482,(R u1 Z36 1)⟩,⟨Z808,Z4650,Z808,Z808⟩,⟨(R u106 Z1746 106),(R Z5345 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2656,Z6811,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z305 7),Z4061,Z7657,(R u7 Z305 7)⟩,⟨Z1051,Z4973,Z1051,Z1051⟩,⟨(R u102 Z1951 102),Z5483,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6920,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4235,(R Z7829 u108 108),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u121 Z1280 121),(R Z5094 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2200,Z5630,Z2200,Z2200⟩,⟨Z3352,Z7090,Z3352,Z3352⟩⟩,⟨⟨(R Z676 u30 30),(R Z4419 u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1547 u90 90),Z5216,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2461,(R Z5868 u127 127),Z2461,Z2461⟩,⟨Z3563,(R Z7276 u52 52),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R Z7526 u28 28),(R u65 Z69 65)⟩,⟨Z859,(R Z4729 u127 127),Z859,Z859⟩,⟨Z1789,(R (R Z5388 u90 90) u107 107),Z1789,Z1789⟩,⟨(R (R Z2715 u84 84) u120 120),Z6851,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4114,(R (R Z7750 u28 28) u108 108),(R u71 Z327 71)⟩,⟨(R Z1101 u30 30),(R Z5001 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1993 7),Z5515,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R Z6957 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4282 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1373,(R Z5120 u84 84),Z1373,Z1373⟩,⟨Z2297,(R (R Z5679 u107 107) u127 127),Z2297,Z2297⟩,⟨Z3390,Z7155,Z3390,Z3390⟩⟩,⟨⟨(R Z704 u110 110),Z4451,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1581,Z5245,Z1581,Z1581⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6721 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3610,(R Z7322 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z164,Z3868,(R Z7564 u52 52),Z164⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4921 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1827,Z5418,Z1827,Z1827⟩,⟨(R u56 Z2830 56),(R Z6872 u52 52),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4141 u84 84),Z7771,(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z5042,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2047 56),(R (R Z5558 u107 107) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6998 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z609,(R (R Z4311 u90 90) u127 127),Z609,Z609⟩,⟨Z1393,(R (R Z5163 u84 84) u107 107),Z1393,Z1393⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5790 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3451,(R Z7198 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z742 71),Z4492,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1635,Z5286,Z1635,Z1635⟩,⟨Z2566,Z6751,Z2566,Z2566⟩,⟨Z3647,(R Z7381 u52 52),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,Z7406,(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z4508,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1655,Z5293,Z1655,Z1655⟩,⟨Z2585,Z6759,Z2585,Z2585⟩⟩,⟨⟨(R u76 Z185 76),Z3877,(R Z7591 u28 28),(R u76 Z185 76)⟩,⟨Z917,Z4929,Z917,Z917⟩,⟨(R Z1839 u52 52),Z5425,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2843,(R Z6878 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z365 71),(R Z4158 u84 84),(R Z7780 u52 52),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2061,(R Z5565 u127 127),Z2061,Z2061⟩,⟨(R u62 Z3188 62),Z7009,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z625,Z4322,Z625,Z625⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5170 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2402,(R Z5797 u107 107),Z2402,Z2402⟩,⟨Z3469,Z7212,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3735,Z7463,(R u65 Z24 65)⟩,⟨(R u76 Z791 76),Z4623,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1701 65),(R (R Z5326 u90 90) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,(R Z6796 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R Z272 u38 38),(R Z3939 u107 107),(R Z7616 u52 52),(R Z272 u38 38)⟩,⟨(R u24 Z971 24),Z4953,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1871,Z5449,Z1871,Z1871⟩,⟨(R u57 Z2944 57),Z6896,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4202,Z7811,(R u65 Z428 65)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R u121 Z2128 121),Z5596,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,(R Z7034 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z653,(R Z4387 u107 107),Z653,Z653⟩,⟨(R Z1495 u125 125),(R Z5201 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5831 u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3522,(R Z7263 u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R Z7491 u28 28),(R u1 Z41 1)⟩,⟨(R u1 Z825 1),Z4667,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5354 u90 90) u107 107),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2661,Z6822,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z315 7),Z4071,(R Z7736 u28 28),(R u7 Z315 7)⟩,⟨(R u117 Z1062 117),Z4983,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5493 u127 127),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z3020 57),Z6937,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4254 u90 90),(R (R Z7838 u52 52) u108 108),(R Z515 u12 12)⟩,⟨(R Z1312 u28 28),(R Z5102 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2212,Z5638,Z2212,Z2212⟩,⟨Z3372,(R Z7103 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z683,(R Z4436 u107 107),Z683,Z683⟩,⟨Z1557,Z5227,Z1557,Z1557⟩,⟨(R Z2475 u64 64),Z6031,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3572,(R Z7287 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,Z7534,(R u7 (R u1 Z99 1) 7)⟩,⟨Z875,(R (R Z4905 u84 84) u90 90),Z875,Z875⟩,⟨(R Z1813 u107 107),(R Z5395 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2761 117),Z6858,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4123 u84 84),(R (R Z7755 u28 28) u108 108),(R u71 Z332 71)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5027 u107 107),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u71 Z2010 71),Z5524,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6967 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4287 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1378,(R (R Z5129 u84 84) u107 107),Z1378,Z1378⟩,⟨Z2316,(R Z5686 u127 127),Z2316,Z2316⟩,⟨Z3422,(R Z7165 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z714 7),(R Z4467 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1591,Z5252,Z1591,Z1591⟩,⟨(R u57 Z2515 57),Z6728,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3616,(R Z7339 u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,Z7418,(R u1 Z12 1)⟩,⟨Z774,(R Z4591 u107 107),Z774,Z774⟩,⟨Z1659,Z5301,Z1659,Z1659⟩,⟨Z2602,Z6767,Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R (R Z7595 u28 28) u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z938,(R Z4937 u90 90),Z938,Z938⟩,⟨Z1850,Z5431,Z1850,Z1850⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6883 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z387,(R Z4167 u84 84),(R Z7791 u108 108),Z387⟩,⟨(R u71 Z1174 71),(R Z5061 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2074,(R Z5571 u127 127),Z2074,Z2074⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z7017,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z631,Z4342,Z631,Z631⟩,⟨(R Z1470 u30 30),(R Z5176 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2408,(R Z5805 u107 107),Z2408,Z2408⟩,⟨Z3475,(R Z7223 u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R Z7470 u108 108),(R u65 Z28 65)⟩,⟨(R u76 Z797 76),Z4631,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1728,(R Z5333 u90 90),Z1728,Z1728⟩,⟨Z2646,Z6801,Z2646,Z2646⟩⟩,⟨⟨(R u102 Z289 102),(R Z3971 u127 127),(R Z7629 u108 108),(R u102 Z289 102)⟩,⟨(R (R Z994 u28 28) u52 52),Z4960,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u102 Z1899 102),(R Z5474 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2955 121),Z6900,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,Z4222,(R Z7821 u52 52),Z440⟩,⟨(R u57 Z1242 57),(R (R Z5083 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z5619 u107 107),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3326,(R Z7049 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z659,Z4394,Z659,Z659⟩,⟨(R Z1499 u125 125),(R (R Z5207 u90 90) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5842 u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3530,(R Z7268 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,Z7503,(R u65 Z62 65)⟩,⟨(R u65 Z845 65),Z4687,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5358 u90 90),Z1765,Z1765⟩,⟨Z2665,(R Z6843 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),Z4091,(R Z7740 u28 28),(R u71 Z319 71)⟩,⟨Z1076,Z4989,Z1076,Z1076⟩,⟨Z1977,Z5501,Z1977,Z1977⟩,⟨(R u57 Z3030 57),Z6945,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4262 u90 90),Z7847,(R u76 Z522 76)⟩,⟨Z1358,(R Z5108 u84 84),Z1358,Z1358⟩,⟨Z2250,(R Z5646 u127 127),Z2250,Z2250⟩,⟨Z3378,Z7142,Z3378,Z3378⟩⟩,⟨⟨Z690,Z4442,Z690,Z690⟩,⟨Z1563,(R Z5234 u127 127),Z1563,Z1563⟩,⟨(R Z2480 u64 64),(R (R Z6563 u28 28) u52 52),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3589,(R Z7292 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,Z7549,(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,(R Z4909 u84 84),Z882,Z882⟩,⟨(R Z1817 u107 107),(R Z5401 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6863,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4130 u84 84),(R (R Z7761 u28 28) u52 52),(R u7 Z336 7)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5031,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u71 Z2018 71),Z5530,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3106,Z6975,Z3106,Z3106⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4294 u90 90),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1385,(R Z5133 u84 84),Z1385,Z1385⟩,⟨Z2321,(R Z5692 u127 127),Z2321,Z2321⟩,⟨Z3428,Z7176,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z722 7),(R Z4480 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1603 u127 127),(R Z5277 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2542 121),Z6739,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z7359 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R Z7450 u28 28),(R u1 Z16 1)⟩,⟨(R Z781 u12 12),(R Z4602 u107 107),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u1 Z1674 1),(R Z5313 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6777 u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3885,Z7602,(R u71 (R u65 Z231 65) 71)⟩,⟨Z954,(R (R Z4943 u90 90) u107 107),Z954,Z954⟩,⟨Z1857,Z5437,Z1857,Z1857⟩,⟨(R u56 (R u24 Z2894 24) 56),Z6887,(R u56 (R u24 Z2894 24) 56),(R u56 (R u24 Z2894 24) 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4181 u84 84),(R Z7796 u52 52),(R u1 Z398 1)⟩,⟨(R u24 Z1187 24),(R Z5067 u84 84),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u57 Z2097 57),Z5579,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3234 u64 64),Z7021,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z641,Z4351,Z641,Z641⟩,⟨Z1475,(R Z5185 u84 84),Z1475,Z1475⟩,⟨Z2417,(R (R Z5816 u107 107) u127 127),Z2417,Z2417⟩,⟨Z3501,(R Z7252 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R Z7479 u108 108),(R u65 Z32 65)⟩,⟨(R u76 Z802 76),(R Z4646 u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u106 Z1740 106),(R Z5340 u90 90),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2651,Z6806,Z2651,Z2651⟩⟩,⟨⟨(R u102 Z293 102),Z4055,(R (R Z7648 u28 28) u108 108),(R u102 Z293 102)⟩,⟨(R Z1047 u53 53),Z4967,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z5480 u107 107) u127 127),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u121 Z2962 121),Z6912,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u106 Z473 106),Z4227,Z7826,(R u106 Z473 106)⟩,⟨(R u121 Z1276 121),(R Z5089 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2195,Z5625,Z2195,Z2195⟩,⟨Z3339,Z7073,Z3339,Z3339⟩⟩,⟨⟨(R Z673 u30 30),Z4414,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1541 126),(R Z5213 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2456,Z5855,Z2456,Z2456⟩,⟨Z3547,Z7273,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R Z7510 u52 52),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z4704,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,(R (R Z5383 u90 90) u107 107),Z1773,Z1773⟩,⟨Z2706,(R Z6847 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z324 71),Z4099,(R Z7745 u28 28),(R u71 Z324 71)⟩,⟨Z1083,Z4996,Z1083,Z1083⟩,⟨(R u7 Z1987 7),(R Z5512 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z6952,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4268 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1369,(R Z5115 u84 84),Z1369,Z1369⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5674 u107 107),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3385,Z7151,Z3385,Z3385⟩⟩,⟨⟨(R Z701 u110 110),Z4447,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1574,Z5240,Z1574,Z1574⟩,⟨Z2500,Z6717,Z2500,Z2500⟩,⟨Z3595,Z7313,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z160,Z3863,Z7558,Z160⟩,⟨Z897,(R Z4915 u84 84),Z897,Z897⟩,⟨Z1822,(R Z5410 u90 90),Z1822,Z1822⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6867 u52 52),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z4138 u84 84),(R (R Z7765 u28 28) u108 108),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u24 (R u7 Z1137 7) 24),Z5037,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u71 Z2023 71),(R Z5553 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6995 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z599,(R Z4307 u90 90),Z599,Z599⟩,⟨Z1390,(R (R Z5158 u84 84) u107 107),Z1390,Z1390⟩,⟨(R (R Z2342 u110 110) u125 125),Z5700,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3445,Z7189,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z736 71),Z4488,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u24 Z1614 24),(R Z5283 u107 107),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6745,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3642,Z7372,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R Z7457 u108 108),(R u65 Z20 65)⟩,⟨(R u76 Z785 76),(R (R Z4618 u107 107) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1694 65),(R Z5320 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2633,Z6788,Z2633,Z2633⟩⟩,⟨⟨Z268,Z3907,(R Z7608 u108 108),Z268⟩,⟨(R Z966 u84 84),(R Z4947 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1866 u108 108),(R Z5445 u107 107),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2939 57),Z6892,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4188 u84 84) u127 127),Z7803,(R u65 Z421 65)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R (R Z5073 u84 84) u90 90),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5590,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7027 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z649,(R Z4367 u127 127),Z649,Z649⟩,⟨Z1484,(R Z5195 u90 90),Z1484,Z1484⟩,⟨Z2426,Z5823,Z2426,Z2426⟩,⟨Z3509,Z7258,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z7483 u108 108),(R u1 Z37 1)⟩,⟨Z811,Z4651,Z811,Z811⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5346 u90 90),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2657,Z6813,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),Z4062,Z7660,(R u7 Z306 7)⟩,⟨(R u117 Z1053 117),Z4977,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1954 102),Z5486,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6923,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u106 Z484 106),Z4247,(R Z7830 u52 52),(R u106 Z484 106)⟩,⟨(R Z1282 u90 90),(R Z5095 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2202,(R Z5631 u127 127),Z2202,Z2202⟩,⟨Z3353,Z7092,Z3353,Z3353⟩⟩,⟨⟨(R Z677 u30 30),Z4422,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1553,Z5217,Z1553,Z1553⟩,⟨Z2463,Z6001,Z2463,Z2463⟩,⟨Z3564,Z7277,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R (R Z7527 u28 28) u108 108),(R u65 Z70 65)⟩,⟨Z864,(R Z4730 u127 127),Z864,Z864⟩,⟨Z1790,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1790,Z1790⟩,⟨(R Z2716 u84 84),(R Z6852 u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z328 71),Z4115,(R Z7751 u28 28),(R u71 Z328 71)⟩,⟨Z1107,(R Z5021 u107 107),Z1107,Z1107⟩,⟨(R u7 Z1995 7),Z5516,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6959,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4283 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1374,(R Z5121 u84 84),Z1374,Z1374⟩,⟨Z2299,Z5680,Z2299,Z2299⟩,⟨Z3412,Z7157,Z3412,Z3412⟩⟩,⟨⟨Z705,Z4461,Z705,Z705⟩,⟨Z1582,(R Z5246 u127 127),Z1582,Z1582⟩,⟨(R Z2504 u110 110),Z6724,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3611,(R Z7328 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3873,(R Z7568 u28 28),(R Z165 u12 12)⟩,⟨(R Z913 u84 84),Z4922,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1829,Z5419,Z1829,Z1829⟩,⟨(R u56 Z2832 56),(R Z6874 u108 108),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z4142 u84 84),(R Z7772 u108 108),(R u24 (R u7 Z344 7) 24)⟩,⟨(R u7 Z1145 7),Z5045,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2049 56),Z5559,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6999 u28 28) u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z615,(R (R Z4312 u90 90) u127 127),Z615,Z615⟩,⟨(R u76 Z1426 76),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2351 62),(R Z5791 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3452,Z7199,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z745 71),Z4494,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,Z5287,Z1638,Z1638⟩,⟨Z2567,(R Z6754 u28 28),Z2567,Z2567⟩,⟨Z3649,Z7389,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41101 ok41101)
