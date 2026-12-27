import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s40455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116998269764829248) (lf 122058139484248) (lf 57349)) (node (lf 1035927981531652230) (lf 8486367065097252634678) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082885) (lf 134699570364428) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958097) (lf 828753600028393480) (lf 1958097) (lf 1958097))) (node (node (lf 684626317392527492) (lf 1035911484024356888) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055115281) (lf 9150539929242110165056) (lf 26941055115281) (lf 26941055115281)) (node (lf 14295916691) (lf 137999044771866) (lf 14295916691) (lf 14295916691)) (node (lf 2007229) (lf 101165002047508) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 9371972893730832941080) (lf 11879456909) (lf 11879456909)) (node (lf 140200551833775) (lf 8486484170782192386124) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853205) (lf 138001058709546) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 891820483057057814) (lf 3293463) (lf 3293463))) (node (node (lf 12684796045) (lf 136347495776296) (lf 12684796045) (lf 12684796045)) (node (lf 8412670172895966150788) (lf 9371981942711529554020) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59380406698052) (lf 1103512763877933126) (lf 59380406698052) (lf 59380406698052)) (node (lf 3187075) (lf 891817190830424126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204357) (lf 954875280517398604) (lf 8191291226307494019142) (lf 1204357)) (node (lf 95668988559498) (lf 8486421108292781178934) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449747535) (lf 1130500273425743892) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 101164197281800) (lf 2056439) (lf 2056439))) (node (node (lf 9887797105876965343236) (lf 7822239225953552613400) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388627) (lf 1116998268758081600) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 134704133701664) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445881521099733975230) (lf 7231871355800711905300) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 945853788618653843) (lf 981884780365135912) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 106115557171377) (lf 8265123246295321624660) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913288357932668928030) (lf 1103490772168654896) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260711) (lf 7674737332057157451802) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 7527172396562072010796) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 134699301470216) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 738667313829609480) (lf 16577781959) (lf 16577781959)) (node (lf 1035911486239457304) (lf 882806693175001126) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1409359877) (lf 1035947770123173978) (lf 1409359877) (lf 1409359877)) (node (lf 846773498580123812) (lf 9371927874227233570870) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040845519) (lf 16443015190) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 936823495189987336) (lf 8121147495) (lf 8121147495))) (node (node (lf 253959) (lf 7822320290746845429784) (lf 253959) (lf 253959)) (node (lf 1107989974287311014) (lf 9150539933640156676168) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 66526426865737) (lf 134703329083460) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 7453367392674450538516) (lf 3227907) (lf 3227907))) (node (node (lf 10256632915856606773254) (lf 1144024264971190312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161584323) (lf 9150621005030519259220) (lf 14161584323) (lf 14161584323)) (node (lf 17114587343) (lf 138002266783818) (lf 17114587343) (lf 17114587343)) (node (lf 3260741) (lf 891809487940616224) (lf 3260741) (lf 3260741))) (node (node (lf 2886000675) (lf 8265096202707324796972) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614601) (lf 1103490769484300296) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076801099) (lf 90169080463368) (lf 61030076801099) (lf 61030076801099)) (node (lf 136348502523944) (lf 1071947978161979430) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 73735) (lf 1117018060974129252) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 7822320312737077985344) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 16845045782) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121139288) (lf 909804095509102604) (lf 8121139288) (lf 8121139288))) (node (node (lf 1433759) (lf 8412670144302153367576) (lf 1433759) (lf 1433759)) (node (lf 12953559213) (lf 9371972920119112007752) (lf 12953559213) (lf 12953559213)) (node (lf 121510733373595) (lf 138001058676774) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293453) (lf 93469494558742) (lf 3293453) (lf 3293453))) (node (node (lf 12349284500) (lf 1026940568519524392) (lf 12349284500) (lf 12349284500)) (node (lf 117111478853827) (lf 9371981937213971415130) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214564942032) (lf 1103490773510832196) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293521) (lf 91270471680038) (lf 3293521) (lf 3293521))) (node (node (lf 125355399856260) (lf 9371954890327439704108) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221763) (lf 134701181403148) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076833871) (lf 882780298318970888) (lf 61030076833871) (lf 61030076833871)) (node (lf 918834388602028086) (lf 882809992917844030) (lf 918834388602028086) (lf 918834388602028086))))) (node (node (node (node (lf 548869) (lf 954873077803057159) (lf 882809986475393086) (lf 548869)) (node (lf 2751774728) (lf 7527172402059630149686) (lf 2751774728) (lf 2751774728)) (node (lf 121510062301381) (lf 1130534357749841932) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105521) (lf 7453232278088559411208) (lf 2105521) (lf 2105521))) (node (node (lf 900803498022609030) (lf 7379472332187444281368) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11215841098488869093392) (lf 9150566950839874437184) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 16845668384) (lf 14698569923) (lf 14698569923)) (node (lf 69826975227999) (lf 1071938082556788756) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14027202705) (lf 1116976278525526040) (lf 14027202705) (lf 14027202705)) (node (lf 1144019871287656606) (lf 1008918473831350348) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101305037) (lf 1130512369530224682) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 936857579513495574) (lf 3244315) (lf 3244315))) (node (node (lf 120958896783508) (lf 8043600165833586163756) (lf 120958896783508) (lf 120958896783508)) (node (lf 12027628456416746422278) (lf 1117019159479009382) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369543845) (lf 134703731114058) (lf 15369543845) (lf 15369543845)) (node (lf 136348502523915) (lf 107763146096708) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1204359) (lf 1117004866834595916) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 8043735279319965663286) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989319) (lf 1103489670777962516) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 7305793433487435923464) (lf 2056419) (lf 2056419))) (node (node (lf 9731940485) (lf 819738702179123224) (lf 9731940485) (lf 9731940485)) (node (lf 65425170161687) (lf 8043699260418551283784) (lf 65425170161687) (lf 65425170161687)) (node (lf 1098999269653250196) (lf 138003608223776) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249067233) (lf 8781397857995132813332) (lf 17249067233) (lf 17249067233))) (node (node (lf 10268876947) (lf 900825483422728232) (lf 10268876947) (lf 10268876947)) (node (lf 1153027620231151800) (lf 9150566961834990714964) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140202833862875) (lf 1103496269726875696) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326251) (lf 104464611000352) (lf 3326251) (lf 3326251))) (node (node (lf 14966579355) (lf 8412616112101741101100) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 1103473177297993736) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 7674476113383164837896) (lf 1892581) (lf 1892581)) (node (lf 94560953106439) (lf 101166210547750) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 4630683653) (lf 1117012563684425818) (lf 4630683653) (lf 4630683653)) (node (lf 846773498580074636) (lf 9150593966940080570422) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750395977) (lf 138000520839190) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 6124985642184786214924) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 900803495471939608) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136901614297241) (lf 8486484168583169130568) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287234073) (lf 134703731736650) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 7674737328758622568468) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 1026932871938015272) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235342531) (lf 9372062998708729348180) (lf 15235342531) (lf 15235342531)) (node (lf 53332690051105) (lf 134705074077790) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227975) (lf 12348751904) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 9150539918246993887276) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 1103496267042521096) (lf 13490495625) (lf 13490495625)) (node (lf 495455339820105802) (lf 855758700152012808) (lf 495455339820105802) (lf 495455339820105802)) (node (lf 918828891312324652) (lf 999900283755282474) (lf 918828891312324652) (lf 918828891312324652)))) (node (node (node (lf 1122439) (lf 1117019160754192486) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 8486403099391829803072) (lf 11745452199) (lf 11745452199)) (node (lf 14027432081) (lf 134701181517850) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410315284664) (lf 828753600296828940) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187857) (lf 8412697165899917639704) (lf 1187857) (lf 1187857)) (node (lf 4362592311) (lf 1117002666804592712) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956933029675210) (lf 1103490771497566246) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 101166210138134) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 1144034160575987752) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 8486529217773582450784) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181492323) (lf 1103496271069052996) (lf 7181492323) (lf 7181492323)) (node (lf 3277145) (lf 93469494935594) (lf 3277145) (lf 3277145))) (node (node (lf 30239321546787) (lf 9371972904725949218860) (lf 30239321546787) (lf 30239321546787)) (node (lf 981897982156300426) (lf 1103475376589717516) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438291503) (lf 74772696530952) (lf 69826438291503) (lf 69826438291503)) (node (lf 1035927978913873974) (lf 999903583229689918) (lf 1035927978913873974) (lf 1035927978913873974))))) (node (node (node (node (lf 286731) (lf 1008916277022687304) (lf 7674737355146901635140) (lf 286731)) (node (lf 58827026571307) (lf 8486403093894271664182) (lf 58827026571307) (lf 58827026571307)) (node (lf 936861435992506508) (lf 134700106776596) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 8781397851398063046664) (lf 974947) (lf 974947))) (node (node (lf 352267) (lf 8264916047727113371672) (lf 352267) (lf 352267)) (node (lf 11879702701) (lf 9150593972437638709312) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 16443179040) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826908110942) (lf 909808493555613716) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 1812111379) (lf 981879282806915112) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 1026932872340865100) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 134701583630378) (lf 1810637) (lf 1810637)) (node (lf 3211553) (lf 114355115524118) (lf 3211553) (lf 3211553))) (node (node (lf 1302559) (lf 7822284272944942678060) (lf 1302559) (lf 1302559)) (node (lf 13490512067) (lf 1103458883646619656) (lf 13490512067) (lf 13490512067)) (node (lf 65428391780423) (lf 134704133767248) (lf 65428391780423) (lf 65428391780423)) (node (lf 819738704125280280) (lf 122056797306968) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1335435) (lf 1035944471588290644) (lf 1335435) (lf 1335435)) (node (lf 59376849494028) (lf 954863183674900534) (lf 59376849494028) (lf 59376849494028)) (node (lf 14027448519) (lf 1130517865612050452) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 8781532959386884407304) (lf 1859763) (lf 1859763))) (node (node (lf 11610988677) (lf 8043645190834743672856) (lf 11610988677) (lf 11610988677)) (node (lf 64874877337622) (lf 918844282260521032) (lf 64874877337622) (lf 64874877337622)) (node (lf 14899888326) (lf 134701584252970) (lf 14899888326) (lf 14899888326)) (node (lf 17249018049) (lf 7305703368091958116372) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295441557) (lf 918844280247222312) (lf 14295441557) (lf 14295441557)) (node (lf 1597507) (lf 1008922871877861460) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 1130525564072607792) (lf 15101321375) (lf 15101321375)) (node (lf 3260721) (lf 122056797306912) (lf 3260721) (lf 3260721))) (node (node (lf 35736342700049) (lf 9371846803936382615596) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933166948361) (lf 1103478674856214536) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892553) (lf 738671711876186120) (lf 1892553) (lf 1892553)) (node (lf 109960491499560) (lf 855775194571587622) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 13221568645) (lf 1026943869671735392) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 9150611981338590085174) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 134703328296982) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130743) (lf 8781316788803793485836) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433745) (lf 8043699234030272217112) (lf 1433745) (lf 1433745)) (node (lf 1116998273120780440) (lf 8412724213885960978504) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1794139) (lf 16443015256) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 936830092259754004) (lf 3227913) (lf 3227913))) (node (node (lf 18143619751945) (lf 981901273039798312) (lf 18143619751945) (lf 18143619751945)) (node (lf 1613893) (lf 9150593986731289870426) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 1130511271360757822) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195211) (lf 107758045659168) (lf 3195211) (lf 3195211))) (node (node (lf 12013887651) (lf 8486484153190006341676) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 1130525561388253192) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742821) (lf 999873890375352328) (lf 7315742821) (lf 7315742821)) (node (lf 1026915282369413164) (lf 909820589123387434) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 22541666230281) (lf 139647037456490) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040452263) (lf 8265060184905422045248) (lf 16040452263) (lf 16040452263)) (node (lf 15101206673) (lf 1130500273828397082) (lf 15101206673) (lf 15101206673)) (node (lf 884828) (lf 909828289194442764) (lf 884828) (lf 884828))) (node (node (lf 5435957261) (lf 8412724187497681911832) (lf 5435957261) (lf 5435957261)) (node (lf 8523341879) (lf 8265096220299510841420) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 1103496269055787046) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 909820588183601174) (lf 3178773) (lf 3178773))) (node (node (lf 10671579283) (lf 1117015860944044072) (lf 10671579283) (lf 10671579283)) (node (lf 125908377247941) (lf 1035951066711900256) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 1103512763743715396) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 936845490522816560) (lf 3318163) (lf 3318163))) (node (node (lf 88859811084653856798556166) (lf 1116987273641803820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 1130507969470382092) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 101166076723208) (lf 17114718439) (lf 17114718439)) (node (lf 1116992772475125814) (lf 936856486981271620) (lf 1116992772475125814) (lf 1116992772475125814))))) (node (node (node (node (lf 548899) (lf 1117002667811340360) (lf 936856480538820676) (lf 548899)) (node (lf 96218878664867) (lf 7822338321638029361206) (lf 96218878664867) (lf 96218878664867)) (node (lf 1695823) (lf 1103473178103300116) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 855785093397463048) (lf 2023669) (lf 2023669))) (node (node (lf 1400971) (lf 9150359763266782461976) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 9371972915721065496640) (lf 11879686289) (lf 11879686289)) (node (lf 414377900465750036) (lf 138001863180320) (lf 414377900465750036) (lf 414377900465750036)) (node (lf 140204310388927) (lf 90169886310420) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013707411) (lf 1144008871808172072) (lf 12013707411) (lf 12013707411)) (node (lf 4362469408) (lf 9371981929517390020684) (lf 4362469408) (lf 4362469408)) (node (lf 69825498701903) (lf 1130534359763107882) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326241) (lf 855785094605422618) (lf 3326241) (lf 3326241))) (node (node (lf 6375612447) (lf 8486367059599694495788) (lf 6375612447) (lf 6375612447)) (node (lf 15503777987) (lf 134699301388296) (lf 15503777987) (lf 15503777987)) (node (lf 15504007367) (lf 134706147213400) (lf 15504007367) (lf 15504007367)) (node (lf 954846692946640920) (lf 828759099599880230) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1597603) (lf 1144030862645379156) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 8412697182392592056374) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 1103512760522489876) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 8781541966586139164680) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 864774698452910104) (lf 253969) (lf 253969)) (node (lf 855785096552530086) (lf 8265096218100487585864) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 135254830104774) (lf 16443179172) (lf 135254830104774) (lf 135254830104774)) (node (lf 3162371) (lf 891813891221798932) (lf 3162371) (lf 3162371))) (node (node (lf 84022336846697872777953286) (lf 1026930672914726952) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5570650179) (lf 1026937270387376212) (lf 5570650179) (lf 5570650179)) (node (lf 17114587355) (lf 134703329247300) (lf 17114587355) (lf 17114587355)) (node (lf 3350935) (lf 936839987327189024) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225560) (lf 918828889097732140) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 114912455614661) (lf 1103486371437723656) (lf 114912455614661) (lf 114912455614661)) (node (lf 16711983305) (lf 7231790284410349322248) (lf 16711983305) (lf 16711983305)) (node (lf 125353654517800) (lf 7674737338654227218470) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 11074183301) (lf 1117015862219309152) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 9371981917422762115126) (lf 7449468971) (lf 7449468971)) (node (lf 14027448525) (lf 138002265882646) (lf 14027448525) (lf 14027448525)) (node (lf 2023655) (lf 909804095509020684) (lf 2023655) (lf 2023655))) (node (node (lf 1695883) (lf 9150503878454858579992) (lf 1695883) (lf 1695883)) (node (lf 4228210715) (lf 9371954905720602493000) (lf 4228210715) (lf 4228210715)) (node (lf 50033349713947) (lf 138004682539118) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 12348293142) (lf 3178765) (lf 3178765))) (node (node (lf 396334361072533512) (lf 116555346772008) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 55531042054213) (lf 9150612001129799385178) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212113) (lf 134702925807678) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178833) (lf 114355115524128) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565637) (lf 8412724198492798189612) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 137998104707084) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693613) (lf 747672307484590088) (lf 7315693613) (lf 7315693613)) (node (lf 1116987274648551468) (lf 7305793455477668479024) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 79791760605864921497911300) (lf 900803493189976088) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941189365801) (lf 8265096213702441074752) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107586627) (lf 1130511268944838682) (lf 6107586627) (lf 6107586627)) (node (lf 2105589) (lf 81366008119316) (lf 2105589) (lf 2105589))) (node (node (lf 3288604689) (lf 9371954879332323426328) (lf 3288604689) (lf 3288604689)) (node (lf 106115691372703) (lf 9150539935839179931724) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 1130525563401519142) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 108863999754262) (lf 3162391) (lf 3162391))) (node (node (lf 10403094669) (lf 1117018059967332392) (lf 10403094669) (lf 10403094669)) (node (lf 8412670172896167502018) (lf 1144037459111002208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 1103496271203270726) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 108864000524358) (lf 3285391) (lf 3285391))) (node (node (lf 127005875298467) (lf 7822284278442500816950) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928551710733) (lf 1103492968776024076) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773452495) (lf 936838891574001672) (lf 140203773452495) (lf 140203773452495)) (node (lf 1026926277485690944) (lf 936859785516154954) (lf 1026926277485690944) (lf 1026926277485690944)))))) (node (node (node (node (node (lf 90117) (lf 1116998270033264704) (lf 130854232637528) (lf 90117)) (node (lf 8486322024707295297670) (lf 864791191127326774) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301387) (lf 1103503963892465676) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958065) (lf 7010510420318724866056) (lf 1958065) (lf 1958065))) (node (node (lf 7379382255801213173892) (lf 83569997578264) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416605713) (lf 8265123235300205346880) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794259) (lf 1130525562596212762) (lf 1794259) (lf 1794259)) (node (lf 1810621) (lf 855765297221779476) (lf 1810621) (lf 1810621))) (node (node (lf 14026940557) (lf 1035911484293300248) (lf 14026940557) (lf 14026940557)) (node (lf 140200551833759) (lf 981896876067078220) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832853197) (lf 1130507971483648042) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 909834881834975254) (lf 3326231) (lf 3326231))) (node (node (lf 14832279693) (lf 139646433312808) (lf 14832279693) (lf 14832279693)) (node (lf 8412670172896167501956) (lf 1117018059967381604) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7248584772) (lf 1130534361642156102) (lf 7248584772) (lf 7248584772)) (node (lf 3219847) (lf 104464611213374) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335429) (lf 981896878281670732) (lf 999907975236354118) (lf 1335429)) (node (lf 1417261) (lf 918834386655871030) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 134702523645972) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 7305766411889671651336) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 8043600154838469885976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100067571941522) (lf 1144019866924957760) (lf 100067571941522) (lf 100067571941522)) (node (lf 1098999269653364884) (lf 138002668584992) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445881521099197104318) (lf 7305658332095684329492) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1220629) (lf 1008906378532012072) (lf 1220629) (lf 1220629)) (node (lf 141300197695665) (lf 8412697198885266473044) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913288357382577569822) (lf 1130512369932877872) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309863) (lf 91270471270432) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 7822320301741961707564) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 137997836353544) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 7231754255613330292744) (lf 15503777959) (lf 15503777959)) (node (lf 83571944275992) (lf 891813892429758502) (lf 83571944275992) (lf 83571944275992)))) (node (node (node (lf 4630585349) (lf 1035947770391609434) (lf 4630585349) (lf 4630585349)) (node (lf 792728653582860428) (lf 8412724203990356328502) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781650092566125297862) (lf 16845668374) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147447) (lf 999873890375893000) (lf 8121147447) (lf 8121147447))) (node (node (lf 385055) (lf 8265042148516679974936) (lf 385055) (lf 385055)) (node (lf 1107989974220161190) (lf 9371900862525073948744) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48933972287513) (lf 138001863966788) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 7674728321559367811092) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 954875276826345512) (lf 1253401) (lf 1253401)) (node (lf 15235326147) (lf 9371981933915436531796) (lf 15235326147) (lf 15235326147)) (node (lf 17114587295) (lf 134704134553680) (lf 17114587295) (lf 17114587295)) (node (lf 3342661) (lf 96762929217568) (lf 3342661) (lf 3342661))) (node (node (lf 11208532131) (lf 8412670155297269645356) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 1130512367248523272) (lf 13490512009) (lf 13490512009)) (node (lf 61030076801067) (lf 747672307484508168) (lf 61030076801067) (lf 61030076801067)) (node (lf 136348770959400) (lf 855785095679164458) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 188423) (lf 1117018061242564708) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 8043681241621995257920) (lf 11879702695) (lf 11879702695)) (node (lf 14027432137) (lf 138003608223766) (lf 14027432137) (lf 14027432137)) (node (lf 991350) (lf 855774098549620748) (lf 991350) (lf 991350))) (node (node (lf 1695903) (lf 8486457120597125791768) (lf 1695903) (lf 1695903)) (node (lf 1581245) (lf 1035937872572366920) (lf 1581245) (lf 1581245)) (node (lf 122610245066955) (lf 1130507971215212582) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 96768029491222) (lf 3326221) (lf 3326221))) (node (node (lf 101165338624136) (lf 1035947767908483112) (lf 101165338624136) (lf 101165338624136)) (node (lf 117111747289283) (lf 1117012562409242714) (lf 117111747289283) (lf 117111747289283)) (node (lf 140752589652176) (lf 1130512371275055172) (lf 140752589652176) (lf 140752589652176)) (node (lf 3342673) (lf 882798996459388970) (lf 3342673) (lf 3342673))) (node (node (lf 1026915284114751620) (lf 8486529189186280128556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416439491) (lf 137999716286476) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438324303) (lf 891787497707929608) (lf 69826438324303) (lf 69826438324303)) (node (lf 954863185621057590) (lf 891817192172601406) (lf 954863185621057590) (lf 954863185621057590))))) (node (node (node (node (lf 155655) (lf 954873081225707592) (lf 7674737351848366751806) (lf 155655)) (node (lf 3221561352) (lf 7822320307239519846454) (lf 3221561352) (lf 3221561352)) (node (lf 114912724033677) (lf 134700106694676) (lf 114912724033677) (lf 114912724033677)) (node (lf 1712305) (lf 7674593206973476683784) (lf 1712305) (lf 1712305))) (node (node (lf 1138699) (lf 7527046284777389129752) (lf 1138699) (lf 1138699)) (node (lf 11215908654132681342992) (lf 9371927879724791709760) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 137999849668640) (lf 14698569875) (lf 14698569875)) (node (lf 69826975227967) (lf 765693303332274196) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 936845489248239752) (lf 1143997876692402200) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1144019871287591070) (lf 9150593979034708475980) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1843421) (lf 1130514568553513002) (lf 1843421) (lf 1843421)) (node (lf 3277083) (lf 108857557303318) (lf 3277083) (lf 3277083))) (node (node (lf 120958896783500) (lf 9150404810258172526636) (lf 120958896783500) (lf 120958896783500)) (node (lf 98531217785703672605851654) (lf 1144040757645885542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099004218327990436) (lf 138002265997386) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 83571943735320) (lf 936857585150722118) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 1335431) (lf 1117004867103031372) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 8265096208204882935862) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731143) (lf 1130512368053829652) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 7453367386077380771848) (lf 2056403) (lf 2056403))) (node (node (lf 11611021453) (lf 9150404799263056248856) (lf 11611021453) (lf 11611021453)) (node (lf 34088551759894) (lf 8265060189303468556360) (lf 34088551759894) (lf 34088551759894)) (node (lf 14967005383) (lf 138004682096672) (lf 14967005383) (lf 14967005383)) (node (lf 17249067201) (lf 6494019607249497178132) (lf 17249067201) (lf 17249067201))) (node (node (lf 117108257235091) (lf 981890277923356712) (lf 117108257235091) (lf 117108257235091)) (node (lf 1153027620231151792) (lf 9371927890719907987540) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123710025195679) (lf 1130517867491098672) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178801) (lf 107763145932832) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 8486403088396713525292) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711999717) (lf 630578720528236552) (lf 16711999717) (lf 16711999717)) (node (lf 94560953106443) (lf 999900283486847014) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 9463472261) (lf 1144034161180262490) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 9371954895824997842998) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 16443179030) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114800375) (lf 6272559594774731063308) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187979) (lf 9150485864056349065240) (lf 1187979) (lf 1187979)) (node (lf 136902151184537) (lf 981894677043822664) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526963769369) (lf 138002266619978) (lf 66526963769369) (lf 66526963769369)) (node (lf 3350935) (lf 891794095985967124) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 112157300195368) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161633475) (lf 8412724223781565628506) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 138003608961118) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260743) (lf 104459510726688) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 9371900847131911159852) (lf 11476983971) (lf 11476983971)) (node (lf 14027399305) (lf 1130517864806744072) (lf 14027399305) (lf 14027399305)) (node (lf 495455339820105770) (lf 882780298318888968) (lf 495455339820105770) (lf 495455339820105770)) (node (lf 954857688331354156) (lf 1071957877793341482) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 1368199) (lf 1144040758250029158) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 900825485704495168) (lf 12819226795) (lf 12819226795)) (node (lf 15101206729) (lf 137999716401178) (lf 15101206729) (lf 15101206729)) (node (lf 2089211) (lf 7305658327697637818380) (lf 2089211) (lf 2089211))) (node (node (lf 1140957193) (lf 981868288764755992) (lf 1140957193) (lf 1140957193)) (node (lf 4362592303) (lf 1144024264971468872) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956933029675162) (lf 1130512369261789222) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260687) (lf 891803990382395414) (lf 3260687) (lf 3260687))) (node (node (lf 6107160603) (lf 1026943867054456872) (lf 6107160603) (lf 6107160603)) (node (lf 112713432342661) (lf 1026943867457142880) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913024067) (lf 1130517868833275972) (lf 6913024067) (lf 6913024067)) (node (lf 3162463) (lf 101166882258992) (lf 3162463) (lf 3162463))) (node (node (lf 30239724216359) (lf 1035922479409578028) (lf 30239724216359) (lf 30239724216359)) (node (lf 981896882577490058) (lf 1130496974353940492) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13503516619794991923246) (lf 747687707224096776) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 100062672109575) (lf 1071961177267748926) (lf 100062672109575) (lf 100062672109575))))) (node (node (node (node (lf 548875) (lf 1026930675263766600) (lf 891820484265033796) (lf 548875)) (node (lf 7181017131) (lf 900819988146356278) (lf 7181017131) (lf 7181017131)) (node (lf 990906280989769868) (lf 137998641659924) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974931) (lf 7231916385199915925512) (lf 974931) (lf 974931))) (node (node (lf 614411) (lf 8412490000317058220056) (lf 614411) (lf 614411)) (node (lf 12953460911) (lf 8486529200181396406336) (lf 12953460911) (lf 12953460911)) (node (lf 414379549934633028) (lf 16845832224) (lf 414379549934633028) (lf 414379549934633028)) (node (lf 69826908110910) (lf 81369766297620) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1812127763) (lf 1035922479140667432) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 9150611993433217990732) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 138000118513706) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 891802896508174362) (lf 3244321) (lf 3244321))) (node (node (lf 2214846491) (lf 8043645201829859950636) (lf 2214846491) (lf 2214846491)) (node (lf 13893181639) (lf 1130480481410842632) (lf 13893181639) (lf 13893181639)) (node (lf 61029808136231) (lf 1130525566220091472) (lf 61029808136231) (lf 61029808136231)) (node (lf 864774695634010119) (lf 130852890460248) (lf 864774695634010119) (lf 864774695634010119)))) (node (node (node (lf 1597579) (lf 116557293109332) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 9150539923744552026166) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 134700107235348) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 7453376393276635529224) (lf 1728691) (lf 1728691))) (node (node (lf 13758472325) (lf 8265006119719660945432) (lf 13758472325) (lf 13758472325)) (node (lf 105015777091763) (lf 9150503904843137646664) (lf 105015777091763) (lf 105015777091763)) (node (lf 16510599378) (lf 138000119136298) (lf 16510599378) (lf 16510599378)) (node (lf 2105569) (lf 7453277320681902964756) (lf 2105569) (lf 2105569))) (node (node (lf 117108257235077) (lf 954873077803057192) (lf 117108257235077) (lf 117108257235077)) (node (lf 4765294659) (lf 9150593983432754987092) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 1130534360165761072) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309873) (lf 130852890460192) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293657) (lf 7822338316140471222316) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933703852041) (lf 1130500272620437512) (lf 48933703852041) (lf 48933703852041)) (node (lf 16711999689) (lf 6124985639985762959368) (lf 16711999689) (lf 16711999689)) (node (lf 116557292929064) (lf 7305793449980110340134) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 10000375941) (lf 1035951068658057312) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 9371972910223507357750) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 138001863180310) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783975) (lf 90169348898828) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695889) (lf 8412634115505134338072) (lf 1695889) (lf 1695889)) (node (lf 136351858475160) (lf 8486511190180933402696) (lf 136351858475160) (lf 136351858475160)) (node (lf 52233044189267) (lf 134705073913950) (lf 52233044189267) (lf 52233044189267)) (node (lf 3260681) (lf 999880487445659668) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233365) (lf 1008922871206674472) (lf 48930482233365) (lf 48930482233365)) (node (lf 46734143692867) (lf 9371954915616207143002) (lf 46734143692867) (lf 46734143692867)) (node (lf 436900847076180048) (lf 1130512370872401982) (lf 436900847076180048) (lf 436900847076180048)) (node (lf 3260747) (lf 936857579513495584) (lf 3260747) (lf 3260747))) (node (node (lf 15235113123) (lf 981879283881033772) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 1103512759717183496) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742797) (lf 693629115311538184) (lf 7315742797) (lf 7315742797)) (node (lf 1035922481624170540) (lf 855785096081817648) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 40134926082057) (lf 139646433312779) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040583343) (lf 8412634137495366893632) (lf 16040583343) (lf 16040583343)) (node (lf 8265082710607389065360) (lf 134702523695130) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105595) (lf 936849886958714892) (lf 2105595) (lf 2105595))) (node (node (lf 2214731785) (lf 8486511163792654336024) (lf 2214731785) (lf 2214731785)) (node (lf 8523341871) (lf 8412670172889455689804) (lf 8523341871) (lf 8523341871)) (node (lf 6510321755) (lf 1130517866820010022) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 891809487940616214) (lf 3195157) (lf 3195157))) (node (node (lf 14698143899) (lf 1144037459110920232) (lf 14698143899) (lf 14698143899)) (node (lf 117111747289221) (lf 9150621011627589025888) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 1130534361507938372) (lf 15504007363) (lf 15504007363)) (node (lf 3342687) (lf 96768029818928) (lf 3342687) (lf 3342687))) (node (node (lf 88859811120682653817520134) (lf 1144008871808679980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 1103489670241091596) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 855774098281185288) (lf 16040911055) (lf 16040911055)) (node (lf 900825483422728199) (lf 107764488273988) (lf 900825483422728199) (lf 900825483422728199))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117002668079775816) (lf 999906875724726340) (lf 77978150488493595035746308)) (node (lf 783720904639398026) (lf 8043699250522946633782) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 1130494775867523092) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 882806691161735176) (lf 2056437) (lf 2056437))) (node (node (lf 1663115) (lf 9371720692151699734552) (lf 1663115) (lf 1663115)) (node (lf 12953460881) (lf 1035933474525855808) (lf 12953460881) (lf 12953460881)) (node (lf 414379549934518292) (lf 134703462531104) (lf 414379549934518292) (lf 414379549934518292)) (node (lf 140203773386943) (lf 6272640663966070390804) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161191059) (lf 864791188308672552) (lf 14161191059) (lf 14161191059)) (node (lf 106115691421881) (lf 1117004865827848268) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825364451359) (lf 138001058758704) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162407) (lf 101165405241370) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 864785693569187884) (lf 2080595991) (lf 2080595991)) (node (lf 15503843527) (lf 137997836271624) (lf 15503843527) (lf 15503843527)) (node (lf 15504007335) (lf 138004682096728) (lf 15504007335) (lf 15504007335)) (node (lf 981868290710913048) (lf 7305703377987562766374) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 7158066364012550996100) (lf 1008926169741606919) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 8486484158687564480566) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1130534358286712852) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 7674755336560062316552) (lf 2007253) (lf 2007253))) (node (node (lf 385041) (lf 9150449835259330035736) (lf 385041) (lf 385041)) (node (lf 9076653869361651925158) (lf 8412670170690432434248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 16845832356) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 101165002588180) (lf 3187075) (lf 3187075))) (node (node (lf 10256524826167014998022) (lf 1035937872303685672) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 6644392003) (lf 9150611997831264501844) (lf 6644392003) (lf 6644392003)) (node (lf 14967070879) (lf 134703463465030) (lf 14967070879) (lf 14967070879)) (node (lf 3178821) (lf 91265370996768) (lf 3178821) (lf 3178821))) (node (node (lf 10625756967207516225552) (lf 9150503889449974857772) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13490512069) (lf 1130507969201946632) (lf 13490512069) (lf 13490512069)) (node (lf 2040009) (lf 7305577260705321746440) (lf 2040009) (lf 2040009)) (node (lf 126452897726504) (lf 891803991590617126) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 13221666949) (lf 1144037459715145824) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 1116992771199942710) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573321) (lf 134704133701654) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 936825693675896844) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302663) (lf 9371864807339775852568) (lf 1302663) (lf 1302663)) (node (lf 507946) (lf 8486529204579442917448) (lf 507946) (lf 507946)) (node (lf 423388948615282762) (lf 1130496976098770982) (lf 423388948615282762) (lf 423388948615282762)) (node (lf 3195149) (lf 104457765650454) (lf 3195149) (lf 3195149))) (node (node (lf 101715094446217) (lf 1117009263874179112) (lf 101715094446217) (lf 101715094446217)) (node (lf 55531042086981) (lf 9371972930014716657754) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490641) (lf 138001460691006) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211601) (lf 101166211170342) (lf 3211601) (lf 3211601))) (node (node (lf 94569074278532) (lf 8486511174787770613804) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 1130488178260787212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 792708304429383688) (lf 7315497005) (lf 7315497005)) (node (lf 1116987274916986924) (lf 882802289893998640) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 79791760605869320014209030) (lf 954846689523728408) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 35737416622125) (lf 8412670166292385923136) (lf 35737416622125) (lf 35737416622125)) (node (lf 1745107) (lf 1130512368456482842) (lf 1745107) (lf 1745107)) (node (lf 2105565) (lf 90169885769748) (lf 2105565) (lf 2105565))) (node (node (lf 5436088337) (lf 8486529178191163850776) (lf 5436088337) (lf 5436088337)) (node (lf 140200686117047) (lf 9371900864724097204300) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321741) (lf 1130534359494672422) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 12348751894) (lf 3211543) (lf 3211543))) (node (node (lf 12684845205) (lf 1144039658134208552) (lf 12684845205) (lf 12684845205)) (node (lf 7822338331541218279556) (lf 9372063005305799114848) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59380406698052) (lf 1130517868967493702) (lf 59380406698052) (lf 59380406698052)) (node (lf 3309935) (lf 114361558663248) (lf 3309935) (lf 3309935))) (node (node (lf 819750800901554310) (lf 8043645207327418089526) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 1130514566540247052) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 90169081004040) (lf 140203773452463) (lf 140203773452463)) (node (lf 1035933476472012864) (lf 111063023157322) (lf 1035933476472012864) (lf 1035933476472012864)))))) (node (node (node (node (node (lf 155653) (lf 1144019866924613643) (lf 7305793463174249873470) (lf 155653)) (node (lf 26940786663433) (lf 9150449851752004452406) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082829) (lf 1130525561656688652) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040730801) (lf 7231871349203642138632) (lf 16040730801) (lf 16040730801))) (node (node (lf 900799099506311300) (lf 1116976278524985368) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416572945) (lf 8412697187890150195264) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728707) (lf 1130534358689366042) (lf 1728707) (lf 1728707)) (node (lf 1153058959936684220) (lf 909808493555531796) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 11879456905) (lf 9150620972045170425880) (lf 11879456905) (lf 11879456905)) (node (lf 864796144030826654) (lf 9150566957436944203852) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810651) (lf 1103489672254357546) (lf 1810651) (lf 1810651)) (node (lf 3162395) (lf 936856480001851414) (lf 3162395) (lf 3162395))) (node (node (lf 103364428988556) (lf 1144050653250650152) (lf 103364428988556) (lf 103364428988556)) (node (lf 1630279) (lf 1144039658134257764) (lf 1630279) (lf 1630279)) (node (lf 15369789637) (lf 1103496271471706186) (lf 15369789637) (lf 15369789637)) (node (lf 83571943604235) (lf 891820489365307460) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1597573) (lf 1008918476045942860) (lf 1071971067906162768) (lf 1597573)) (node (lf 26941055131661) (lf 9150503894947532996662) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 138001058529300) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 855758701897170952) (lf 2023635) (lf 2023635))) (node (node (lf 9887797121270329483274) (lf 8264961083723387158552) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1499191) (lf 9372062987713613070400) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 16442392608) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249067257) (lf 7453232284685629177876) (lf 17249067257) (lf 17249067257))) (node (node (lf 5704458261) (lf 1026920777309929512) (lf 5704458261) (lf 5704458261)) (node (lf 869299194305118384) (lf 8486484175180238897236) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321435) (lf 1103492971191943216) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 96768029491232) (lf 3162411) (lf 3162411))) (node (node (lf 6375858207) (lf 8043681230626878980140) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 134701181370376) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 7305541231908302716936) (lf 131407143297191) (lf 131407143297191)) (node (lf 1116976279532273688) (lf 909828290939273254) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1409392645) (lf 119856096428122) (lf 1409392645) (lf 1409392645)) (node (lf 846773498580123788) (lf 8486511180285328752694) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712209) (lf 137999849668630) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 1071931485487562760) (lf 8523800679) (lf 8523800679))) (node (node (lf 647199) (lf 8412616101106624823320) (lf 647199) (lf 647199)) (node (lf 106115288719513) (lf 8265123239698251857992) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526426865689) (lf 134703463301190) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 882786896731209748) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 981896874993221672) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624729795) (lf 1117009263874359380) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161129118) (lf 138002669437008) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162439) (lf 104465953177632) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 8486457131592242069548) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 1103492968507588616) (lf 14027399365) (lf 14027399365)) (node (lf 61030076604459) (lf 792708304429301768) (lf 61030076604459) (lf 61030076604459)) (node (lf 819749699509993516) (lf 909828291207708714) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 319495) (lf 1144039659006836836) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 8265042170506912530496) (lf 12819243183) (lf 12819243183)) (node (lf 15101206733) (lf 138004682096662) (lf 15101206733) (lf 15101206733)) (node (lf 8121139288) (lf 891802895568650252) (lf 8121139288) (lf 8121139288))) (node (node (lf 1695919) (lf 9150539907251877609496) (lf 1695919) (lf 1695919)) (node (lf 1548461) (lf 9150620998433449492552) (lf 1548461) (lf 1548461)) (node (lf 122610245066907) (lf 1103489671985922086) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 12349374486) (lf 3162383) (lf 3162383))) (node (node (lf 12349284488) (lf 119853881704488) (lf 12349284488) (lf 12349284488)) (node (lf 125907840311491) (lf 1144034160576118874) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 1103492972534120516) (lf 6913040483) (lf 6913040483)) (node (lf 3178841) (lf 891806195714146346) (lf 3178841) (lf 3178841))) (node (node (lf 125355869642884) (lf 1026915280154820652) (lf 125355869642884) (lf 125355869642884)) (node (lf 8043708269824413548682) (lf 1103473177566429196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324271) (lf 909801896485847048) (lf 69826438324271) (lf 69826438324271)) (node (lf 981884783385329718) (lf 936853188446388286) (lf 981884783385329718) (lf 981884783385329718))))) (node (node (node (node (lf 548871) (lf 954873081494143048) (lf 891817185730150462) (lf 548871)) (node (lf 1400875) (lf 8265042165009354391606) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 137998641578004) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248690353) (lf 747672310840082440) (lf 17248690353) (lf 17248690353))) (node (node (lf 106507) (lf 7822194189957278826520) (lf 106507) (lf 106507)) (node (lf 11215908654132681310224) (lf 8412724209487914467392) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1744981) (lf 138000118136864) (lf 1744981) (lf 1744981)) (node (lf 69826975096895) (lf 101165002129428) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1204243) (lf 9372062965723380514840) (lf 1204243) (lf 1204243)) (node (lf 9371810785588483047582) (lf 9371954907919625748556) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14832804045) (lf 1103496269324222506) (lf 14832804045) (lf 14832804045)) (node (lf 3326235) (lf 999907975236206614) (lf 3326235) (lf 3326235))) (node (node (lf 990895282450497676) (lf 9371765739143089799212) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12027736546106405347334) (lf 9372063008604333998182) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1892455) (lf 1130525565817438282) (lf 1892455) (lf 1892455)) (node (lf 83565568262155) (lf 108862657724486) (lf 83565568262155) (lf 83565568262155)))) (node (node (node (lf 1597575) (lf 981901276059746388) (lf 1597575) (lf 1597575)) (node (lf 59376849494058) (lf 8412670160794827784246) (lf 59376849494058) (lf 59376849494058)) (node (lf 7449862223) (lf 1130514567077117972) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 7674728314962298044424) (lf 2056371) (lf 2056371))) (node (node (lf 13758505101) (lf 9371765728147973521432) (lf 13758505101) (lf 13758505101)) (node (lf 64875347238950) (lf 8412634141893413404744) (lf 64875347238950) (lf 64875347238950)) (node (lf 16577716423) (lf 134701315817510) (lf 16577716423) (lf 16577716423)) (node (lf 2105593) (lf 7231889370199221420052) (lf 2105593) (lf 2105593))) (node (node (lf 14295408787) (lf 1026926274868150312) (lf 14295408787) (lf 14295408787)) (node (lf 1153027620231119024) (lf 8412724220483030745172) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321423) (lf 134701986283568) (lf 15101321423) (lf 15101321423)) (node (lf 3211569) (lf 108862657576992) (lf 3211569) (lf 3211569))) (node (node (lf 122058542669978) (lf 900814490588217388) (lf 122058542669978) (lf 122058542669978)) (node (lf 48933703852101) (lf 1103475376321282056) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504023753) (lf 666607513118081032) (lf 15504023753) (lf 15504023753)) (node (lf 100064618266664) (lf 1071957877524906022) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 10000343173) (lf 1144034161448697946) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 8486529194683838267446) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 16845832214) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 7231790286609372577804) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 9371846792941266337816) (lf 1187975) (lf 1187975)) (node (lf 105565532897432) (lf 9150566955237920948296) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526426767385) (lf 134704134389840) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178761) (lf 8191246162823429537812) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233367) (lf 1117004865827602472) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235375299) (lf 8486511200076538052698) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 134706147819630) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293511) (lf 891820483057057824) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 8265123224305089069100) (lf 12013854883) (lf 12013854883)) (node (lf 936859236700815496) (lf 134699301928968) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 486447590205374506) (lf 891787497707847688) (lf 486447590205374506) (lf 486447590205374506)) (node (lf 1008900883591462956) (lf 7453340383171314171946) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 1630343) (lf 1144040757645852683) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 9150485886046581620800) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 1130494776270176282) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056411) (lf 7305703363693911605260) (lf 2056411) (lf 2056411))) (node (node (lf 2214731789) (lf 9150566928849641881624) (lf 2214731789) (lf 2214731789)) (node (lf 8523358271) (lf 9372062992111659581512) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956933029609626) (lf 1103492970520854566) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 91265370996758) (lf 3293455) (lf 3293455))) (node (node (lf 6107127827) (lf 1035951066443415592) (lf 6107127827) (lf 6107127827)) (node (lf 125908377215173) (lf 9150612004428334268512) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 134703328460868) (lf 15504023779) (lf 15504023779)) (node (lf 3244383) (lf 882802294994272304) (lf 3244383) (lf 3244383))) (node (node (lf 56628540153895) (lf 9150620983040286703660) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982089117834) (lf 1130500272888872972) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503584176538449985582) (lf 765702105733611528) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 100064618692662) (lf 891820490707484740) (lf 100064618692662) (lf 100064618692662))))) (node (node (node (node (lf 286739) (lf 1035937874518523976) (lf 8191246189211708604484) (lf 286739)) (node (lf 7181033515) (lf 9150485880549023481910) (lf 7181033515) (lf 7181033515)) (node (lf 990904631520952460) (lf 134701181468692) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811091) (lf 7305703361494888349704) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 8486276976612030644248) (lf 1155211) (lf 1155211)) (node (lf 106114751766673) (lf 1026926275271098432) (lf 106114751766673) (lf 106114751766673)) (node (lf 414379549934632980) (lf 138001460477984) (lf 414379549934632980) (lf 414379549934632980)) (node (lf 69826907979838) (lf 1071938082556870676) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 5570224147) (lf 94565113888808) (lf 5570224147) (lf 5570224147)) (node (lf 4362584112) (lf 9371972922318135263308) (lf 4362584112) (lf 4362584112)) (node (lf 53332690034767) (lf 1130525563669954602) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277089) (lf 90170288963610) (lf 3277089) (lf 3277089))) (node (node (lf 2214846487) (lf 8265006130714777223212) (lf 2214846487) (lf 2214846487)) (node (lf 15503794375) (lf 1103463281693196296) (lf 15503794375) (lf 15503794375)) (node (lf 531485236082262054) (lf 1103512764549021776) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 900803497418096664) (lf 828755801064947750) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1335443) (lf 1117009264881107028) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 9371900852629469298742) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 137998642118676) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 7674737322161552801800) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13758734477) (lf 8412580072309605793816) (lf 13758734477) (lf 13758734477)) (node (lf 105015777091751) (lf 9371864833728054919240) (lf 105015777091751) (lf 105015777091751)) (node (lf 16510501062) (lf 134701986906160) (lf 16510501062) (lf 16510501062)) (node (lf 2105537) (lf 8781442893991406600212) (lf 2105537) (lf 2105537))) (node (node (lf 14295408773) (lf 981894675969933352) (lf 14295408773) (lf 14295408773)) (node (lf 5033730115) (lf 9371954912317672259668) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862815) (lf 134702926594110) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277119) (lf 101166210138144) (lf 3277119) (lf 3277119))) (node (node (lf 10625612834976808763408) (lf 8265060173910305767468) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 396360752573235268) (lf 134702523547656) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 2040037) (lf 828743704423596040) (lf 2040037) (lf 2040037)) (node (lf 123154362794024) (lf 7674728331454972461094) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 11074117765) (lf 1035951068926492768) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 1035927976967716918) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632368042000) (lf 134703462531094) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2089207) (lf 882782497342144524) (lf 2089207) (lf 2089207))) (node (node (lf 1302667) (lf 8486421091800106762264) (lf 1302667) (lf 1302667)) (node (lf 1116998273120780440) (lf 1008916274808094792) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 52232909905995) (lf 138003608797278) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293449) (lf 891797393312530454) (lf 3293449) (lf 3293449))) (node (node (lf 48929945329673) (lf 1026937269984591912) (lf 48929945329673) (lf 48929945329673)) (node (lf 46734412161093) (lf 8486529214475047567450) (lf 46734412161093) (lf 46734412161093)) (node (lf 436900847076180000) (lf 1130514569895690302) (lf 436900847076180000) (lf 436900847076180000)) (node (lf 3293515) (lf 108857557303328) (lf 3293515) (lf 3293515))) (node (node (lf 8338730055520019054755) (lf 9150566939844758159404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 1130534357481406472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742765) (lf 8191047997842755108872) (lf 7315742765) (lf 7315742765)) (node (lf 94567060553772) (lf 891813893100847152) (lf 94567060553772) (lf 94567060553772)))) (node (node (node (lf 79790579942186610048679940) (lf 1144050653854679160) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8781505959783715651750) (lf 9150503900445091135552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 138001058578458) (lf 1728595) (lf 1728595)) (node (lf 2056413) (lf 7305766414088694906892) (lf 2056413) (lf 2056413))) (node (node (lf 3288473609) (lf 1008889886529028120) (lf 3288473609) (lf 3288473609)) (node (lf 96114251527134608588390430) (lf 8486457149184428113996) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6241869909) (lf 134701315194918) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 96762929217558) (lf 3227925) (lf 3227925))) (node (node (lf 14698111123) (lf 1035953265466703912) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311429) (lf 9371981940512506298464) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 1103492972668338246) (lf 15504007331) (lf 15504007331)) (node (lf 3162479) (lf 104465954013246) (lf 3162479) (lf 3162479))) (node (node (lf 88859811120685952419553286) (lf 9372062976718496792620) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928551710789) (lf 1103490769752735756) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718415) (lf 882795696045457416) (lf 17114718415) (lf 17114718415)) (node (lf 900825487650652224) (lf 936857586492899398) (lf 900825487650652224) (lf 900825487650652224))))) (node (node (node (node (lf 1106053) (lf 1144024265575612488) (lf 1071964470836396100) (lf 1106053)) (node (lf 95669055742090) (lf 8265060179407863906358) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465223) (lf 1130496974890811412) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 891813890416492552) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 7379517368183718068248) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 9150620994035402981440) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 138001997414432) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445881521099734106334) (lf 6494001592850987663380) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12013756563) (lf 900819985864507432) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 1144026463994724428) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 1130507971886301232) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 999900282681540634) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 9150449846254446313516) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 1103466580228128776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 1130534363252768862) (lf 16040911047) (lf 16040911047)) (node (lf 1008889888475185176) (lf 792724799788285990) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1089541) (lf 1008926172627337306) (lf 1089541) (lf 1089541)) (node (lf 103915728511117) (lf 981884781439172662) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 137999044263958) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 909801897425715208) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 9371810764144247308312) (lf 647185) (lf 647185)) (node (lf 1107989974287311026) (lf 8486457146985404858440) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 66526963769429) (lf 134702926430270) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 855765298966937620) (lf 3195139) (lf 3195139))) (node (node (lf 10256632912558071889926) (lf 109958276907048) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13356277955) (lf 9371972926716181774420) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 138001998348358) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195205) (lf 891806189405683744) (lf 3195205) (lf 3195205))) (node (node (lf 87046201075363972919787536) (lf 9371864818334892130348) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 110514274869385) (lf 1103489669972656136) (lf 110514274869385) (lf 110514274869385)) (node (lf 136354878750920) (lf 666607517547266056) (lf 136354878750920) (lf 136354878750920)) (node (lf 126450682626059) (lf 909818390100131878) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 13221798021) (lf 1144037459983581280) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 1144014369366818870) (lf 7449468967) (lf 7449468967)) (node (lf 14027448521) (lf 138002668584982) (lf 14027448521) (lf 14027448521)) (node (lf 2023607) (lf 90169348980748) (lf 2023607) (lf 2023607))) (node (node (lf 1433735) (lf 8043735262827291246616) (lf 1433735) (lf 1433735)) (node (lf 507930) (lf 1026930673317609544) (lf 507930) (lf 507930)) (node (lf 423388948615282714) (lf 1130500274633703462) (lf 423388948615282714) (lf 423388948615282714)) (node (lf 3244301) (lf 108856349032470) (lf 3244301) (lf 3244301))) (node (node (lf 101165338624136) (lf 1144030862041055272) (lf 101165338624136) (lf 101165338624136)) (node (lf 97926090784102505085681668) (lf 1035947768177016922) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942032) (lf 1130525565012131902) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244369) (lf 882796797436133414) (lf 3244369) (lf 3244369))) (node (node (lf 125355869642914) (lf 1008900881645305900) (lf 125355869642914) (lf 125355869642914)) (node (lf 113813212455107) (lf 134699569905676) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 101164196823048) (lf 1957999) (lf 1957999)) (node (lf 864791188308672523) (lf 7674737344151785357360) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 110511187370117) (lf 1008889885857480728) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737416622121) (lf 8486457142587358347328) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 1130514567479771162) (lf 14698586323) (lf 14698586323)) (node (lf 2105533) (lf 747678904554274836) (lf 2105533) (lf 2105533))) (node (node (lf 5436219409) (lf 1026904285038542872) (lf 5436219409) (lf 5436219409)) (node (lf 140200686117039) (lf 8265123241897275113548) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241820749) (lf 1130500274902138922) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 891817184522125334) (lf 3227927) (lf 3227927))) (node (node (lf 12684845197) (lf 126450951569448) (lf 12684845197) (lf 12684845197)) (node (lf 8412634141899923931268) (lf 1035953265735155812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7248584802) (lf 134703462678598) (lf 7248584802) (lf 7248584802)) (node (lf 3342703) (lf 12349374552) (lf 3342703) (lf 3342703))) (node (node (lf 1035923583015338118) (lf 8265006136212335362102) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 3984911093423145517068) (lf 1103496267310956556) (lf 3984911093423145517068) (lf 3984911093423145517068)) (node (lf 1144045712428351662) (lf 1071946880395362312) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 1035933476740448320) (lf 114361558040656) (lf 1035933476740448320) (lf 1035933476740448320)))))) (node (node (node (node (node (lf 286725) (lf 918844284475113544) (lf 7674728344649111994430) (lf 286725)) (node (lf 3221561382) (lf 9371810780636921724982) (lf 3221561382) (lf 3221561382)) (node (lf 112713566560397) (lf 1103512759985618956) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105553) (lf 7305658325498614562824) (lf 2105553) (lf 2105553))) (node (node (lf 900803497552822404) (lf 1143997876691861528) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91880723694654925561987088) (lf 8486484164185122619456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728659) (lf 16443015200) (lf 1728659) (lf 1728659)) (node (lf 2089087) (lf 81369766215700) (lf 2089087) (lf 2089087))) (node (node (lf 14026940553) (lf 9371981900930087698456) (lf 14026940553) (lf 14026940553)) (node (lf 1144019871287656622) (lf 8412724216084984234060) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101305045) (lf 1130511270018580522) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 107758045659158) (lf 3195163) (lf 3195163))) (node (node (lf 120956615032972) (lf 7379517379178834346028) (lf 120956615032972) (lf 120956615032972)) (node (lf 56630151028807) (lf 9372063007504822370404) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789605) (lf 1130517869235929162) (lf 15369789605) (lf 15369789605)) (node (lf 123154362793995) (lf 936856485639094340) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1138823) (lf 112159515033676) (lf 1138823) (lf 1138823)) (node (lf 59926672416811) (lf 9371864823832450269238) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 1130507970007253012) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 8191210127429340741640) (lf 2023603) (lf 2023603))) (node (node (lf 9887797121270329483268) (lf 8412535036313332006936) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638307581975) (lf 7822338331533634011208) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 16845045792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105599) (lf 747678907909849108) (lf 2105599) (lf 2105599))) (node (node (lf 10182981044251920580612) (lf 100062672109608) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9445602264933595545776) (lf 981901274113589332) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025195727) (lf 1130514568956166192) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 12349374496) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 8265042159511796252716) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 137999716253704) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 7453115184498247565320) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1143997877296545816) (lf 936849888703545382) (lf 1143997877296545816) (lf 1143997877296545816)))) (node (node (node (lf 4630618117) (lf 1117012563415990362) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 1008906379203444790) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 138000118136854) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800631) (lf 8781650052977196253192) (lf 8523800631) (lf 8523800631))) (node (node (lf 647215) (lf 8486403077401597247512) (lf 647215) (lf 647215)) (node (lf 136902151184567) (lf 8412697192288196706376) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 138001998184518) (lf 66526963769417) (lf 66526963769417)) (node (lf 3285391) (lf 8781532965983954173972) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 1008918473160097832) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161600707) (lf 1144030862041235540) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 16443179096) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 108863999754272) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 954857686116761644) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 1130514566271811592) (lf 114912455598217) (lf 114912455598217)) (node (lf 58830516477995) (lf 101164196741128) (lf 58830516477995) (lf 58830516477995)) (node (lf 900814492534374444) (lf 101166478983210) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 581639) (lf 1117019160485757030) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 8412616123096857378880) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 137999044313114) (lf 123709085556881) (lf 123709085556881)) (node (lf 991320) (lf 90169349439500) (lf 991320) (lf 991320))) (node (node (lf 7600842271574581133446) (lf 9371900836136794882072) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1564735) (lf 9371981927318366765128) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1130511269750145062) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 11006574614) (lf 3211535) (lf 3211535))) (node (node (lf 101165338624136) (lf 1117012562409111592) (lf 101165338624136) (lf 101165338624136)) (node (lf 125908377182403) (lf 9372063002007264231514) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 1130514570298343492) (lf 7181475939) (lf 7181475939)) (node (lf 3227993) (lf 909820594223661098) (lf 3227993) (lf 3227993))) (node (node (lf 1368103) (lf 9150611975841031946284) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 1130494775330652172) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438291535) (lf 936823494652723208) (lf 69826438291535) (lf 69826438291535)) (node (lf 1008906381149601846) (lf 104465953390654) (lf 1008906381149601846) (lf 1008906381149601846))))) (node (node (node (node (lf 155659) (lf 1008916276754251848) (lf 936853182003937342) (lf 155659)) (node (lf 25841543503907) (lf 8412616117599299239990) (lf 25841543503907) (lf 25841543503907)) (node (lf 990906280989769924) (lf 1130488178797658132) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140753461969072) (lf 8191102041038283653128) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 221195) (lf 8043555118842196099096) (lf 221195) (lf 221195)) (node (lf 106114751783085) (lf 1008911876761583680) (lf 106114751783085) (lf 106114751783085)) (node (lf 51132995625029) (lf 138000520839200) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826438225983) (lf 891794094777696276) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 900814488306286632) (lf 1543675923) (lf 1543675923)) (node (lf 1144019320927797406) (lf 8486529206778466173004) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1810645) (lf 1130517867088445482) (lf 1810645) (lf 1810645)) (node (lf 3178785) (lf 936859778536783894) (lf 3178785) (lf 3178785))) (node (node (lf 120958896734348) (lf 7379562415175108132908) (lf 120958896734348) (lf 120958896734348)) (node (lf 12027736546106338197510) (lf 1144050653250650218) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808365639) (lf 1130534361910591562) (lf 61029808365639) (lf 61029808365639)) (node (lf 774702708119928856) (lf 114360215863376) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 1204363) (lf 1008922873824018516) (lf 1204363) (lf 1204363)) (node (lf 59376648142860) (lf 8486457137089800208438) (lf 59376648142860) (lf 59376648142860)) (node (lf 14027448523) (lf 1103496267847827476) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 882780299661443080) (lf 1859795) (lf 1859795))) (node (node (lf 112711552868493) (lf 7822284261949826400280) (lf 112711552868493) (lf 112711552868493)) (node (lf 64875347238934) (lf 8486421118188385828936) (lf 64875347238934) (lf 64875347238934)) (node (lf 135254830104774) (lf 137999850700838) (lf 135254830104774) (lf 135254830104774)) (node (lf 17249018081) (lf 7231916391796985692180) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268876933) (lf 105560230330408) (lf 10268876933) (lf 10268876933)) (node (lf 1153027620096901296) (lf 8486511196778003169364) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17114603743) (lf 138000521166896) (lf 17114603743) (lf 17114603743)) (node (lf 3244337) (lf 11006574624) (lf 3244337) (lf 3244337))) (node (node (lf 35736342749209) (lf 9150485875051465343020) (lf 35736342749209) (lf 35736342749209)) (node (lf 44535120437257) (lf 1130496974085505032) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040039) (lf 666607513789169672) (lf 2040039) (lf 2040039)) (node (lf 109960223064104) (lf 7305766428382346068006) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 11074084997) (lf 1026943869403299936) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 1026920777712959542) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 138001460477974) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2040055) (lf 7453151215494289850380) (lf 2040055) (lf 2040055))) (node (node (lf 1302673) (lf 7822338305145354944536) (lf 1302673) (lf 1302673)) (node (lf 136352328261814) (lf 9371927884122838220872) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691792317210304249880) (lf 138002669273168) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211529) (lf 8781559987581718446100) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346057) (lf 1144026463994478632) (lf 48929945346057) (lf 48929945346057)) (node (lf 8338874188302428700867) (lf 1008926170412744794) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 138004682702958) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342663) (lf 936856480001851424) (lf 3342663) (lf 3342663))) (node (node (lf 15235080355) (lf 8412697176895033917484) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 137997836812296) (lf 1663051) (lf 1663051)) (node (lf 495454789460115498) (lf 74772696449032) (lf 495454789460115498) (lf 495454789460115498)) (node (lf 1008900883859898412) (lf 7674737340853250474026) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 1122313) (lf 136348770959466) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 7822338327135587500096) (lf 12819226791) (lf 12819226791)) (node (lf 14027399313) (lf 1130496975293464602) (lf 14027399313) (lf 14027399313)) (node (lf 893021) (lf 882806691430170636) (lf 893021) (lf 893021))) (node (node (lf 3288473613) (lf 9371927857734559154200) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956087) (lf 8043735291414593568844) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224362949183415074970) (lf 1130514568285077542) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326223) (lf 891806189405683734) (lf 3326223) (lf 3326223))) (node (node (lf 10404368998033136959498) (lf 123152416636968) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111478853765) (lf 9371972933313251541088) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 1130525565414785092) (lf 15369789635) (lf 15369789635)) (node (lf 3277151) (lf 891809494249029680) (lf 3277151) (lf 3277151))) (node (node (lf 88858040197222780681601030) (lf 9371981911925203976236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 134702523580428) (lf 1679437) (lf 1679437)) (node (lf 13503584176538181550126) (lf 792723703497883656) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 1116992772206690358) (lf 909834889216999492) (lf 1116992772206690358) (lf 1116992772206690358))))) (node (node (node (node (lf 548883) (lf 109960223342664) (lf 8781541999571487998020) (lf 548883)) (node (lf 90068884478223274941366282) (lf 9371846809433940754486) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990906280989720716) (lf 137999716352020) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7919648850) (lf 792708307113869320) (lf 7919648850) (lf 7919648850))) (node (node (lf 1269899) (lf 774702705905336344) (lf 1269899) (lf 1269899)) (node (lf 12953460909) (lf 9150611986836148224064) (lf 12953460909) (lf 12953460909)) (node (lf 396363501956268052) (lf 134703328296992) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 69826371108926) (lf 936838892379308052) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 10403094675) (lf 1116987273641295912) (lf 10403094675) (lf 10403094675)) (node (lf 4362584096) (lf 9150621000632472748108) (lf 4362584096) (lf 4362584096)) (node (lf 69825498701915) (lf 1103512761998884906) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293473) (lf 828753601236353050) (lf 3293473) (lf 3293473))) (node (node (lf 4228128799) (lf 8412580083304722071596) (lf 4228128799) (lf 4228128799)) (node (lf 13893165251) (lf 1130484879457419272) (lf 13893165251) (lf 13893165251)) (node (lf 531481387455791142) (lf 1130534362313244752) (lf 531481387455791142) (lf 531481387455791142)) (node (lf 918817895927611416) (lf 7453250308979743342630) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 1597587) (lf 1117009265149542484) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 8265123229802647207990) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1130525562193559572) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 891787498916200456) (lf 2040053) (lf 2040053))) (node (node (lf 7527046280383705464964) (lf 8486367048604578218008) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802505339063) (lf 8043735289215570313288) (lf 135802505339063) (lf 135802505339063)) (node (lf 16510599366) (lf 138000521789488) (lf 16510599366) (lf 16510599366)) (node (lf 17248821441) (lf 855785094202769428) (lf 17248821441) (lf 17248821441))) (node (node (lf 954846693886673028) (lf 1008916274136809512) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5033746499) (lf 8486529211176512684116) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 138001461477438) (lf 14967070927) (lf 14967070927)) (node (lf 3309887) (lf 891803990382395424) (lf 3309887) (lf 3309887))) (node (node (lf 10625756950164884619280) (lf 8412634126500250615852) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 396360752573218824) (lf 138001058430984) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 1876169) (lf 7010429355525432049672) (lf 1876169) (lf 1876169)) (node (lf 125353386082344) (lf 882796792335859750) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 13221601413) (lf 1117015861950873696) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 9150620988537844842550) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 138001997414422) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783927) (lf 891789696731103244) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433739) (lf 918817893981454360) (lf 1433739) (lf 1433739)) (node (lf 136352328261784) (lf 9150593976835685220424) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232909840411) (lf 134706147655790) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 96760244731926) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233353) (lf 1035944469373550632) (lf 48930482233353) (lf 48930482233353)) (node (lf 55530505183301) (lf 1026940568922259546) (lf 55530505183301) (lf 55530505183301)) (node (lf 436899747296051232) (lf 1130517868430622782) (lf 436899747296051232) (lf 436899747296051232)) (node (lf 3342667) (lf 111056580591648) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565667) (lf 9371927868729675431980) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 1103463281961631756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 90169080545288) (lf 7315693645) (lf 7315693645)) (node (lf 94567328989228) (lf 101166881636400) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 79791760533807327459983364) (lf 774702701744554008) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 8043735284817523802176) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1130507970409906202) (lf 6107603027) (lf 6107603027)) (node (lf 2056381) (lf 7674737324360576057356) (lf 2056381) (lf 2056381))) (node (node (lf 5435957257) (lf 9150593950447406153752) (lf 5435957257) (lf 5435957257)) (node (lf 106115691372719) (lf 954875278302806092) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241869901) (lf 137999850078246) (lf 6241869901) (lf 6241869901)) (node (lf 3277077) (lf 104465953177622) (lf 3277077) (lf 3277077))) (node (node (lf 981871590588432522) (lf 125351439925288) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182341) (lf 1117015860944126048) (lf 125908377182341) (lf 125908377182341)) (node (lf 1035953273856082082) (lf 1130514570432561222) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244399) (lf 107764488896580) (lf 3244399) (lf 3244399))) (node (node (lf 88859811120685952352403462) (lf 7527136373262611120182) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 1130512367516958732) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 891802895300214792) (lf 17114718383) (lf 17114718383)) (node (lf 1008911876090232839) (lf 108863999901766) (lf 1008911876090232839) (lf 1008911876090232839))))) (node (node (node (node (lf 1138821) (lf 1144024265844047944) (lf 936857580050448454) (lf 1138821)) (node (lf 94569476931722) (lf 8412634131997808754742) (lf 94569476931722) (lf 94569476931722)) (node (lf 6376005711) (lf 1103478675661520916) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 936849886690279432) (lf 2007219) (lf 2007219))) (node (node (lf 9887652990688889487364) (lf 7527091320773662916632) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388643) (lf 9371981922920320254016) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 138002265882656) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445881521099734106302) (lf 828753600833699860) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14161240211) (lf 954863182198259752) (lf 14161240211) (lf 14161240211)) (node (lf 141300197744825) (lf 9372062994310682837068) (lf 141300197744825) (lf 141300197744825)) (node (lf 105785658228184424664121374) (lf 1103489672657010736) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227943) (lf 1071957876719599642) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 9371810775139363586092) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 1130488177992351752) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 630578716770140168) (lf 16040911015) (lf 16040911015)) (node (lf 1026904287253135384) (lf 855785095410728998) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 872488965) (lf 1026940571136852058) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 9150566945342316298294) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 16844587030) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 8191264170624869285896) (lf 8523817079) (lf 8523817079))) (node (node (lf 385035) (lf 7527172385566955733016) (lf 385035) (lf 385035)) (node (lf 1107986675685277862) (lf 954873079279550536) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332287332377) (lf 138001461313598) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 7305793440084505690132) (lf 3219847) (lf 3219847))) (node (node (lf 10256632915856673923078) (lf 1117002666804314152) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 13624713411) (lf 1035944469642133588) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612319) (lf 134703731900490) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227973) (lf 909820588183601184) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 8043735273822407524396) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 1130511267736879112) (lf 14027399367) (lf 14027399367)) (node (lf 61030211084331) (lf 74768938352648) (lf 61030211084331) (lf 61030211084331)) (node (lf 126453166161960) (lf 936839987864404006) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 1105927) (lf 1035953265466703879) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 9372062982216054931510) (lf 7449600047) (lf 7449600047)) (node (lf 15101206735) (lf 16442392598) (lf 15101206735) (lf 15101206735)) (node (lf 2039929) (lf 891789696731185164) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 8265096191712208519192) (lf 1695879) (lf 1695879)) (node (lf 344090) (lf 9150611991234194735176) (lf 344090) (lf 344090)) (node (lf 423388948615217178) (lf 134702523793446) (lf 423388948615217178) (lf 423388948615217178)) (node (lf 3260685) (lf 5905842198) (lf 3260685) (lf 3260685))) (node (node (lf 10268868744) (lf 1008926169741606952) (lf 10268868744) (lf 10268868744)) (node (lf 97926681079912863791333380) (lf 9150621008329054142554) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589668572) (lf 1130534361105285182) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260753) (lf 891803996690890790) (lf 3260753) (lf 3260753))) (node (node (lf 1026915284114751620) (lf 9150593961442522431532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 137998104789004) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324327) (lf 855758700152094728) (lf 69826438324327) (lf 69826438324327)) (node (lf 900819990092513334) (lf 891809489148756016) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 110511187435657) (lf 1026904284635398168) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416605737) (lf 954868681233039424) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916739) (lf 1130517866014703642) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 765693303332192276) (lf 2007261) (lf 2007261))) (node (node (lf 9731940489) (lf 9150611964845915668504) (lf 9731940489) (lf 9731940489)) (node (lf 140200686117023) (lf 8412697194487219961932) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305051) (lf 134702523826218) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 104459510726678) (lf 3277079) (lf 3277079))) (node (node (lf 14832328845) (lf 1117019159478976552) (lf 14832328845) (lf 14832328845)) (node (lf 8412670170696942895236) (lf 9150621013826612281444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778798148) (lf 1130525565549002822) (lf 6778798148) (lf 6778798148)) (node (lf 3252619) (lf 122058140057694) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981061849222) (lf 8412580088802280210486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 3984911095072614285324) (lf 1130517865075179532) (lf 3984911095072614285324) (lf 3984911095072614285324)) (node (lf 2105583) (lf 6494001586253917896712) (lf 2105583) (lf 2105583)) (node (lf 105560230330375) (lf 1071971072872398928) (lf 105560230330375) (lf 105560230330375)))))))
set_option maxRecDepth 524288 in
private def p40455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc7415f50b1849e019433580c921f21ba418886c3060e1c7c15281ee9a9f442c8798d4f044619ac11b823b00aa34646998091049a432406d81910356069c6ce8c65190a32ac876806301f2032437486c30e3e42c467d90ff21f243f488ec311054a0c1a87fc20517aa02040a19136a16301ac13781c3216207ea87dc19b02714326655910b1a9e08ec699866d0cd643fc07c911f01ba03941378cfb00ca44745ea914d028644841528c651b36432409c86f90d761c3c0db85470a9a43ea890d11f01ba09bc67d911d17aa45340a180652216353c11d8d3301f243fc3358307062206d4632870f21921aec37c813aa23b442c6a782371a32447c1378cfb047634cc126866b223a0c1c1889120a23b442c6a7823b1a66081411b8d1903820934152911d18c94536885805521e602028a5c28720de07ba88fd10b1a9e08ec69982371a32015487986770ce619ac187830b065e0b1488f8bd5229301a4040510b8cee19d48859147834e062a885cd4f22860994335910b061545160a181b4a28719dc8a0c24504920264135913ca1e7353c33b866b0196033c068830b052a43cc122913f849244f60e28220a1e7353c067866b01a20c2c14a8d330622437c06980cb044619dc339866d015e040c07f83e91b2e32ac1978bd51b1e43fc15a8061012633ec127820521e542e63c087448ea71074033819f01921c2e37486c30e920e22363c7830dcd00360b787070e161afc36386e70ea6032400683d49a9f42e46a7513b8d7644e638781b6a26f044c0319128a1ab19dc339866b21a944d6335830b01ce0c4420c9133836a0324898d0f50e1d446e316862100d60afc87450b9a202346433590b900d2036c06e8bd506160c74655911f1a6542e6335911b217234cc18e830b225f033c14e50b9a202346485c8cd9044a302488d8cab224a2f5488fc06101f243fc1268091223e06ac0d38d9d18ca3214876814b225b044c895c0c922531ba4893c6c30dfa04ea88fc24d0cd60c3c18582b50622319467d814b223d449602a86770cea03fc0ed8081006a056c0c49123834e430a88dd0b92202346433b86750cd60344070824b04de099467d8d33044a3364604805522360c1c1888cab22422f5404081db02b600d48618188a243447c0a58c64a23f081407c90ff036a1c5436387310519446e06891011a3242e41328d3319b20894604826f19f6070412580e1054a446c632511d80ca07bc38d86bb0d9a03d487f91190296001403a511b80aa076c01a90c3190a066c0899115195644645ea815b01014466032814b040a04e40f786ff222f1de439051158cee19d40c45113827201d4888c6f90f021b32887c711221b1e0c37950b9a172077466c510b863a353a880c0992201442620283e8a193043408990c8a0bf026c82f5107a0e612e2882c04b0101440e39180c90d921bb2880c26b043907760ee802303c943fe0ca8c648183030c06090fd838207ba87dc5451b3943e614390f781921cac87ac7810dc943ce33680fd050e1cac35d86e50192106c20e90eaa1e31514877c547037543b63368429084a43ae6c190731b1d43a633590e781b6037418750e58cd60c3c0d590e38c56188425950e182b6062286fc66b21bb033c068830ea1b7070c0fd50d980d2021a86bc06b04de070c0fe50d581a20414869c32f061542e62da90b8a1a301b419e90b6a19f0094865c03903b542e685c866b13ea16a44f68645219543360289040a19719ac4fa82e70d2543268618c84a18f03fc04250c58c8a1a4a861c66d2183025c0bb50b98cd642bc85c89b10b5a42fe4f790bd8c82198a85dc385096942e63358d9b099a130444d908f139542de3158621073a10f425950b5887a1572859c63f0d2542c615a8d4ea15f18fc33150ad8c56188425a50ab8c56188428984b2861306ac2af43078612038418350a98cd609cc2fe80e30615429e35385f10d3d429632e82c5053e0af2851c63b06d2143425050a18c7619a20e7c1cd039e18d283fc2e30a2241fa84fc0ad082d42763208660a1370b9c18b50998ca218dc35882c70cd1425e31f8664a12b072401d50938c8e1a52848c1b3062d423e31d847b0a1e04c4251508d8a1e1a12845c399069d42260f682aca10f11a430750858cd6192c34f508380b2077a840c29b0526039a83fc0ad031541f61718684a0f709a410d50798c8e0bbc1565077804200dc1bd507580d204140405049868a4122839c09b086e0d141f65071851241be38d87810e5541b633586ab20d70b84342506980da19641ce50678ef21bfa832c06d086e16861ce85998b32168431a506381b2037c01d41c9838e072431a44b18cb212c403684370739418604d8bd120bf10e41f6505d8882039a82dc50908254166311862f09651dae3c0876aa0af142420b505580d2414e1e58084a0a318dc3258668a09f01a40828084a09b01a41e48084a0971e043ac5049813610dc1f244b7896e189425850478ab615643425045978e135c5e8503d81360cfc81e5043886201b41dc833d073941060348107078e021281fc069020e0f1c041503d880210bc1f2503b8c86132c33250398a220b9434250378c56187417190358a221a12819c4f707a2136a818c26d043940be2ed822ca05b1424342502b88b611b407350298c861992240c47f090200ea813c2e905b5080e0e582690405) (ReplayFast.packedGroup 6 0x472a35fcd4f011625f435d80f900ca094c3c68baf012203248f986e70dd21bb435f86c30d921c9c3a8871f0ef6221c8f38225172602548bd51e780ca353c129809101921ba4361871f0dce1afc39381c10cd6085c2e291cb0b2607dc152917906220c1a8bdd1f70122094c339805522f62f1c2e285eb0b1a164c5e1806d0c1e040c21883bf016e0e741f7833107ad45ee33991090c1d221e0e0809100ca094c33582232286085c2e28bc7239644242c9917b223a07da3c6c09904d608741108223228608dc01a81bf23ee448c858808f173d1aee07c82050d760264135821d0442450c01580350072448c443920b011e1e340a58c3c910f19b420c8421084e10b41f68d871b1a040c0d580e68d77081407c80650cd6482490384190842109c215920d23ce1aec366920f18b2052c44385e31105483e336907323a6315c01f814b00e948363368d0b20e63422904c0910f1a052c6235207840a03e403282530cd6032437286e90d761b0c366871f23e6311c0a58075110e220c00385df03e147ce032825301921ba4361871f0dca1aec395920692fb022c0328d4f04a6003433686290c4247cc8e88ba3040a482464f90730b4e327421585930f7a25f49058c8d042643da904c06504a6024c21380c90dca1ba435d86c30e561c7c9048c8d24170264135821d0442088c0df90b0a413019412992078cd643f4152830706220a32902c66d07d2474c1f7803f0141480e0e0859303ed480603290fd03ea164c6845189a31243f28ffc77f0e3d47f6089917ca3f7311c60e8baf23f3051c09c51f7840a2e9a8fac225196547ce034806504a619ac8f88081019e034407f81070616450c5ef8ca3062244040469195044a32328f8c6770cea47be010804b2246062a8f6c71323d71dfc36851e780ca094c33586e50e360324213842b239608148d485e10bce260a8e5c66d178e41cc5e151a180ca08148e5408b801a022c8f48c4523ce0654645408b8116023c0488c6d19b6069c8d051e981f2322a8f3c00d188a018c6a791df04a6032437486c30dfa322c8f3814d19ed479e8eb91e580c604ea8f1c5c519dd47860a581b4a3bf19b4213842b23bb33bc8398ceaa2fb018c8be51d7821a044c8eb51db81fa03228ecc33f082d458607a80ef22c244245c951d7a24631b28eac0e3061d474e336809b20e60fa45fb84051af5474607c80f51745473e88080f9191947360ca819b18cd472e0208074a39333bc2c98d76a323464405151c78f061b6a87bd0f70511471615290fca38719b46368c7d0b2641cc63d51c18126019437386e90d7e1b0c383871f03e200540b751bf8e3a46f63c18726a313462438f51bb80ca46a28dcccef178e46a407a9070a36f1b943c086d8a36b19dc33a804b009a0632884c42f221145d6213842b1aed1b2e3a780c90d961bba3a6c71b0e461aec36486cd0e9a45d28d9c6e9019146c606486e50dd21aec36186cd0e9245d68ba8078a35f1dfc3a451ad8a8a12ba8d5c1bf044146a60e081f0a34f164c8d15109812a19b488451a58cee19cc335862d0c420afc1978306a3470cdc1c751a1a18609ac8cfc035044146761358220a337323c0ca8c48a30f19b4213842b228f349c8398d22984b41cc6bf400d801a450c8809147184a34028c2c6fd0271459e0868113224631ba612cd4f001a451c137806b0cee19cc3358091230e0cbc183830b054a033c0c881ab034e31346499167230a050c0a28081009a30928ccc075000a04e28cbc04f20a9465607e842122f1464e335891512321ea42f190f8a2f745ec2108bcaa3231b6c3c1872ca30f00348a38d1aa2ff01340405163813610bc073514784de19dc33a866b056a451c187400d84de01ac00681c322c600341378d4f0cee19cc335915f22fe06440d581a7065e0c1c1529186a31f462c0645183a30603228c6c77f0df9461e04a915922e6346c8c3805500d602040a1916784a631346498c7500c6044c07c813922ce462e37e91898efe1ba28c3d173189a46165db806304a603d46498c7522ce052c08991838dd646068338138a2ff09bc33b86730cd6434a8bec0c90dd21b0c37e8140a2f7094c8b0917981921bb414587338d921cca8bbd1771906068c61e51778336067c631517580120e2a8b9c08f012231ba8b0c0fd01ea2f2a006c26f0cee19cc335800d22c145b6637819b188d456e3c086f8801b0034137809522b2353c06781910356069c8ad809104b245b28b8c04b22df16c4042516d80d632dc6218c6b1912335407c842d225a050c0a2814b182e2e9c0298080a25b018c896516b80ea45a606490f5a1ea1b328b3cc4d1a96018c21680c8a2cb09bc0359163856a07ea8adc26f00d607ec15a8d00801b19dc137809522b209046a7866d004600d401c912322c6033c0718191035602dc1f683ef22b600d4891809104b2310c65b8c6b19123354665811301f200328b1c67704de19cc335916186160c3c15a832ea2b7456c623515f8cee19cc33580cf21a5330e6618ba7074a331a8aec66b122a24642ef8912a2b7323467e8c6f1a2a342c07c8253011e044c006c42d09ae00328acc1cb0441455e1dc837ca2ab16341c75153862206d28a8c66b063a0ad41834d4f9a9e33628a7c04b229b0214890c3c30969447e15283112295442e8378286a1ff0994335862d0c4243ce187830b2193)) (q (ReplayFast.packedGroup 6 0x1fb633581e514ba19b451e8a0305ce310c3f681a918c61a3c28b923318c91fb6339867714060b9c913832a83cb19cc33b8a0305ce0cac3f6924703ca31149178c4283cb491c17886770cea19ac0f68b8b031e310c339867714060b9c195805504760792925c26303f549260da9127a24e1c4a923c2a70ce619dc50182e7065609dc10352458b4612e2653c2dd0fda280c17386770ce6329c1958c3f054e322c9178c88a1eb032487a8076a4871fb433a861b0c5648dc040804f00a2129c5188125182d329e43882dd0fda280c17386770cea19cc194832b182630fc9218ba3020a329c04092318096063a653cc130cea186c339862b0596296c2518ca71462124425e84c11932291c9188a12a48721c4037814702be22a2438c871022e4906861923d8352438a919d233148d31866309239a47230fc0ab8b9aa473053c0a68ba298c33184653814b179d21c616e8a03247230f463a82cb24791fb6335887105e21fb291ec66b247a297491fd0af14b548f616e866b05e20aa43318b8ea47719dc339815b065148e616e8a0305ce19dc3398c3d246e48e45cf8069009a0204082832aa473053c64052378cd622a4178890aa2ff033c06d917ea46b154463352338cee19d4339832b0c0a1582918c3c70ac548be13190daa44b19dc33a80e1019e489414e522d8cd60c74183522b835612ca914c5630a89489e04b866d02ee19dc33a80350042045c0ed92258476063a49ec08b19b9249e37680c88ccb19ac4c186770cea19cc16e82e705da0bc4497892706520b1c1628981110618fc33284cb099a25bc49e922388d6158a910c78d031d487e1108d02a43b0c44501521b8cd627cc176899aa43331dc3168621242f0b0c5015215863a31d2501c66b14060ba41788aa2940719ac52e82ed1405484e232860ea2bb35542138d5ea1a7025c86950d5834e0c3a869c21f043a00d407090c2923300fc0208bf102f2309a3d5c2f105b91ea60a5814718251bce37987830d9d0306173866d0cd603048698d4f04a6484c48c8911122a1eac3d4915d0bc616c486a82dd02d6474487b51ef98de171463e50d5a23619dc33a90d523de0212909c27721a600340608ce1040a32ec5db921321ab033c86a521384ee19cc8cb860ea1a7030413b86770cd619cc139921321a541168228b9e8a3705ac28d8c82a42709cc06082770c4219ac31580e3035617f490491a4a40f10d40735167849a093c66d50b188821512361c0631a2a459c0d18140818303043619207222a484c15a8caf00b2076c01a90b0810f01340435213818209dc045920704e643a488091730cda19ac183830f0622038c0d585fd0b3e311466d91e919f2018c126917923bb10a421291dca413169425c520784ee022c139866b034e448c187803500420ad40ed8caea3cf045c89146c384ee03048f3808a83cb16a40f241718b3e17f2060c6770cea1b0c13980c102e2056c8f881a7031147c6335920690ef19ac16582c9060d05c606086c304e647c4043c0690cd6020404380d30b6217f2060c0c10d86440433b867523a205c4010912322e6482443b907123ee484602a818aa4131b0c8f3c2730cd6479a0b8c6c304e619ac0b891e7a3ce481e18782c50615479e13986210cd618ac07181ab0bfa464e2ce84b882e344040b8912322e61b0c8e880c110ee41c485891f6a21717f420c9178a16319dc33a861b0c56062409b81e50b12128243bcbaf191a311c102814b10ed41c6139824f00ca19ac0e090b1083217f42c69071235105c6361827323a20304880866b2326038c2fe858d005e00dc33680e307da00d412781e700ca05c48b981db23ee244448a90f707a6442a8c9c037005e00d4361827323a2030412781e700ca4404336866b06160c440ed91f7122224543d590f908320f4c2fe83ed0b1a442e8dc8d0a81831b0c139824f220219dc33a866b032202e4863830f06160a9418882c521d2430c01a80290042045c0c781db0f1a47dc88580c08d8709dc36190e90322430c01b80970cda464c6a791010ce6431c2e291cd07da473e217860ea39b327c0ca8c58a3271b0c33689d302d6449617382dca1d3473461e8193187d431e6468195188d25f62d3907323711b0e87482051a9e44048c9897d175e1b0c8f3497da32625f413b8887218e050c6a7824f00ca44040ad91251966310c60b80910382043c8c0d181239d449613b88870cea056c03486772249473e03286eb0e4203242f381f6a24b44940c7519381d2474407e80f91946465c64450e984ee221c8638d4f049e079c032866d0c5218848ae89150f56169c2f1907321ee473c07c90e892fb09dc44390c71a9e093c0f3866d0c52188433582a5060e0c444be915d122a1eac8c985a7239e03e483990e98b8a327a4bec66b054a0c1c18890df21d2093c0329101040a07a49039209175e32cc892919717d625f468746c7842e03243638726a4130244127806522f20a2c2f1872b042e1c963c08724a40f03bc8e880f917be449464450c79a9e0b9c33590c7131a0c1c16589f522f7190c33150c78cd627cc16489f50cc60b6c30886410b7e27bc2be85a913d1221e44386ba92fb02348ca48878ce61b24307478d81fe0202364c069020e0f2c04446bf8856109c210841900d2474c8ba8bfb1b0e0f0402590c68d7725f46a7808b0d761afc361c4270856) (q (ReplayFast.packedGroup 6 0x38c0c881a9017e069c316862103ce0b0c52592930ef2070404880d50cea19b42e292af1b1a0fa41f6860b23b14abe12d80bf03220184336842d01921ba43bf871f03ee164c95592ad993e41cc64e52ab8dfe0644952c061029604fa525c6750cd619cc95492ab0cea19ac3398cd50c06182c66c8a4b199d4a8695380bf034e18b431081e705860c4495092a525524ab4659829721a54ab60d486750cd619cc955d2691a2a180c3058d191a1e292e2b0868f0a9e292a954cc8d24d23222953c0f301ee182c65152a584b602fc0b480710352064407180e100c24a4c3bc87150e6a0bd48f08ca90d1e4a8e3018caaa3c306448f052a1817e05a403881a9034e064407180e100c2325465f80f3029649a46818805a5261de438a81b4817f05a403881a9034e06440308805054e02fc64a8d5d040a07ac079814b1a3a32fc9348d0301224a6c18886030c16357c6ab842d0a9e44c6064913103794a6e9348d0301c6038406a86750cda493c301860b1abe17146aa83e923b20fb2402c1a700c219dc3358673187e313c079825b25360cac912820506264a7c1788804a53f30fc0d38c4f062606a463186db03224a7606486e50f021cac146529b8352318c36d81a7189e096c61f80f302d201c40c880e301c20354030866d252e032437287810db230345ec803f0142027c1f7822307d2434c62c8c4707e617148a9cc5d0c0a3192606c1a918c61b6c0d38c4f04b630fc079819100c2038494b80c90dca1e043878179181a05448a9529781220234623927d17b11b6e3368425085231648398c56817f069c0708061054e246464a80f3029601d436686cf0f021e0c37286f90db64a5c05f824f04aa347468190d324fa088c04f8bf0a52f069c64a814b0322018494b9299984e043c09d5297834e325407981a91aba064407180d500c205e45f8808d0192109420f8429240a3552912cd1d054e31228a9c191188630fc8a99224a52b064406780e10cee091c644915305394a4e12a81c1012219ac3758721019207dc2c685e10bfa43b46ce52918cd6099486a528fa31a1c22946c14b192532de65b8cfd227b026489e528ba5123212934c1c524d14a2616c8d18a50f0fb4693473f8efe1cfa942c1dd03c24a0e0e28244a503098466d527f8e721d3a93ec095046a08728dbd1b7019149ee02a8237038a076a93cc6e7019149de064904b88a6412c372527581e6322a939c10f188949c667e926f85b23472936c0990fd949ae080829ca4d30264119821ea433051c90c5267a3da06d2932c297048945960e19164a4c7044c930c14b247d497603080eb24b9497e11d818aa4bb027c03b925ba3d61b7292cc1130271199633581a704ca0c2a038c665215e01c292ac6770cea098c14e80cf0202490e8618117031d456613f8318994f19dc33a8c0f80b201540c745158cee09241238261044101c633281e500e2021c037851505920b1491b8aa08e6f0bb418a46658e6e19940f2808700de01c428a866b058a2a8c16e867705be0c64106827704fe486c122887382f2057a39bc66503ca021c03780710a2a19ac1628aa305ba18b431091250586079c18982068e2f048c0af45158c5a18840ae91e7057901c60308087012e079415286650cda18b4310866b181e0c4492180e101c606440d381a905864564653807124aa2d9443992590296313c6318c4704ae0bd439b87710dda1c5c0648515037549660308097192a32a4646825705ea1cdc92bc7710dda1b84064841f084a10a49028c9ea4ab069c0d480e301c21884335862b24aa3254654868f241232aa92ac1a70352038c07086210cd618ac0a58c4f18c61a3c6329209a41217f2653c1e5181e329c16389090cd642bc485524383ca303c65382c7010e19ac3d49254a47f01840798195036a04e4915d18d0e251ea686181170f52303490cc151187d329e316862103ca449415e4c0fa47e01bc630408783ca199433b8673243231c49158c67010e2e7c1028c7518da0ad463b832b187a052c88a4087a45648646538c0f0ce601a4026808101a2041c043860ea45719940f28ca7181e48640a18c71054a30f48748063027e1be43c086cd24562e7c1028c6b18da01640e18c8103c2490c2c4804318f148ae0ad8c74a433329c60781e50cea19b431686210cd619cc315921900d2013408280850102056c15e922b05f242ac64184b507260f049145219973e486490a921903ca18b4310866b187a0af416282c718ce052c92ac90b215e2422929c763249b1ce437152358d9a1e0437c813ea22b19ac88a5219990248ac9269218a4571884335862b04ca48ac1855219990248d490c52478ee21b8291ac06104c6494c923923500ee053c61e52358da21dfc3ae860b0c0631fc6428421246a114a929c03f17b64946635924f820208ec14e524781ee491a926c3b3248f182c63f524381ea01dc1d983ab076231fc63d8c790b46410a91fc66b121622e491bc2ed05b9445648582ed1171329e091911490e30ad419547ed839609a411047eb874a31e20f2c6770cea21c40c486730cee0b7450182e706560ca443886650cea07943f6818f02021fac653923724861ea45cb4ca78cd62974165923e8fd7438c0d490c3021a19b433282dd10e2329c3f681e50fd648740cb86210cd618ac0a281390df21e0438781b90a8e48ce2a2843d0969) (ReplayFast.packedGroup 6 0x7cc05f807b029631b4883c113247d07ce03d81f3220e338a893d1eb0e5d441e05f8c6d01c2035416c92b2a1db0874865c2231ad507ce05f814b01e6064403082a718ee044c924407b862207cc03d90ca9987038406a81bf0382487a03dc0bf0cd60a9418382a718ee044c0a580f30322018403d9127036d01ee33b8675017e062c33582a5060e0a9c63b811302960644030813b0df21e04366807b1ab60e7c2a380e3019e15446ab83b108e6102c6a8407b8cee19d405f818b0cd60a9418382a718ee06b4289814b01e6018403d820519864892865c3110cd607cc152830705d2338a6b5c03f013d1b6e0a580f3040a093c88942eb8b1a17f2108cd1924d233620f9c311017e19dc33a818b04221b6c04786770cea02fc0c580610296064436d92590df21e0436686ff0ef21c840f982050dfa1dfc384811301c20bac0b784d7198632dc698820d035649c2661c0e124fa493c66a8cb303560b6465f41f3829603cc0c880e301c20184335911300ea093c12a825d000e32dc0f9927d0b1a17f468c46db829603cc05f819101c21b6c889824f04aa31c493e8c6e8db702fc070820519850bae0a5819100c20bac3bc86ff027d0bae0a580f30da61b6c1754cc3a4a231c236dc7210dd619dc33a80bf031603cc0c880e301c20354030866d00861b6c83983e92212101c05a8d631ad6087420e8d0704aa032236dc00701c2332c66182050db5330e0a580f30322038c07080610cd6444c0f9825b04ba16346aa85fd1a9d0bae33b8675017e062c0c480e100c201bc03a8077040a0bac66586dba49e349a175c05301c60354336907307d20fb42038cc3016a432a108c6770cea02fc0c5814b01e6064407180d500c219b4636808f0226496437c86ff0dfa1e043bc877f0d9a1bac384816f042233bc83983e92212101c6758cf319ce0ea402180768423023c0c8862d0c42135c67c81ab0586338c90e82eb07a6032205fc19101c6038406a866d034e06a405f86db23b2084493a8ce319f2322c95a91a319b6434c110822300720fb4677809321da0c4c66e92ab24fa1de45f386df013d43b60a592b524ea06d491f871524e61de460d86df02f2027c5f34211835249b48f0910721da0842883c66d0c4218ac0488093220e342a108d26d0352069c0c880610422340c64680f3241248640645209a4da038c07086210cd618ac12f92091a31486636d926d191a052c95c42118db6069c0c8806124ae084490c814b192a4a7c12b803f01921b943c086d9013e088c95e8c888423495c8ec86db034e06440308211000a246409c8257231d495e03780f323a203ac94a8c8e842301bc1089257034e084495d819100c24ae406452bb84ae093468e42118352069c0c880e301c20184310866b0c56084494a92b90192095c12c92091abd4ae68ec86db0322018495c86e8a53f2f7c0bc8c12a52b05a403880f301ee328c5ef9109253e327a108d26d02d201c40c88061013a03ac95d82230422032437287810e1e4a5495ec1c3194e076a95dc0eb23b21b6c0c88061013e1b7495cc77f0dfa04fa8f0d26d23b21b6c0d481a70322033c07080611aba32a468a80f30296024412b92b901921b9437487810efe1b6438786fd23c204e41888313000a043c6988c37053a05e4111809f18094ae693681a91a2a024436d8ca90296038c06a866d256e363483983ed1afe0cfc20e842b1ade364c6ce8043074a4424602860524ba089469852b781c603843358423084e35fc6ce85a58b4a17f28ecd1d903520a9405f8cf924da34540b4807101c6038406d80d50cda07ec01c8a4b07da36742e28d8ca3b302fc07080d523b2468c959ccdb23bb08840e28caea34702fc8ee81a719c649d40b480710322038c07080610cd6024412b80c90dd21dfc3a492b319de171467d85fd0b1a468c2ce8ceaa56b00fc0208be702f2306a959c0bf23ba038c06a80610cda41cc1f68ceb06620cfc1c483a519cd477633691dca1db10b452590eca55f097c68c529f8b8a1814655524586260a328ecc2a50352038406d86210c56491410050db81c2036c86d46db8352318c36d81a7189e02fc622926d188e095c61f80f30322018404880c90dda1dc43bd816900e2038c07080db01aa19b45258c650b8a31641f6803923b24a5e2c681fca527153c22951d98d1e17ba606c0b5048d292e07180e10cd605c205fc16900e206a40d3819101c201845258c3f189e318c079825b0db602fc94b8c0d01922f64372803f0f021b646219269188e084c04f47dd81c2035487e81ef2356311a05fc1a71496313c12d8c3f01e602fc316862103ce0b0c03086770ce60cac624820506261f7494f4a4b80de292c8ec925781e6474464751d9949602fc0b480710352064407180e100c247641028c8f196e4a4c3bc92aaa3b302fc0d4819101c6035403091d904b6444c90c814b182632a40bc8bdf011a4a8492b8722a543038406a90fd03de46668d58c8ca22701848cc87710e4607bc00a80072225466603086d50e02466291ac42d21d9476605f81a70322018448c8c9501e6052c91a8074949705a403881a72542292c94d8cbe9497038495092a7017e069c316862103ce0b0c0b48071035206440718061149602440e092930ef24acc2e291d9255e493c66a52b3a5564a8a958c66d0cd60bb452051d980c24a9c0b4807101c2)))) (q (q (ReplayFast.packedGroup 6 0x1dfc37e8c530356445c94bd2af189d314e374877f0dfa1b943c0870f149601ec05f819100c219ac0d691511926314c88ec14b036a447492c4c53a50e01ec07180e101b603543368c6309ae31641f69297067e314a960c3ed252e0cfc6a852bfa55e3132291c68f0a454ae603d9209017e49b48b992870322018495180c925724af6943920900f602fc07180e101b6035433692ad07da4a5c19f8c78a57302fc03d926d22e64a1c0c8806124124a8c06486e90efe1bf437287810e1e0b64953d2a719194ace1f783e8a563051c09d52af80c2052c09d52ad80f649b405f92ab80e24aa68f78c8487b717141ed52a7817e01ec9368c6f03220184623814b24b20ba40da52a384ae4aba950c513253f0e1494ec6210c5612e294bc6e90efe1d24198803900c20e9494b838aa53719dc33a818aa52b0a940fd5287a41201ec93680bf0856321468c8d4f05b2357a93bc3ed1a1549d62a79276a4e745446a5525fa2a23132907d1eb0eb9292e03d920f24be3474525800c8b4b19ac2d2525f817e483c638807b24af49b416c8cfca41f01ec525920ea36301848d852518d960e32907d20f1956018405f807b241e00349369205192a45cc0c880e301aa19b49288c8d0b8a07ac06486e90efe1d2416c8c7d20e60fb463d87eb86620cfc3f5838885530aa430b52518e5e021a8fed1fd188d491e8398d8ca30b1dfc8c2520f817e01ec93691730322038406d80610cee19cc904800d0c1e48149078223048209140e1910903fa07ec2d182a522ea03248bc86e906261dfc63b8c4f0dfa48fe0a59258a2eb45d46c184231b1d486604e818aa41f01ec93680bf241e486465f520f80f6038406d920ea45b1b94064521fa212355290ccc6b05b232ca907c1c303fa16a40ee5209949601ea902d2bb04a2340a8f0c2d919b5475e8b98c6f03821b828ccc59d1a45464e3018c70a2a7454c12e825f19c5454e67d825b1abd30966128d8ca207088c14442878b8a0a1a837c2d919291cbe16c8c8c80f701ec87146e1a20607c2143c3db03e7005c0b7407b80f602fc0d58c4f187a31140f982051892310c93487dc83e701ec62281ab189e30fc3168621058607cc189921d03d2312439786e1017e30f4047825b01e606440718061050e1c8c3b886ed0daa03241e984210856483c62c428784b60ba40f741f380f6311437080bf187a023c0d58c4f04b630fc079862d0c420b0c0c880e301c20184336866b03e607c42c6906f0bfa3124632859318ae41cc62c842701921b943c086d9050d41be37080bf187a023c61f80f3189e064403086770ce609dc1958a03198631942f0906e8dc3038406a81bf0382088462341f380c201ec0d58c4f017e30f46228c3f01e607cc12d871b0f021cac370828d24491b8603d80bf187a06ac62787230ee21b84143c2870fbb0b64623472f8c063192143c0bf187a023c61f80f301c2035410e927d044635ac5ec41f3811e096c0c880e301c2035433687dd0e461c6c3b887810dda1cac06482d9188e088410e803904460fb41438c591892109c20d915283d719b4213842b255901ee03d81eb03e61cba89bc223043907d640281f48e5f01ec3978c94a20f1714681506f84ba018407a929c9987093c07180e10cd617f42c681f1100b41bc146472f80f6445c654880503d602fc6338cc3220e1cbc1278255191e323414b91008e5f02fc633808f0322038c07080d500c219ac649831d191e03d489b8cab0bfa1634146872f0efe1c7c0f891a9233144de647842d241647cc6464cc3817e319c089808f032208146498c8f255244dc916480580f602fc40291171986319a88bc1ab1929330e089808f100a0c440f5807b032219ac6549117040a330c1838c8f255244de15292a704aa4a8c216917c9987064406780e100c2330c68e8cbf053a49a492786032536088c6818bf11abe0954075842d0d8d445e03d880519520c4464a9107822607ac03d80e100c219d4336866b060e0a948838c9f09ae445c127825504ba323c6468cab24fa2f7c3028ca308260fcc4a2511780c2044c0c892a10e461dc43808140a20f064407180e101aa19b41f680390442050464686ff04aa445c87e480583d601ec0f9c0bf03e6319a368d2470e451b0616c8d1483e70a9c12d819100c201bc63092590dfe1de439092a1040a323c16c92a883d701ec64541e985d24ac2045c66d0cd627ec1788a8a80f701ec0f981e9011607ac152922d19c107ae03d81f303d2475c930408b83e606ac03d81e901c603843358cdd011617f4310862b232507a60d5814b01e602fc0c880e301aa01843368805220e44dc38987150efe1de436086d10dfa1bac8f08075040a07ac0f48c711a62023c08980c9003610941989286a3c3052c0c880612347001409d5137829603cc0c881b4a20f201415281ab245a352c65d80bf18ea023c0a580f30322038c06a806124d234040da913704aa1c540648779083e109421486df240a3502402c1ab029603cc05f819101c6038403086db24c601c46388c6b24d2201463741f380f6052c05f81f32346441c63b51a3832207cc8d186db00f6052c079825b23c2441c05f80e101aa08748b9819100c201c46388c6f0382182c3018c7f190a10842e280c923861ba48ff81f6a3c3468c0c881f30db601ec05f86770cea498c638925f18d5476614b832aa347) (q (ReplayFast.packedGroup 6 0x1d4c6ce8427011e0674030825f0192432c69882050132097c87b82232592087a865c0990dca1e0436c80bf011e098493e821d21963012959c22525654bb606486e50f021d64374877f0e92026c33683a9089e0fbc1c4833107d54bae0798ca2a5674acc94b52e997b6328a973cd5306160c7469e4bdb813619b45ed52e5867e040420b4bdb885e04245ed83ec817f19b405f90732539357e6a78d5e8d871bf403d866b061e0a943618c46a5c719cc30752e180c233ec6c18d331ae6081402183a500f14b7604d807b01d203d407580f71496088401580e7085e34ac93e8bfea52f00fc05140bf89ae1d4c91a819f011e363c05f92971a164b746aa826f04ca447497052dd89ae4a5c96dc2d91a154a5e3a99235011e067c05f824b00c2135c1308d2701ea032437287810d9a035c3f68cef040a363c1358d550d1e4b6c94b858d2392410c6b3804300f20ec46c5529781921bb43b8877b0bdd44760798c9e817f1d4c26b8d8f017e342c12c92db246a067c0478061252e032407a911ca52f135c05f8d0b033e01ec030866b252d02fe26b80bea5b71d4c26b8d8f246a067c0478d8701ee4b6c96e8d0b05b23554137826525c333bc69392df840a47ca96ec67304c2183a96dc4d71b0e03dc3a98d8f246a067c047807b00c219ac05f8d0b04b2032494bc6e90efe1bf416c8d55061e0a9494b923f193d02fe04c80bea50f026c21d866d250d4b660c98ca8900b081440252d58836018419b92d4a5af018496ac3a907154b4e0558248900b201487e52cf863a352a956c7810eb2113a88cc07b0cd60c3c1528d270b3e093467781c12232327a953d081063a446a943c3ed005a4a1a93bc099044200ac93b52878cda026c95383e8a4ef19dc04c821d0442039c0e2928698a701841d4838c8ea705b43a98c5304e64b3c6ae4c5398c601ec33592cf1aba0c3c18582a5062249846544bdb805a039a3a9c60117b6023c33a866d24ee026c21d83e907da0cc419f8417013a4ab4125827318a61d4c92f52ada4ee026c336843b07d219d41f6833f082e00b4956527797b6135c0b6807b0cd64a5c6aa8273061e0c2c152831124c2327a5edc4d70cda0b645ed802b004e00b406e80df044249da967c2d91a2a026413692cd84424b260e28cd4a55b01ec05680e6a54f11a40734bdb89ae0b645ed9117013209b411081c5243e332a943c1030491487e04c826d044200e4336843b07d92f6e16c860109ae01ec33a866d0322026c21d83e907da00e4198833f082e02745ed921f149609b4110521f811e1d4e07b83a90ea52f6e125825101ce08840808cfc8323342c04c826d017f08840e28cca80f702fc0c880f501d603dc03d8c7117b631fc8848605255948262d28d230c0a35ea88ec60b1a4d41be60291091b25302660491091b2d314e6ae8d5717e2135c90f4a4b9a2a2fac68784d72212342a03dc19101ea03cc03d8c8f149645446494a4b832203cc03d926d20de32320c8c07b017e038c070866d18a6064463d90730b4a4ab20c8d11d18a602fc03d926d22e6064407180e100c219b452581ab258a48249649073250e4a9c38387830dce4b3406452a782de044c16c8c4ea50f0384071807b18a606ac96280bf24da45cc0c88061257a4a9c064520981c2038c03d8a4b0b4a4b22525c07b24da4a1c90480e101c6314c9628d4f04b2292c95fd1511a014a1e904807b1496314c943911d017e49b48b9819100c2032496791511a9e02fc03d926d22e6064403080c90dce1e0c3a8911d0cda4b4c96a9073257e005c08983db18b14afe64980bf00f649b48b9819100c20324374877f0dfa4afa96acc531a794b4e03d92d1a4da3402967c6e70f061d443839173032219b40b78017259e0b646a98d5f20e60f6c6aa52cf8dd61de43b78d03191a345468c868f0a3e153468946ef8dde032294bcc6309ae316288ecc5300f6038c070866d223a06ac9629297258e4b2483985a5259b0b648ae52cb98ca109c62c52c98356314c03d926d25854b1e9368d090b4a4af2962d2c504ae09646a985a51abd4b169368d031a1216949515297817e01ec936917303220184064911d254e1ba43bf86fd035606440b682d9252e3252953c6e90efe1bf437287810e1e06ac03d926d254e340a961cd0905b2354a95ed20d084e346295cd2a3258544766298a4b017e01ec9369173032201843359117250e06b495c8d4f04b2032437286e90f021dfc38786fd257a318c88e8ca8a57b01ec9368c53222e02fc0d692b91a9e0964525928722e6064433684d7258a41cc64f92bd18b14b1662980bf00f649b48b98191193a315c95ec14b22594ae6525807b017e06b48a88c5301c603842d28d3ca50f038c070866d250e48d46bf92b7248d4a1e2d286051afe107c6bd50eb8cda43aa92fc66d1aa6357483984d71aa9445e90684d71a29314e05f807b24da45cc0c8806124124a1c6298c8518de4af412c80c898a74ae49439209017e01ec936917303220184629911701924b1494f5117a572292c05f807b24da45cc0c886e70f061c1c0b7811324be313a629d2b9250e482405f807b24da45cc0c8806102da314c0649117258b06ac961cd0304b2357a88bc07b24da02fc0c880e301aa018433681ad1a9e09646468c471a2a135c9578d0b0dfe0fb43bc8331067e1d2c1c483a51a0d314e95c81910dd2) (ReplayFast.packedGroup 6 0x318449e86bb03d6461c96581130db64abc15286f9060e1e0418891a38e1e06f235dc5dd011e018406486e50dd21e043bf86cd0e1e1bf435d826b23e208148f980752346311a8f8cc8f1892044c95746bb80f601bc335830b23e20c4435d81bd191d446e98980bf0cd601ec0b581690cee19d498c826502120c2c18e911b2647039c990c09503154c4e98d85dd261630243368d53262641cc8ae531ba6364c2c0b58c091abe180c98e931f19e634ac12781f4a63f18046af531d817e30240b5866d0cd601ec2a2854700de356c64a92390326313c08992af22761be298dc445017e01ec0b59318a627454c98953198cda19ac98bc545262b19d43398562a627302404780612623313c6ad81130336053c89541f580f60184335827306160c3c2fe8311054a16342ce919919d608140fa530f81921b9437487810efe1b343a48077261b00241c452bf84e24afa3a2c3a9083a018495f82730e8a0e24198833726123552985c38521594ba60b490e8a57f107433585fd0b1a4afa6b1c26525d133de215838500c233dc1988337261247246b1838ca61319b4981c09b07d94b9e88d80e699ef10ac0308389071e0eac2c98cf6a57f0e343a2c7451a8b1e045f1c75908a505ae05f867308661104307807b0cd6039460480bf087a4b9c05f8441086619cc307807b0cd6039460480bf086605ac6ab830b063a35120b6c3a900c24afa0b5c0bf08720394604807b0cd605b40b58d55061e0c2c1528311193e498462c416b8832023c60480bf0882357c5f1825900c205ac06486e90efe1d241d492bf866e0e225f1c0bf088210cc3398be30c1d310e129825d19b92f8e6048be324da4afc6814be398121064072808f00f619ac0b5930318862f8c8658d0306160c746804be3981202fc2208d5f08322fac5f18be6a607302405f84411abe10e420c8d0b19de2f8e12e8be2988700fc19b83f301421b743bf87491885302660480f301ea03ac64782d926054c1e219843d1af54c16035826301cd4c0e64690cb17bd4c065ff90cb1a1d302616c8c08a5df19ac21092ef21d54bee1d7844ca5f3026c33683ed067e00b41f4826317b6039c08090568b4b09c42d252f7a3da06f297ac66b25dd4b860308c65022604ec0a78d9aa3a701842c686e1040a466228dc19d011e146a8c8c43d0882360a6b1c3ab1b15339e21984411b2d310e03092f89813067405f808f0cda310c1e7809b20e610e41f483ed07de00e419f8ce725e21fb490f8221043e09841118c0921d633ac6918d630842081402191d323224bd2604c66d20e610ac20e8d7318124b84021925b01454bc61e781690cee19d4906841d1a1e4a1e884818a99cf19b421c809b07da0cfc198803920e60b9c03092870fda487c110915304c2032437286e90f021dfc366874925c2339c97b8cea99cf01841c4838f074a164c67352878cda19ac03d84390a8a151c04d83ed067e0cc41f483ef079e01849068d0725f60e943a287490f021dfc3ac86e9089a0324687824b250e4a8a621c19d017e01ec3a992f1188610ac8ba8427257a01b404c87ed2596477c1538c9f0db6349c1308d6a98874bc412f819d011e018406486e90efe1bf4621926d25ff311c089813b029e344a97ed26d066e4bee03083890756344a97cc3a90711310e978825f033a49cc5f1819d04be023c03080c90dd21dfc37e8c432207018462281130276053c67b4c438132097c03080c90dd21dfc37e86e50f021cac1738d2f040a310c881821e98871ba43bf871f00c206fc0e281ef054e310a697c061244a34bc624814f027d4bde04c86e90efe1c7c37287810e56097c0308d23040a4bd4111821f037e07bc1538c56a5eb097c14452f3840a0a228eec09923b92f8e04c826124d2432c10e822317c535ae33a866d0cd619cc21e854501ce04242b14be3811e018406486e50f021b640478d6b17c549ce12f808f033a49ca978c0bf0ea60b9c31686211a32363c04c87ed19f64bc41e982c318ca487408982a724c232aa978cd1901321fb467d82e722a60674047851b18c91d4e33584410ea64bbe13881708ea711040ce860324fa1d4c96c906f19b6344c67e8c47029e081496ec2a722254b669678d77083618046bd52cf884610743008d86a4fb094412d8cdc8ea7180c220819d011e018433580c90dd21dfc3a4871f0ea649f46848d6f04da0baa93ec441033a023c837927399b6146c623506f8cd609b42ce85fc9adf01846758d091a4602641368221040a06fc0f847538cd611040308191066e0e3c1c4858d075617f41368d128a37044c153917c817f19b43a980bf0a3641cc6bf8d6f20de0b646ae92d92363367493982590856023c03081c1259e164c97786e0a0df03ac07b906e9adf1d4c05f8d9d0cda146c8398d7f0856026c0478d150fda33e412e859323624b246ae819d1add46c605f8d150a3603d496e82611a6135be04d87ed19f235bc33690731afe49f48d892ef840a34c26b7c66d20e635fc1d283a91ade40f46c9527d81360984966451b817e146c07a8d3101ee182c6c950cb84c249f228dc753017e36746c68427219635749648d150b8a146c939ccf924e6003228dc753017e36749648d15011e05a433592cf1a6208144c1851b23e54b3e03d866b04ca4b3c18552c9813209ac96650cb817e432c93686c0a19702fc36080bf19f2))) (q (ReplayFast.packedGroup 6 0x302619d816d04c649b403580bf011e018433686032572032437387830ea2147c6818d5f24e6355404d92c08a3f1bac3bc876f02da49b405f8c090d1e147c16c854f19190cee0b6826324da01ec335833b061e454497482a523e234f46808d4ea48f315c91f8c9ca1e701848798ca89a03023c0308d0104b20324374877f0dfa313494692589a7b10fc69e51f1867605b403d866b04c60c3c15292e924da023c03083a90d12353c95091f1087247cc12c80c90dd21dfc3a486fd248d49ce19b83daa48f0e2400b8337028231628f9c16d22a24b428f8d1b11a291a263158621070a148e22084b8867747cc19d819d234610f46a9433ba3e605b49369107257202fc04780610cda19ac06486e70f061d442918d031aa6357c839843d1aaa357419cc5c523e22d9419c833b0d11148e0b6926d220e4ae4047806101921bac3bc876f23e602fc604852305b2345421e8d08a3e747cc91cc19d0336313a8f9c16d24da441c95c80bf011e018406492a10dce1e0c3a891f31aba357c21c8d55066e47c28f9c16d24da441c95c808f00c2032495082d924da345421c91a58dd21dfc3a4926d25fa342a8d1c19d033e3572179c4450cea19cc2a7856105e5441e21f844125390bce336866b16a62d3c10a82f31a0543ce91f8c6282d71ba43bf874925aa4b5c0b58d5482db01ec31686210cd605b413290f29927153c41e92a6947b4b2468a484b80f619ac132830b063a324a0c8c66d0132441c422416d82da06443058d56832305b405f807b0cda18b4310866b033a064420c884b0a8a180c2a391a5235641cc16192cb03d2468c8ef82a71482178c51e51a380de4b846cd86f9247232ac3c091a2a35705a433b867522ea4a1c6bd51a580f605a41c2842b22ea365c5ed82612515212e20c866d0c0648d46ce842b084e491c9734191833a023c030860322a60324374877f0dfa440c0c8816d10960674047806100f602fc301915301921b943c0870f0cda19ac2a2854700de18b4310851b058630fc63081e9037943b60ab81b6909702fc33686290c4219ac06c80e5086610f4220843919ce4c1c6798d870b4e164c5ae8b610b8a0bb49398a870e9f0a5c10e419182da02fc03d866d0cd60644301874f19f233cc67d868f0212212c42680e705b24a023a7c19d011e01840b681910c06454c06486eb0ef21dbc3a78c0905b201b403d90ed1b2634540848c04a1db067405f85228e9f02fc03d866d0c52188433585a725ce30242c9884116c20b6434792511a2906460ce816d011e018406c80e50c06454c06486e50f021b640c8874f08620b6468790ed260106460ce808f00c2032437587790ede02fc3148621070a169c8f9819d011e018406486e90efe1c7c07280d9017e19b43358c090b262d8416c82f10d1e34548d581f682db06440b6808f00c2180c8a993109a271d1c663c7830ea105b60b68191883a108420d860321d505b60c8844500f619d4336866b0ce605b49144c058132098407341f381360fa20b6c19d0322023c030843d088210e48a980c90dd21dfc3a481f319d605b467741f3888210f421c874f05b2023c0ce806101921ba43bf8749042249cc2c9926925aa332a0c8c0bf011e01843368191184a30146ae8d53033e41cc6aa860322a6357c06486e70f061c1c3a881f323e13096336841f08363092602ccc7032202fc03d860322a64b9c047819d00c203248d282d90cda41cc03686eb0ef21dbc37387830ea2067405f808f00f60844602868f0a3e152c9288d12a5cf19b43358d7f1b061a3c42582d91a1249461309250a59b018406486e50f021b3403c80070dc1494604c821d249b0a640734cc7832202fc04780610cda19ac06c80e50832331c6ae8d53033e41cc21f8d5522a6357c06486e50dce1e043c186d90ea247c400483390676493468185c516ca1a263448616a49b432c10e8bf104460fcc05151f187b60f5468183f321962fc2602cd8d1a2a0f5486583f31809331e0c88061017e331c20c808f033a454c06491f10e9d47ce67c852319f547c68d2866d20e61bac3bc876f0dce1e0c3a88c09033a106407280d9017e023c29192cd1b1a0f6c68a51a58dce1e0c383819d03e702fc04781f2998f067420c80e501b2023c21d843f1aee33ac12d80c90dca1b9c3c087830db21d4466383d500120b6468490cb043a2fdc11180a2998f0fcc5fb90cb05b234223a7c2d91a1249a46634191811e018420e83a90322180c8a991a51aba067c3a751a58322180c8a983a9083a023c030819d0e9f0324374877f0e921d3a88dccdb21962f9a604c2d904211d3e1c28389071a0cc419b93092392363a0c8c3a9083a023c03081911aba338c0cf86031abe454c2c99250832310740478061033a06448a980c90dd21dfc3a486e70f061c1c0ce83a9083a02fc047806103e60e220c8c43b033a039406c83a9083a023c03086bb0192095c12d819119b60cdc865821d07122f9c111874f07e6493494b46bb80c21ba43bf8749071205ae19b82d9032102fe03d866b017e30240b580e901e603d407580f7192a323c5ef826506160254651831d08664b9a0b5c66b02d61aec88d931d04de05c4006511b8d7619b405f866b00f605ac2a281690cee19d498a810926424c1235dc66d017e19ac03d816b0a8a151c0b4806f26361774989911b188642b483990e9234a) (q (ReplayFast.packedGroup 6 0x481406486e70f061d4437287810db202fc33688771aae357c9398d550136442421792b317e121de16c83db82d649b4681923907b205b490280bf0cee19cc1ed86e183d20cac04543dba4da023c15291fc82e3001c0b5866b04e20f6c16c81711aad0f6e138926d0cd6343c0b8c43502e105ae003923907b202fc04780610cda05ac8a980c90dce1ba43c1877f0ea21c7c43b86e105b2355c6a98ce31abe41cc1028d5523520f6c2c683352086354265bd1e319f51b8643b80072472023c030816b22a6032437287810d9a0f6465b8d571aa6338c68182050dc2410c6a8804300f20ec46ad46e1813216343704cb7a472023c030816b22a60324374877f0dfa440c91c808f00c205ac8a980c90dca1e0439583d9017e19b4335820512d20bb41464877a472023c030816b22a60324374877f0e3e0f6443b82d919c6357c1028593235121de0b5915324720f64047806110ee338c6818d5f040a02642c986e18dc2310e0df821f044643da43bc16b2472023c030915301921ba43bf874910ee33ec66d8cf7127b03948ee4877817e05ac3108629070a169c91c808f00c2454c06486e90efe1c7c37287810e560f641028877013243dc146822303d2087c15281bf03dd21de1c2866d0cd63464900859305e22d820b5c16b0c021a2600382d91aad05ae30083d9000e33cc6878d5704b602641368221043a06740df822302d50f66003816d017e01ec336866b1a561a241ec8d33127a348c19c8431184a33f42e28b6512ca346c1df8acb00e623ac43b90af16c530961359276927b003466e8d330cee19b43148621070a164c2d38b5d127a08342e282131a4e27448848244927b33f41358cb68d1305b404780611a3a06741ec8d3304be0324374877f0dfa495c68e819d1a5e33721ecc16d000e1804695400782da19b40038419018e1074210841b184a43ac97781f507b241cc6aa82d90ea50f66210841d083643ac6a98d77243e0b6497843398cda451a003c44502da19cc003860e8323081449e416b811e018406486e90efe1c7c05f820521f207bc15281e8800f05ac03d866b000e09cc187819125ea0ad469e419182da064419c81f522ce093c8378cea867301ec3358273061e0a940478061088210fc6758d7f040a093c0cf920b0192462468441919a4610fc83785a503ea0ce467e400782d6001c93692f5087e4b0a003d23902d60644344816d017e023c030866d0cd6001c6a98ce320e641bc102824f1aaa340c06481c10dce474c3c185fd0ea2035c06890f7044608945f88cbf00aa02dc1f7821307b1001e16c816d011e01840b5819104a20324374877f0e3e1a246218d09000e01b42ce839f075e0e7419e8d06988719ac136906f0bfa16346b74689817e023c03080d901ca110421f91a319d6354c12d820501921b9437487810efe1cac38f90f7051a088c0f4821d054a43f4684419182da348c21f906f24e105ae222816d0ce6183c34483a9017e19b4335816b04e617f42d885af159e42bc566416b8d124bd403d866d0cd605ac0ce91a30a8a151c3a2416b875205b4047806102d64aec06486e50dd21e043bf86cd0e92064416c8ce3040a4c3403c419182da49ba0b5c16d032205ac93e824f19c505ae0c886890752023c030866b0192001c90f826d05d605aa003c08f00c20324374877f0e3e1b943c0872b0d9a336c681820500f2001c0f782e9051906460b68d1d19fa487c0c84689888a05b433986890c1d21368a98c431a9d1aee07280d9044208740df82232295147e8b3833984aa33720c8c3a902da023c030927d0d7603220b6c0bf00f619b4335827702da01ac131819108320ce46a592c7241248d416c8d5f084e147c08480e7109a178c4224d4b867210641318385084610a428f8bdb0c0a45d228fc66d0cd6364c6c392f90a890ce620c866d0cd61074210841b184a43ac2a285a525f235da0c8d2e9067205b4131926d00d609dc047816900f6018433b86750cd64c2c0c8830b061e0c441528d4b2412353c825825901921ba43bf86fd0a3e0424991504b991a498c6234d4b811e01846498c0904b20324374877f0dfa147c21892468a3f0184651923f18b90646985833902da098c936806b04ee02fc047807b00c2340490492c501921ba43bf86fd0a3e355c6af810917b606440734d0199260b646ab84311aa530266048d970862360a649cd0f08623422604c435087e35ea19dc2d91a1d0ce6974833b088a05b4131926d00f619d4336866b0ce60ce418782a518124bd46a79229011e018468a90f304b2463a604cc09067205b403d866b04c60c3c152830b22a20b9c19d844524da02fc33a866d0ce6144c68085611abe16946498c9c98130ce40b6807b0cd60cec04780610cda0ea48f992a11812353c8d882590a8a03242a3904a981345448f88d4a86730cec0b6826300d602fc047807b00c219b460492c501921ba43bf86fd06724bd428f8d5f1aba354c8398d6b032306446aa451fa4da0b6403092fe8673023c030833b02da098c60492c501921b9c3c1875124da02fc336866b0c06147c6818d5f1aa641cc19c8d5498130cec0b6926d017e023c03d80610cda19ac60486032572032437387830ea246946818d5f1aba49cc2a292f91aa946960b6926d00f619b433586c10a8a4be416c91a4a3e30ea403d80610cda19ac2a28547257d) (ReplayFast.packedGroup 6 0x1ec0bb811719fa3074623828719b50fa695d920519f90a1e0a391a0827b001c038807b00c219b4301813d18ee313c6af809702ee246401b8117184e051c143809104b217146aa907307da354c20c842f087202fc6ab8d5d0752068c87a4287827a06441308d02827b180c03d86750cda0a1c09e926d04c61b0c673893d088a026c1f483ed25ca4c1209ec287000e01ec336930b027a026c83983ed18f600dc0bb413da616180c8a98287000e01c403d80610cda25f404b81770d8600a401b810d022e09846498cb70b8a33bc6bb8c59185a07041538041028e362c09e86f90dfe1e043bc86f10e42049c0fb84910b1a30246b34cb79a16311c0d08bda992701846328c3b1a3233ec6c181a1054e01040a381c1196e366c37c86ff0f021de43788721024e07dc248858d1ae630261dd839c97b719b404b807b02ee045c086800700e2018404984270b8a336c60e8c47028e0a9c09c86ff0ef21bac06480f3191925f6003807b18f624f403692508d8719dc33a866d0d8524f600392aa850f180c003807100f619b40728287127a05c44be926d25462f6c6048c930b8a33dc6bb84311b0d2f6e07280df0c0649b4673866d01b201ec0bb8035021a24f420c838524960a942218bdb017e3174687809122f9110e30584429a37311c9308c8c99cf001c038807b18fe32145ed91ee92fb001c143893d02e2039406c860300e201ec3369153253e30244be8177006a043408b8221192617146738cf7a0e62f6c6bd4ce783d202fc2188d7692fb31fc2188c7a927b039406c800700e201ec336843319ce10e463f8d8702ee171401a82211a1d0a1e20c80e501be0364301807b00c219b407b893d050e05c467b926d254625f40bb8035021a045c0fe8d1b079e41cc9068c57185602440a380c924961ba415291849a3711142d1844299ef24f414381710c06454c67b428781ca037c06c800700e201ec8c88d6b08720a1c2e28d7699ef03dc20c80e501b201ec030866d12fa05dc01a810d022e08840f483cf20e648346758c57185602441538147230507a620c800700e201840f4809101921ba43bf86fd196e17146778c59147a30b265bc06118ca30ec51e8cfa83d3106407280d900c201bc0f48cdb188e024c15380c9231647ea4bec00700e219b463d8c8520e621b48f7493d81ca037c06c8603000e01c403d866d127a05dc01a811704424a8c4be81fd0b1a4a7c21c8c53075203dc20c80e501b201840b581e918b230b40488041028e43d24bec0e501b219b403d8177006a088408b810d000e01c4316862105864a7c21c897d18a706846328c59184b1714623497da54603dc20c800700e201844be896501220324374877f0dfa32dc030859318ca30ec51ec2a723f125f61c286210c52169c07b841901ca0364030866b02d6363c67781e918b230b40e08091054e051c8c08a5892cb34642c98cda927b03dc20c800700e20184642825f127a49b48b991ef087205c4976493d800e3214038893d23de10e4425493d800e21b69348c6a9097001c6428c6d0b260e1431086290b4e097c07b841900c219ac0b88c830d1e21b406486e90efe1d2462947ed84b6336a361c09702ee00a408b86c301cd1d4e9588c308d8704040c74689a1721b320c8c00700f619b463b8d03012e0642143c00700f619b463d81911a1107a6003807b0cda31f46858191a33e05da0b8c1a1034a318a0b6c0c9255a1b920b5c06101261b2c96a4007800e03cc07a8c8f02d6001c079884a82d7001c07a80f3191e001c07a80eb01ee182c6958d5705b24c02063c0f501e6323a05fc0f725d5001e05f807b02da05ac20c80c703d2001c6a7800d07b21d4c21591df184a4af410286c2800f18040b6800702d607a40b88419018a02fc047866d1a564bd4679820520e2084c4b241718bba0b9c20c807b03224c7c0b841e9850e0b640b581e9000e19b48ae8d5f20e610ac8d541e98c021a24143408b83d2022a143c16b000e05b405f86770cda18b43108673050e0f64402842b084e4af404c87ed23560cac0f590730586355443bc3130115201633b866d0ce6357c68c80990fda33ec1958cab040a0c4c495475382d6001c3368d970856109c8d590731b0d0f668c38d32850f05ac0cf8d03050e48341e784250ea63452143d2f1259d067e20c921f20de4b620c8cd2b19fa09b493b416b82da02fc1ec816b050e353c006884d033e0644361c06100de19b431486210cd625a44b285df042617144be8962833f05b40b58287001a21346a783d9000e02fc047816900f6018433686290c4219ac0b8819f184a336c102896912ca177c4b185a7070a48348b691c10191067e00383d902d605c40b68287001a2134047806108661b0c064819f14791b0e03d866b02d6039418782a506160c4400383d902e210cc0b68287001a2134374877f0d8624f435dc061040a1aea0b8cd0f04d605c2143c16b07b2001c03d866b04e60c3c143824d0c020a940478c5d0226066c8be470784e60c3c152830b06220f6e0308804850f05ac13983d9000e18040b8c07b0cd60c3c152830b0622018468780990fda44041108cf3044606fc102824f229505ae1ec816d017e023c030866d247205ac936920501921b9c3c187070ea205c41ed887705b2357c6a99073050e355243bc3db02e2001c91c808f00c20f640b6816b24da))))) (q (q (q (ReplayFast.packedGroup 6 0x353a0f5c07b017e04f4063866503d1031e09e807b01e603dc6b180c683d302fc04d807b0cda06440f48177006e0fb40728419087621340f741e9817e06443369073027a001c03086290c4231b463d8c71040a093c0f58d4f0b4e10ac2c991d70f7a482a05fc13d000e01c403d866d0cd607a4936826f06160c3c18882a5042a02fc88e8287012e05dc063810d0c0a346c2e28d4e842b04f40f4826f24da1c7c3368723012e01ec0bb810d027a19ac18782a506160c440038071042a346a391c00700e20854637471f827a07a403d866b04de0c3c15a830b0cee19cc38f832f0dc319b404b807b02ee043401a813d0cd609bc18782a506160c44936806b00c21b0c3d48d1b01a61064048913501921b8461f471f827a07a403d86658cd609bc18782b5000e31d20f4c13d0c5a18840f48287018e147e33290c925210a1e079800718cd07a609e807b0cda18b4310866b03d2092c185830f06220a94143809702ee0afc01a810d063a088428f8d1a850f04f403d866b04960c2c0038c6d049e485463841e9827a01ec33681e9012e05dc01a919d050e064409e800700e20184037871f1a9e3024215842723be17849068205042646e238fc287083219b40f4809700f605dc086813d032219ac13985fd06160c3c18882a51a3607d4211911918b10a1e0f4813d03de09ac14380910126342a143c00700e2064409e81e903de09ac1398c091a9e018406486e50f021b3414385c525be33ba0f7c66d012e01ec0bb810d006a04f4030866b06160c3c1108311054a1ea468d809101921b9437487810efe1c3c37e81b5027230fa0f4c191027a0b9c0038c7118fa31b40f4842708364c7c63f41e9840a001c63e8093027a01ec030866b0192482c374893d18de1dfc139871f238a0c3a0c8c13d00f643fa09ec00700f60184336813d03d231dc627809702ee031c01a8037021a045c0f78d5520e60fb41f58d5301ca106421d842f08720fbc0c882212572357404881a30e5603220f7c00703d2313c63b866d012e01ec0bb8117184e051c0868029006a04f40638071012607bc671926d1a060fa42e28d5f04e21c8c3a981a31aba1fae22092f48ea7018437080c88e47106421185a51aa51b8603086e90efe1bf494a813883df07a462781ef032a32520f7c13d03d234740038c4f18ee19b404b807b02ee045c6138147018e468436687810df20434030813a83d304f40f481ef24da0fa419c89190cda41cc04d800700f6188431587230dc231ea391c66d20e6026c03d86210c561b84391472b80c21b9437487810efe1d6437e872b0ea63172395c3a9089d1c8e003806118e245cc64280f508560324374877f0e921c8c3f593088e4719cc8e7433988764bd20f7c919027a49f433681e920e6026c1e7800700f607bc19c8c7b19d603d40bb8205022e25f20f7c13d03d219b4839809b00f6188431581ef0dc305dc01b83ed03e310e425c41efa4fa07ac1e7800700c232146388c6d238610ac07a820503de4c2419f8c79074a4b343a6801103e107be003842f0872212c63f41eb8cda41cc003807b00c210ec90f9309006e0cfc8618c7918e231ec636917300860e9407a820500f21b343c086e5019210743008c7e83d3001c03886e103d249b462986e103d249b449e866d012e01ec0bb8117021a04f4063800700e23024951930b00c201bc33b866b0ce607bc8758c59185a342c0a380910e4603242f1832b03d60c4c0af88bc8e47018489441ef8dc207a4936893d0cda025c03d8177022e043409e80c7000e01c460492a300c201bc33b86730126306c0f780c9084e0f4c61d8147065632ac0af8313116107be003807124da306c03086e90efe1bf40f785c5183907be374877f0dfa018461241e9923204f4370930b22a607bc336809700f605dc08b80c703d232dc19c41e98dc2454c09e930b03de025c063866d00f605dc01a810d022e07a400380710e46083439583d9084e0f4c402472ba1a6088c049866d012e01ec0bb8117021a031c03080c90dca1ba43c0877f0db21bf451e872b256a027c5f38237195d1cae049806101921b943c0872b04464bca51ec0611892308451e8cdc8e4719b404b807b02ee045c086803700522f6c64941ef800e321449e8c7118fa31b404984270e46081407a8099000e018406486e90efe1c7c61e82a7188607ba615c313036930969588c3a983b4ac460e4c1b984a3192604cd2719fa171469941e981ca08840f44723832e319a370d10725ea246409e91072616320404b807b018e19b40bb8117181209b4086927d00c21c8c66d8c45183633bc048814702761bfc3bc86eb0dc20322391d1070cda19ac03d90e30a8a04f49858c81012e031c0bb8029022e043401b927d0cea19cc3918c2b040a25f4911839c9857349c69192251892024c1ce917d08d6106c6954723a20e19b403d813d2616320404b80c702ee045c604826d021a49f4030858d1856081467391a90122070439191d30ee21c043708c5919ef0a9c0a046e18c5a1884161813d000e01c433b867307a61b82615c13d233125f662b897d1855302693e866b0bfa16748cc8ceb1232315c6048c2a99cf30744be8c46990349f40038c7118da03d41028c3d19020684153814f2225135626a8616996f33bc62c8c2d181308144bec2a7028e444a48cc1a1032e30fa143c66d012e) (q (ReplayFast.packedGroup 6 0x6fc94d874d0e461c7c3838cf88e4719cc33b832b0c5a18843918ca88e3f03fc02586730cee0cac3a7819d011e03e4032927d084e0324374877f0e9219cc33b832b0e0e01a43de871f25c51ef62138065234e35fa3a7c62d0c42367426b86f68e9b001c336866b17aa2e8c8228bd106261a3c54543d98ce619dc195927d033a023c00386750cda19ac5d98cdd191e0f6469980690e0e34c43a6804b01fe1d3c3d4c5450ac61d4e38f90ac8e9f01940038bb300d210cc21e8d2b1a461aec19b85930dd21dfc3a48085073e0e2a3a6cbed01da146c6244745813219dc89f821c8e0f18b4310872283d719cc06381bf04ea07ac1f680692536025407f80e70d8710cc30741eb85b207aa0dfc6c304da026411081c51996031c361809904da08840e281bf0056008c3358707019e038c2fe874522de001c5d58ba323a247dc032831319851d160158023000e45bc5d947078cee0264136821d04420714124802b044649f40ce808f000e067c3a2844101ce03fc3838bb28e8b19cc33b832b0c5a1884161808b09ae3352383c00717562e8c8e891f700ca0c4c87c46c38cd61b0c07180e10bfa033c06d87068e3f0f04042470787da45c494d41eb8ce619dc063832b0e0e07aa361d2db23c2031c36180650e0e0b6433684350cd615142a386730cee0cac93e8cfd191a0c4c07c87450c5a188438f4745833a023c316862103761c543bc86eb01920f4c90b472b8dd60322383c0c725360b64383472389ae1c7e161808a8e0f0274339867706561114316862119fa323452586f7858621da370c41b23b51b0e06386770cea19b4335867306561b0c22092288d870b640f546bb8836032407e80fb191d07ae33986750ac219b467e8c8d1a2a343c18984d70a9e2a0a063c0c703d621b409e41eb84ee464a063c0c70d8607ac00386bb17751b0e33b86750cca031c0f583ed0d77033c06d929b0096110a346c0070cee19d416c8665175d1a2e347854f16a507ae06381eb000e2eec33b86751a6e06240ad917e8ccb432c0c541eb8c42031c30186290b4e038406a862d0cd607ac6778d8f23920b0c62c82a714b20b641768d0b0e9e28020f5c6030c4218b4161929b013a432c0f5866505b2446a332c2a70fb907ae16c81ea87db001c16c8bae842303ec8be40c7800e031c04c8261044208445cf84d5018e026413082210056001c1088b9f020a039c3018c8518da31f463b90cb0cea18b431486210cd6169c63d8593058630f415383ed14b2104c347843319050846063821124d232fa108c0c724d2084414344d5820a00ac011844387860212108c0c701320984110802b0422008c08280e707260212108c60322a6031c04c8261044200ac865862d0c4245d4161929d067208446778c591b0e2fec078851a842319d4865841324d2188431485a7041a08442218caf0cea104c33582a718ba2f6462b83f30b260bc458c4443a196083433583ed09aa446c2218cf287db19b41f68a3a89ab19ac2c98d7b17ee110e1f98a230bbe289a1f6ca5507a228821edc68b0c2d0ce6084843301cd0a1e0038ba683df46dc05140c7800e19d4336866b0ce6180c09e81ef215a01b416c8bbb1aaa357c08285c5018e06442a282870ac506460038bbb070a01b492f8191050f0f040fad1b50109031e21e80c683df180c09e862d0c420b0c03d8007175e340c6858cdb188e34640348105054e109c0f5838503de146c0fa83c1191a03b45f5804b010907d6336866b087a4c5a0f7c66d0cd6345488b868f148107ae68c866d0c5218843358d090b4e259451d8a5914aa136434585c10c2d07a634684d48323357464a86750cda19cc2b08d570a9e2d3a09ed2a9010d031e22183850862031c16c8d54818f19cc33a8561018e0b646ae40c78cda135c68082d9192a357c2a785c5169d02fe6ab80fb192902e60038ba301f62f2a03dc07b04ae0954671407b8fda340a038c54f0a39001e335807b027a02fc003826f06160c3c18882a500e202e487481e908721b0a05cc071000e07bc09e4071827a001c03d866b04de0c3c15a830b0cee19cc1978071027a001c03d866b04de0c3c152830b062249b436181f503d211046a74071800e49b405f91770fd624f2003c13d00f619b433580c70136001c0bb803707da039421c830b061e0c4415281e8800f031c04d8191017e02e4061813d000e01ec336866b18da31c40388c6f04d60c2c187822106220a9401c86bb07d901c60c8800718e231b4102866d018e41cc63d83cf017e031405c80c3027a01c403086290c4207ac6a785a72386084c48991a922861d3488483a918fd07ae05f80b9018604f403d866b0e0d031e09e807b0cda031c04b8177006a4674063813d03d607d46a742158ef21bda0fac0bf000e01c486385c5239907ae09e807b032202fc05c80c305ce19b433585dd04e60c2c1878311054a431c8cd81e908824c7c2a281f50a8e1d141ed8cf283d319b404b807b02ee043405f81e924c2068c65441e9987e066463140c7832202fc05c80c3027a001c03d80610cd631b46388205018e0264880826b0442088c185830f037e447a063c007017e02e4061813d00f619ac49e870718dd02fe09e80bf018e07a40f581ef867200320f5c13d017e031c0f4807b0cd609bc18782a506160c44936809b0cda07ac0bb86e10d86043421d8d1b04b2) (ReplayFast.packedGroup 6 0x66003926d175e171421382571736018c5d181970126098c5e580b901921b9c3c187270ea2064492a8223042e00641eb8ba707e6493c5c941918dd61de439a8257000e2e8c0cb82a506220bd43478bd10352489c5d3413d800e2eda03dc071027a35540038bbb0dee041403486770cea020403d90cb031e056c69b407b800e2eec37b8069020a02040498c9502d2313c0ca85e30c5a188416181e500f6340c2e28d5f0c0a355c05f841b01921ba43bf86fd1a6e050c0ca80071776056c94c413d80e218b431082c3027a1bdc3019153020a01a40b481e50cee19d40428081073e050c0f590d32196088c0c7923b02b6022c0c884630d8106460c88d4083d701c43168621058604f430186770ce60cec19481eb0c5218b40ea8069020a1bdc0408085012e18a43158443079205841a78117007507ae09e810500d21bdc042816903ca1c1c23181ea8def013437b4707827a04140b481e50cea013c826840f03d707ac6a046f78cee19d491841eb8116306c1e886f703d50cee09e833b02b6041403486210c56453c33b8675031d1bde1538cdb0b8a33ea360cd4107a2313436081ea8323024c0c846c1854e33820f5c1eb13ed0cee08280690cee19d40409105009a063a0c8c33b0116178c1e983d1189a068406481910dca00143c081ef0eb2113c5ff46bf8b760b3a2f1c06300ca31120c8c0c90dca1ba43c0877f0eb21bf42278139054e33ca09ec16903ca001c5e3860317aa17145d79269174d01c6038926d032231f409e80c718f6108c19b85e324da45cc63b8c67032e031c63d806718de095c63880f901921ba43bf874904e201ac63581c322aa07f22f1c19100e249b4301813c83eb070c138806b0b3e07f20c8c07100d6001c2f18bbb0322041c0fa800707962eea2f1c07100d6178c0c88107236a1d4a346c1c303c1135620d84271b2d06460c892e300e2031c85641918c1606446aa807124da340c3018d5f0b8a001c5dd8105192a01ac33a86731aae4a6c02580850792356c2b1840f1aa215441f88b0883230644038926d25b506460c880710bc6135416c826324da01ac310862b191a03ec687868d0969135630584d48d1b10cc08286750782021400f804b00a235ac20a853108e51356038926d22e6180c2f1819d05b21352345c3950969135693692b904c601ac68c8d0f084e1a2c68484d50b4607f2345c10500ce0cdc06486e90efe1d241c4926d00d60e7c1d0808500a2341a2f1d26d07d916963c186e70192182c05c433b8676328c0788bde867703ec0768bfe85e719dc33a81bfa1c244120c8c07124da45cc00386210c56468c0df8bbb1aaa340c6ae810509ae0bcc6af85c5032212ba179cd5d084a32549368605018e355c05f8d5305e6153c03382a981921bac3bc876f0a3906fe038926d25b601c4301868d24da19dc33a81bf03160414035804b20a506fe19d86c10ce619d42b0866d0cd6135c16c8d190d163232063c43f0b4901c60388c7d018e31dc93e8c710cee19cc1958c67055206fc97142a998ee31b4043862d0c420aa41e986f68553024c07c819700ca0c4c8bc8223055231bc26cc09920610aa61098086837f001c5cf8107232e31aa053c051207d01c60df80c71aaa023c64a819300e2457469b8d1d192a03e46718065049e032437387830e4e357c0038bbb00d24b8c08383cb05520214681801f014d0aa61278007177601a433b86750382171410b8225197e2fc402790e10f19029e08380690cee0f2c8cb80850046012c124821e80e3338c0038bbb00e2029c08384d90551170613685fc87b301a41ec44d98c4218ac1edc3c109690f660278084855301a4042804f197d029e2208d1d192a03e40c98ce3049e01940038bbb00d2023c3358d570d761b943c086d92632038406785fd22e245bc5f8803d009e0fcc053874523e901c63008c950326023c68e80f900ca093c6ae842501921bac3bc876f09ae01c46ab41eb8cd60bb451341bf837e031c93e819d011e19dc31686210cd619cc19581eb01aa03841548cef1a4e363c64f8065062603e41618c5914060a9c50382d90bc6342c89b9178855307ac07080d50ce619dc063832b037e0f6428986bf043a1d1411b8c89044618b431082c30116136493e819d011e1c1c18980f914060f4c66c85c10e3e311415483da8e3f01948bc47078c5a1884161808b09b23374699922507b64874819866b05da02d451343db8116136433583db14051afe3168621058619cc33b832b24fa49c4397808b01f2280c1e98c1b2512171428d8cda87b319cc33b80c706561c7c3838d3083d7031c0df927d033a023c003866d0cd607ac5e38cef1a4e363c64f8065062603e496d83d91b1a4a6c04e874d0a8a43bc38a87790dd61afc06443d9993e0674047923501921b943c0870f037615346c541eb8ce6031c0df80070cea19b433581eb07b21c7c94d8723174601a402580ff0f520264072821d046e32221edc5c107b6281a391d27d033a023c336866b062603e43918cfb23be1d3c2a290ef0e2a1de437580c900c631123a7c6730d851c8e07c8313033a023c336866b00ca1c8c21380c90dca1e0438790f10e9b019404c80e5086608741118237232a333a391c06501f20c4c0ce866d0cd61c8c2a290ef0e261dfc37e8c65022633da391c09901ca087411b8cd88e3f19cc33b80c70656))) (q (ReplayFast.packedGroup 6 0x1ce43be470b8e721dca383c7390ec51c1639c87428dff1dc43bd46fd8ef21da237cc7790e291af63c186bc8d8b1e0c39e401b8d8a006a35ec6bd00350646030819301ea0544102804103211bb613582208dd7044c03190fa8dd303fc02591488dcf01ac92546e58c9e4282370c66b214d1b0604c907a87cb026c1f240b7812a02da0fdc06b03f50f9e04d83e687d7026c1f541ff80d607fa0fec06b03f90806035820084430264110421b8132086a10ec0990439087e04c821e8d4719ac351469f8cd61a7a34ec66b0d391a8633586a0894718ec25144eb8cda13aa276c66d09d913be33684ee89d319b4274439d80da0e72041c0690105022603480888b1718e42c544a98c7612a2252c63b0949128631d84a0894f18ec253408580d20212334c6370cd101c61e780708d77001c8e546b9809e413a332c107232d080e03582028b8f001c5ea45a5800e2f422b5c007179d147e0038bca89ab001c5e34479800e2f0a21ac007177d0fa60038bb287a7001c5d7433b800e2eaa196c00717450c960038b9a85eb001c5cb42f3800e2e4a108c007173d07a60038bba83cb1aa434241bf840a03e40c981c1011e093c032811102a201048d086cd0f021ae4382871b003605bc8d490fd0ad611e40d8c6490c2d06469338074830f03d48d0418585c209020bbc5ff0d0904ee0c386830309032607c8c2a818f151424184ee817f0cb433e832480e3006431686210a3e01c400c826521c901c603886210c5a0afa045c7390ead0206027907480e319dc33a866500320994335831d0616033c06d86770cea01c40df929a80e301c400c82650cd60c7418581ab019e43a42f18093000e2eac5e88baf084a09540e0829d0446085c2d2872680e319dc33a866500e24a6c00c82650cd60c7418580cf01b60bca038c007032100660388019027a490408b81610361006600c8071000e020493683e9018e313c5dd8d55192a34740318195017e024c07c8c27021e05146ad808b035204ec895408b80e2313c64a8c27028a006468e80f91aaa024c0038bbb0dee0654031926d07d201ac04b86770cea063c04580ff1aae021482083c1073e08446a88d5301920cd438540c7803201c400380c7178e349c64f80bf01f20c4c62c8c2d021e001c5e381b10286018c64f91cd2491031e00c808124da19cc33b832b00e207a405f923d018d04ee21292b6818f01c400c86730cee0cac93683e903d206c40a180c70342018c37b806b012e19d43368177031e043407f8085073e08440f2813b0dfe1de4375874b0d7641041e08c99193a0cd41c4421180d61064073827109aa0f048ba41e580e200643398677065649b41f481e90362050c06381a100c6024c17a806b00e21bdc33b8675031e03fc042866d012e05dc086803500c6024c00c926d07d205a4310862b1842084460481e5054a01ec37f84b50ef20f0437586ba842301ac13880e703f610d415282111a55031e049801924da0fa43398677065630fc624831307a60cec21192cb018e315a1e9d26d00ce1ffc62b80c7183507a60038bb323a22e6c5d181a1062607a45cb810f028a001c5cd8063249107a60038baf176619dc336866b02f2045c5c982452186089490d89930352267c2e381e917a1020600c8071000e02046278bbb1aaa347437b80bf0cea18ac6ad8c95184e0514671824f000e2eec03481950bc619dc310818f01fe021404583db1aad022e07c80930dc2154489d86e4810301c42f1862d0c420b0c339867700320cac00386750c3618ac0408bc719de349c8e68c9f18b21bdc05f82a701f20c4c0d88c2d00f6050c37c84a31b161e044fc870f092206f46b385512082361a040c0710c5a188416186730cee0064195808b24fa05a40f285e301260f4c04080bf0362050c19d81a10d82033c07486e701911b0603880190c5a188416186730cee0cac045816903ca0f4c04080bf0362050c37b806907a202141cf83cb0bc649f4049833b03421aec37287810eb21b9c0d486c1021e30846188c35186e152c22680f918251b9e2f180970cda05dc08686c08d77024c35d80c91a5603e465146c183421b9437487810efe1c3c37e8139054e337464591e918550cee61f8c49032e0bd607c8313226506c637b80690cee19d491040bf822e056c8bf90c28103022c0b481e507a6024c93e85e3000e2ecc8e88b9b1746068418980c90dca1e043879145059901ee08781450271006603d80710032355469b806b04c602040f590ab1ab902060b48c4f000e2eec37b806b020a02040ad8c27021e356c042839f192a0654031926d1a06355c05f841b0aa206c40f2924b0b8a00d46af90c3018e038c95f8d528363050c03182a50272351437c401980f649b4035807102d219dc31686210ce6006419482bd24aa0794917924b048e06c4011817902c21e3200cc07b00d601c4310862b0032492c01a90c3035212ca0d8c07b24da001c5e38191975e180c2e28bd4803301ec00c81050dee01ac310862b22990066152807b04c649b40358071000e19ac5e38ba317362ebc049819700c6095c3018bd5084e171400c81eb17a21a3c0c892551546088c2f687770ef61df43bf87710e721bf437687290192085c0d88015027106462e2842704ae001c5cd80631746065c049866b058a064448580c9028a03b45cb8179172507ae04b81a90671) (q (ReplayFast.packedGroup 6 0x35404d866b061e0062413c5d5104d208617180d901ae03540138095012e0b4c6b5813b03163124091813109e214147ed8d7310423f04411503185960b8c5f84fdb8bb619c27e6c4bf1f8311dc24a4f678136025c28090309b0f3d9c7ed8fc11b0e1f6a7e0c0950062025c111872f02753bc610983d11de23f327b3cfc10fb63f6c288850510563d9c4244f97824604ea7b3c09b013221bc10983d11ecd3bc677882a71f2d2fc604a802f003e025c5f8813aa06311f42774fdb85c63f1e04a809703153f061718e61812a02641234d9f8d561a826cec6ad1abd366e1708095003e0264018906d1b2f30f41234d9384260b7a6c7c2cb1abd36361238d8b803e00c40f04d878d06360e04a809924c935fe297855e9af7120c2774d77807e01dc92d87389ae7209425e88209adf0b8c1944d6b812a025c285818a9acf3c6c7e382d91fcd358e04a80970275357e32786689abb0b8414b832e9ab7193c358866884d309a40e581fc9aaf098c6a04d5580ae02da6a8c95512860d5c4994d4f88f6128425984b5087a2f6a6a5c5df218935162ea867083a707440e986349a83070c0fe4d3d85ca32fa5edc33d17b534de21383370b260e3a699c0ef01f2367a698c101046a02da1a4c485095a0d2431a4d2f8ace1602344c689071134ae357864f1a470b343344d1d80da12da68dc43f0d39346601f83f30141345602c81369a1f099414e4d0ba38e0282390c2250e42061a684cf9d1f8203d42138cfc917b012445e45ed8b8a17b2683c09904d6039a681c6f5024d1bce1d884910de601da680c11d218214e418346f38de6049a390c7210d9d33f6031912a99f715cc32d8634999710dc6654cf9832a463c09f4cf7834e09ac1824cf389f2154a677c511016a063a675c32f1756158a673c1ed1f3d338e2b2857c99bb142c2af4cdb8d621a1266cc5070d09335628384a0999f11f42504cc38c6e330a665c34507390e0e05a824886f30de4012838299871ab43424cbf820602da65bc057080e0cfc1bd4caf88ca158a655c50108fa128a654c47d094d328e32e84b8857b197415e4c9d88f6129264cc6b32445325617782ae992711ec2514c8f86e2162a646c6b30d09322e32e84b2991311ec28784a089bf145c26f4c8584d60c2a641c6b50d09320609a84a698ff15c42b7803a98fb11142a94c7b88fa13a263cc48309d531de148924c98eb11942b04c718bee17d407384710ac131be2fb80e698db04c42514c6b8caa1a82633c08f01220b7a632c5390d41318e0e2821a98bb10cc23880e698b3159c2e64c578d6e1a12629c26b21a9313e04984270e3d313601081da9893144483f82e32645311e28184ee988b07cc981833f20ad310e02c81e08e8f471c3a34c3f808a018c076809f00f6456c36c4c3d8c72078261dc50b031d0e2e02183a507161a263448076986f30d47ef83b11fb130d61d283ab1fb530c66188de501d63982618c0f301da369a616c537090613a2615c6550d3d2a8e04f8aa3036d309e0828051209904e60d082a70271309624184ff0a4a13a2051c0f1008e0fec0514c21847a1a1260ec6570d39306e3578684982714bc2ae4c0986920d1c31a4bff8a12103a5fdc77306f52fde218839c97e304dc5f6c50f03152fae23d84a097cf17d434e4bdf88ee136a5edc3bb07392f6620f871e86430c843424bd58caa1aa429786a097a3496c0504bcf876601dc36b870708a52f2e3048684978f0414436c04d10d92f0e2798670977f10840b64bbb84b246ca5dbc0e508e52ece355869e975f1434342460d8c1a1a125d5c26503560ce25d3c1ab14452e8e23d90a2973f15442264b9b85ca091a5cbc58d07392e4e0db80a11547471c3884a4b8ee60dfa51ec4fd0ce1288e139905c94431bd436e4a0787f60282501d15b0fb928062a881b693ef10c4239499f83060604402423f847e1a123bdc77b0d9925f615282ce92cb00e41be493d8da61be40db431f863e1a1248cc0090711244e91591e49217012c07f9054910f03ec44348bd8922049a443c55110ef1c7c89c486d82b64522426d1e5251e05ba3f6c7ed0609212e01581da900b181c34247ff854a0c120f1c1c903c51fb6139869c8fd7195434e47dd8336044c8f247bd808a027a3d4c33d07760dfa3c6c69b04e60c323c1c58906fd1e068c6873c8eff044c0c986dd0dbe463437c8139036a0a943bec31106091dee8ad873c8ef3040c20580b68eef0cf41bf4775a31a47923b9c343068218d23b8c6a520a11dbe35486550a5e1a72390d1c7013d0506390906702810b0632e82c285730ae431382c08ed300fc04f41ef811a07ba2d0c06d0b4105ae211816a896312c42594767868a41923b1c0f725f51d5e20f92928ea70944922451b84b6146a3a8c06724051d3e046925c8e9b09dc443474980da42da03dc19500f51d1603491708e8701a48b7444380da110a39ec195255d1b6e0ca86da8e73023494b4735800e4112397c05903b51ca6068915e8e4f19b4830407980c201e203ac06100e901de03080768147023405142178122085a0b7c08f02dd0e2e033838a813f023404f43d781260f5a1c4c06707110e3e033838e871b019c1c641f780ca07da0a0c063028104fe031813e8273018c09c43d581260f52050c08d0141029604680a48e471dfc3b346f58efe1bd238fc78124591c6e3c087748e2b) (ReplayFast.packedGroup 6 0xae4352830a8fc716ec3f1878d00da01a400e802b0b6a07847688f5d874e0ecc6fb4ed18fbe07b43f3c5af10291f8e3c6806d00d61f8c3f38ed11eba16ec40785511e6d44de2da837e9ebb16ec20e80f7091a1f8c03687df2276193c25a84750b6a01ac016801d005607841bf913f1eba0e2e199838a9da301ac034801d005616d40f08dea8fcf16ec3f3480b80da01ac7af47e78f1a1f8c8a9880a8fc701b40358069074e0ecc703478d80da01ac03491371a3a193c8a582c90f1a440c76887e70fc6382c7dc83ab0b76452440547e38c9e44cc35285af0c02421417391490fc620c432482ac909f01b425a47e78c9e01b425a864f22063b442da85af22de1f9c4278852a2df193c88185bb0b5e3b442da84bb0fbe2054427c475003a00ac0f085bb091a01ac016801d06fe44fc25d884f06b23d7289fc6491026159430b51038c9e1ed488191278b761eba881c4bb22921eca768c7ad1da216bc89f84bb229220c2768c58d03da44fc25d91490fc51eb62d785bb22051e3689b914b0592347476885bb00d6007401585b503c23d8400e802b0c9e16d40f085af0f1a01a46fd8f8f040a45ba3c6c7ad0f761e34300912722ab01b40348e450b2638da893c01d0056078403691551f190a268938288a2ab1ebc016801d074a164c80e9025a2920dfa3c6c0db00da3c4480f82a70b26403c3c69024a29f453c8a4913aa29745548a5514f8f3a1e548a484bb0f31452e8a79153229544ce06f80db00da44cc2a2514fa29e45c6034801d005616d40f08dfaa29f1e2c00e802b229e08148b790fd1f1d45be00e802b0c1616d40f08f72a2ab16d400e802b03c245548af516d8c16385a8afc06922bb3b9c6fd814b1e5d45568a985bb2275454e3279148a2a301ac0348e0d1dda052c79d4ed18c9e44dc1658ed1229a453e2da806b003a00ac0f08f60a29b00a400e9149026e36cc8a5c79d0f3212ec73ec5bb0f2936ce03580691b66370c0aa8e7c9b6701ac034814f029236ca768c64f226e0b1c1658ed122364526036914788f612d288dd11b0b6644ec3ce879909761e5289dd13b098612fc407513b905e1324405511ba23644ec89f84bf228b20c40f687e2a27f1f9c0f68852a2771ed425f87b29da344dc76880691b9e0b1c165806d0052007432784b508f604dc6de85af223644e60a28de89da344dc16382cb00da00a400e91391e22193c25a847b026e3b440a385af223544e635880df019a01b42dd84730c9e40dc25a511b8f16446c3c851379a3a44d606f80db00da357c35285450c9e44ce24184b49b8f38840a68dc69d1b3a047468db500d244ae0a28dc69d1b3a040348ddc9d033a340a581511d013a3674681471db105060a081f6a25300a400e81369c4f01a46e882a71c4d447e177909299df0b94677511d901e1e540d987f4a23707b43d051198a1e14441bd51178a0a1a12889c06d00d23be470e814b1e8d441e1028f6aa20b1ebc881c7df03da20527bcc06d1ef13f5603680691c3a08147ea50ff803a00ac0f050fd8b6a078287dc06b05f60ae26cbc6811b2d0026369874b07520e240048076a1eb18bc31981d4a1e714140c750f186660e8c1c450ef809603fc04150eba0c60e72872c43f07392f9e3538be6a1c3101c86ac33f07c9434e32b869e81df094c07791b289cb1394860475587ae17ac37f8754924f018c0d18926a19312141a68634a18f139c82450b784aa07da616c50307be30b2426c19b0226051442650ab81fe0212851d0a30c69429e2ae8d1d2055428e21d834d07cd35fe3548d7ea14300b400e86b30ac63264232837ca0f717c4838c6530d3941be23d906b8cba18d2424c5d71091419635b906aa0c3013486c505d86b2125e24b86150b01412e30984949f8b142c2b04d9f8cae0bec6cf4f05890613a45f6cccb097121261ab857a905713cc28b84da90430b9405a824483f73e547d285c51f59009e6b58027104235cc04d80991e0a1f6c0fd8f6710922fb44158fc510dd2fb62868beca077192442cc5690c2d07ee0138f0510b240ec410809b012a209c23181faa0630b9c370c6530dc13dde173869e9ec713e46a241fb8fb6035c018886f042607ec04c87c31ec616a443481ed1f293d8e40d88370066007c04c803110c60dfc7b14859804e3c1441088590b6e20ac41b8033003e00c4431838103be0d6c7bb4859905620dc42c80d9019600cc00f903110353c164108d5a9cb7026c04b850509d939567828e5b07e23952782c3f307ee3c1281dc0271042356c3f84f6383be0d647b1503188e60dec22483551fe1118623085629f8b084c1e88fc49fb70254017801f012e04dc0c6478f8d561a12013c0270f1d2fb6171905c904f1444209402781b2035c06a8027012a025c171818b189213c433887cf8bb6209a3e5c2e30f8b025404b8bec8f1f1f143c787cf0f95361e27f8fda8f9f190c6b590550f9d1e3e3e28095012e1e3c2878d868f1f1e3c6b5903b0f9d361e1718131031920868188d871042360c825505d8c76320a825c7c50c860b8c6b5904b0f9e1f2c82ac4bd0cc1414e2e987d6a0a3177434f504f812a007c04c803103c2091a826c095013209126c1c2e11b05412e04a80970a1e063409882d29ad70b8c6b5504588f61a2e32c868aa083141c6494821a06220846c3503f8ace15f27edc09b012e14a42764d7381ae)))) (q (q (ReplayFast.packedGroup 6 0xe8c7428e149a6701b4034860b0c0234cc70983a31c2934ce04e808d00da01a402f824f1a663a147148dcb1bc238c40a68195085633f47238017071d3a16034809d1a6601b401583a3008e37346f1814d032a2a8c111872f1bed0b462ad85591c9a01b4035806900be38dc5e68dcf1c1a37a40ca8e7f1b5602340768e851c5e0ccc30586011c2e4554722824f08560b42742c0690056389c6fd4e7f803a34f43424e5180da01a45e68bc107462ef2727c47b19a9393603690ac9c9711942254e49805a007431d863906fd38ee016801d0812127c1bd4e118052007431d813680e301c426a4da99c760fdc6d44dbb89ea3f02618cf4d07523d3a225c44b0b1e1e3442b882f0fab130433346d18a1a2faa225c58f0f1a215c88190af10b5100e153900a81df03bc03680691b76100c76483b31d95100e034806d01de36ec766839f08063b2c1d88ebf005a007482085251861100e2c780ef00d201b46dd806b1d46182c6dc8eb081df112c1d2839f0da21f54201806905ea03ba6dcc2050f691f561d283a90fa91b461cf844b074a0eac1d48ed320821494368802d003a3b14618c37b08161edc09d444b80d2112c3c68dbd074638446dc444b8b1e112c0348c31074636e4708879d099a215a708c069073e41043c18db0986301a46de458f80d2151c2c78e11186236f2723c74b235e419c8d9800f23c930c62a38c309c23151c3c680df01b601b426384bb106a12dc8818545195630c62c7878d1862131c25d8e11106a219c8a4865d0fde1f04679c1ed041130c67238cf30116163c1cf80691c8243f43c680df019a11cc894863b0a1a30c2723c58f00d23882679c1430b1e01a46fd808b1c8201ac706801d005618040f091550b5233ca71fc5670ba215f26ecc62f0c4612d2684c4e7218130c640282e305ad163e6ec83ab0cce163a3c4c5650af5163e6ec83ab074a30c4045878d00d600ac68488670b1e37fc3c48e278b12310a6ffd0190c024072684c06b005616a462187898f8216467b08f8f040a182c7b9458f8bba1e343c483ab074a0e7c06f80cd00d6164c2c785911f7e3edc239860b08023e747de82531a1245443d24d0980d63bb40a18f3b032a342408a86169bb330c43c68dff01161e34036806b203e3eec3058dd91fbd384626384bb106a383e32c91489bff131c25d84c9106a04c43d24cf38f4233cc09888309863022c1cf878d01be03340368c311d9211cc6ff84c7097620d4704c50d192537fe035806d1d463b243058eb11bb3081433387c09863022c1cf90fd074a100c07787d59d861f5487f8e968fab162474b46d19d861e0c74b4403805a007431d863906fe30a2077c0df019a11cc30080ef00d63a84763859304ba10ac1f780dd0056100c76083370eaa17141108eac880701ac750860b1d5e081407a8ec704ba0fbc06e802b080610144028e4d05ca086c756822523761b4439c40ef87de182c200840b081220143ea82e501dd1f560358e9d1c920b940358ea91d4a0374015821b1d3608942e287d481df017c0778e891d6a3a547678e5101ea0814127814b032a024c211803f22d503be034805f085637646188e911d0a3acc727814b032a0814046803f01dd37662c9825d0856037402f802b01260cdc3aa85c5043639fc7258eab1d1600fc075820502960654077c07523d603ba6eac3a51fe11e0e016801d0f05374e036806b1f46182c7ea4dd18b1243fa6e1c6390d0934de0a58e868fd301b476e81471d1d1b2e28187b6889701a40af44478c7e1a42045c447075e0ecc045839f0f1a112a11ec23d0539112e036802d003a404c365837f08960df2365c06d0b123e32225d14906e219642de4447811601b403484470aa2378a223c08b00d201b471b43d5816a105a168c6cb071d022e2258449088e0e9c1d482d10d6a17fc30486a71ba2374c3f484d100d601a402f8e0f1b8638446ff84e704a63824049833707aa022c37781951bb11fa624184d100d21fa42738e451a6e38f23f4c0dd01b601b40348e470972164c32e8659061a389c3f44d37866e34dc68983d49ba7112c22383a707520b4433d86b50d4e17fc6e88c7901b6037403580691b9e38348998dd30cba146c1868e249ba3037c06d806b00d2017c01685451c1e3744723825d0f6e3754047819b0dde49fc9818d371c7d0b46168806907420ea41d38e2ea24f0cdc1ea511b833644b23dbc0db00524302168c02d003a0e7c168837f0b120ea41d380691bf50b461d483a700d21edc71082d1220719548a442d18c7643f43c680df01b644cc2a2865d1956140434282e302620b4287ec0df01b601a4335866d0a8a1692812c6b520f928860508a21024d3fb66c78e1c9da30fbc1c04e8d8bb2160a73ec13700d23a323d9d1450f65363e1d483af1fd91f8e36690b907111d1e3a380a08f5b049424d478d8f5a1e343f18e7d003a00ac87e915e8f1b1f8c3c6864f00da00740158d8f073e01b4034802d003a38dc1d08e2f0b6a40923dbc06d00d2390c1d490228f5b1f8c3c68d1d0c9e452489a82c90f5a1ecc2da87b7224e01b4034802d003a0e7c1ac837f1c5e0ea480947ad80da007401587ad22e2363e1d485b503c23e323d6c5b500d6007401581e10f5a3d823f1d1030fc61ac46c7864f213245348a9911a8fc71f8c3288ed10b76453a768c65101ba036c03582c90cd2) (q (ReplayFast.packedGroup 6 0x3e2c14e823b24d2088c73b8fcf013e0b643bf900a847b1dec0c342399a9e03bc0a88239037e1a0c33e85610a8e03cc020806d047a08fc03a86d30df206dc0ca81931da908fe17182e501ba0334365423d8a4a1eda11cc1bf0daa08e4077812302761a0c340867d1a9e01b40348479047e0a3404587b510160c8411e428d80da3e2a11ccd4f00da01ac0be828d1cee39ac04582391b7239b211cc06d0d061a04034847901ba0334190829d0472399236ac1bf1a9e03bc0a8812300da01a47fa815d01161e72146c0ef02fa0a346a7815100821b54045806b00da3ee406e80cd00560b94171821b1f9e1c8414e8fdc8e43054407980410e411b560ca80f301ba0334551893d04460b8c365c29d1096202a146c06d1df23c2472b808b01ba01b401582e504361f3477782251c2906fe6a780ef073e037c06e80db019a01b403581bf032a064c0cb81991df23bac76a8efd1e1a1b2c3db831b061614a40be847307de0a32365c1bf032a01b40cc8f0d03263b5462a806908f2411c0368c5500d211e41cf80df019a11cc3658804837f353c077839f01be033461e8473037e1b543a987810a221cca3c0c1230efb19fc0c7475381be03341cf847302a201b402f8405081a1ccc62a8d750126182c3008d211b02109c1da473380da01a423c88048dab037c066839f08e6353c036806908f203bc0358ce90daa39ac20688048dab01b40358eeb021e037c066847307de01043c041bf873e037c0668c3d08e60fbc6a780ef02a203cc02080dd01b601b4035805f037e3874305828d1dd639ac7cd8da5036a1b741888313231a3ebc3ff807a851b182c036828d1ba608144058e6d1de6385487f822305c216d44be8c3e851b0544079804101ba036c036805f00ea1b3436786d522b6471c3998da51cae39b403d8753049e0a34152877d1ce91e066d287810db93856341868100da01a423c884b1c663dba0dfc0df019a0e7c61e84731a9e03bc0a880f30082391c36986f9036a0c4409180dd00da01ac00e802b047a33bc0be81db043638547af806d1e2606fc7b2423d81ba033411e4e478d061a0433e806d00d211e406e80cd00ea374c11f880b064208f2405c80b1c2b01b47b74c3d9c2a391c036806908f230f4232850b0d6639fa61ec06d003a00ac61e8cc49c8f03bc0918c3b1c3b353c077815101e6010438991eb00ea1c448e3806d00d211e434086831c3a027c1118dd31c66212c4058f6e909700744254e3381ba0334190829c9c3b01b40358e6b030e182c7364e158a8e353c077815101e606da6a7c06d00d203bc70e8d4f1c6d022e2a7808a8d7b02440e086bc9b9b01146d2c0ed0141353e1cf8e47091a00b400e806d00d21244714837b097637340a4810f0a223854034806d1b4a048c6f1818f01da353a70ac39f005a00741bd851100d601b40348e071b9a2f0423c8cb7081638cc71a809308360c8c70a824f01fa33f40ca8de29c8f01a40368dcd0292048c0af87991c47143c649482f905e131c41a455b805a0074283855a9a9f01a40368dcd032a043c0358e0701ba036c02f81b70e26463403d8139054a353c711423f803a00ac11f81da944301140768a2098430a9c36d493d829624f2191c0dd019a0c8414e860918410c8619183209c770b946e14e278dde1c1c2284e138426409a6fec06d0c5e188c25c4deb8c6630de31384b881df03bc2c7c5131a39112e06e80db0d6e1aa418643b581ea0814127871f19fa1b34002807485a335e41d78d6081df0e7c077844b05a21acc1da83a9074a0eac61b858f1a67182c2b14c379a66406c2ac90188b1f112c359856308960b441da858f07560e9406e80db00d630dc7a88ff31e0e3edc61a80f30296065436d8205049e4b7415290091a9f0c6c1824c3781de0b441da83ab005630dc7138f72986f03bc16883b5075601ac0158c371c4e3d8249ec93d00e930de16883b5040a392c1d5839f005a00741be86010b5216243dd85931f25163e1cf83a5075630dc359858e986f39246b6458f800e1a121dac0ef08960b44359839f00da0ed42c783b1076637ac808458f80da0e7c80f83af1bd6404a1dac2d100da353c7858f55029603cc0358fbb0b1e0ed480980431bfa01d4102860b186d37f60368f0b1eaa06540a580f312790ed66a7844506a20ed26a7c0691a9e05948898dd30f15353e16883b1089603bc6fe8559073e00b400e84651c2638ec72390a106f616a42da82cf0cba353a723c0dd01b601b40358f4d1e023ecc36d82a7054a0c148024e3b800e01b40358e3b1e9a3c047d98d610db60a9c402831b200938ee0038e492049384e305806d005630dc7138f6e901708144054dfd8d660e7c036902307620ecc80a90211c76157a168c44b01de0e7c036806905a2384c71b8e35075a37f47144e1380d20e7c7098e41074237f47174e1380d20e7c1d383a31c5a37f63598deb8ac634ce016801d093e156e284837a85a3112c0778d1d0b1e392c168839f0ab61564726806d00d234cc6f58e511cfe36941d18da29bd701a40158e491cfe389c6d04d3385a201b40358069005634cc70383a31c0a389c6f54d3385a201b4034802b1a6637f47138df69bfb0e7c00e802d06fa0dec0158e270c0216a42da8dfd10ce133409887a09bfb01a42c98dfc9a6701b4034860b0c0234cc7098e290b2638c2709c06d00d2) (ReplayFast.packedGroup 6 0x38ce14b877a99f3018c67c4e1d897612f456f4e15897612f45744e098b1209226ffc64b0d41374e1678d469ba339345e54dcb9c9a40923aac4270ea936e62658666954703b4551478581ee1e12004c0f7001136ae2418c8a9b4b03cc8764d01835634020b5c0f702d51ede2e887b68f0f02543c346bd80ca1af26c0c4f51f99357631d906e940f03c450344df89e6137a3abc0fb0ead1d4612c87508e9f00fc3a7472183521c821eac51107a934be35a8d5c8e8b1744697473981fe1d1203dc06300f5110e08284428e5303ac39c472782021ca2003c0070e4d30f63558c3c823f06a408f4d758d5e357a6a7c5db20a53486353907a99d3012c8554c9b8596356a62bc6a521093156220826d01cd30f617d90d2986b17646714c3184c6080260ec03500420782009d30f0006004c3444bb38caa2eca511c1c303fd25f60098388927b18cc15f4913a22201da425c44103561a6c2a2482f838242da405c6550fff120c29c84ae8fd314e463c47cd8d521a823dbc35b1a5d1ed67408e208f3b197415f478b86b60d6449844e596820d6c58b411f823e13923c3c06901fe288a3c2c3b30aa2114a3c1c589038a077a3c0c47d09d507be078842103dd1dfe2ba803a8ef71ad430746c18b3a43920e5c1cb0d811d4e7af82051edd1cce1858c1d06091c8621c84e70a891c6e28582e519191b5617186cb8d560ca22adc26303f912e68d78388889701441e480828273175c2bd40ef8f3a12f43c687a480bf01ac02f813901de112c1d58eed00d20ea4788860b1dea0814091815f1dbe05443c5444b80d2373c1d18dcb00d237446e044038a22063a1c3c61d0c3212e21a9c2b7056618d2190c19506a50b460ed858a830f144420a408b836e0654087891280bf022c077805f028e04e41d283ab024601a40af858f030e410429287990f3608e623b84f50925061e09c83ab074a406c09c83ab1ba23e42045c08b00be03bc0a3812300d21e34190408b811603bc02f814702720ea41d283ab00d6182c11c8c351f6e37fc0c3824f0856164c366871b215e17ba11cc13900be0eac1cf80df019a022c23980ef028e0ea40918409192601ac03487830b22057c3c5408b81de017c09c83a9074a0eac091839f2032022c03684b701be036c1c3408b8f063e3a02fc13901de048c034805f074e0e8c0458e2d05a20e7c06f80db00da00b400e84b704720dec1c3ccab22061512168c13900be0e8c1d38069011638b4077814902460e7c1688387005a00748209136870f01a4091832182be1e92168c05f00d203bc0a48123098241040af8798811703bc02f808b027108e6704878d105e12ec260885681170524091839f00da01a40af84b71c9a08e4292808b1c920b443db8f9684731e743c684c70f49022e1d1812300d601a464e8e050f3213043d285af0f42164c3008e3080bf03bc087813902460e7c03483211bd2057c0ca805f083a0e1c2118e410f42479471e8e0f0df608e43cc91c71c5e0d5402487971b4a10146d5405f864201a4077812302be1e146f4806b1c1a017c15282a71c4a100c03480ef0246057c6f48139073e39041d0808b1c5e1e742ad844b0ac5100e0ca806b00d23834087860b1c2e093c1a9c0f919f9017e3c2819500d2043c02f8353230603ec07c916d1c810d4e03580691c1a093c12e8e170c063912191c6a70d090c86034913901dd0b4606f80cd003a102c2398d3d0d66156c342428d832a043c8f2423f833206da11ec1a323c908e6016801d037f100481e8cab06f504e66a780ef00da04e47a381bf1e8208e411e823b1e5908f60368c9b00d211e4066801d016e1444191423980da010472f80eb04721b7404f822310963cb211cc06d1dba043c09187e900820e7c37a81271e5a12343c1860b1e9a0ebc7a941bf81de04e46a7806d1dba043c09187e900d63cdc0c386cf221a471c07a8041073e017c093848d037e3d4c11c8f4d06aa0d4c05086bd1cbe3cf493d8f2c847301b4016801d06f60fbc20580a11cbd06fe036839f088a0ebc61887831e5904e66a7806d037e04e411c81951e120ecc78542399a9e03bc0a8806d00d608e47dc8f091fba043c11e42399a9e03bc0a880f300820e7c036806b075e022c0db871323d61bd403a880b047e061c77582391f6508fe0368fd91de608e63c1810f091a049a09cc23901de01b403484790246037409c8d3b0daa142c61d8f7918ae493a09cc23f0116353c1d983af047203bc0a880f30082048c1cf80dd019a01b4016801d0806043c0ca8139063a06dc389829d0dea33bc093848d06f6404a045c547011504e611c8d4f047e0ebc19080ef073e100c08781510082048c06e806d051a0c44168848d0a1e049c0c786f1249e456c09c8f8085a30e7c0778d4f047e0ebc0df82390642100c087828d062206540a880f300da01a423c812301ba033402f802d003a0a74301860919de0dec1689005202e1a1412d82a70842142c8c1808b0f0d0c86036806908f20e7c035802d003a33a41908fb2880701b40348479005a007462a8f01064344645e5428d82a203cc020806d032a49840da82a70e26401437a8f81024e12343c1423f847206fc6a780ef00da01ac7fa8fb91e12043c11f8311063a100c930423f80da08fc790806d1af201a423c80db00522f2c28290c0847f0544020806d1e1203cc06e80db019a))) (q (ReplayFast.packedGroup 6 0x2c7c8aa8b7aa41b0bb47f351fd816a209a532d0b323f929865308a6d150212ec5484a6194c2130425e8a64a4172bb45a484bb16f5480e26084bd15b142ce8598ea10d26191452b469385da1a4a859c2ed216547f68fe90af24052a7e552909d153d48267f38fd706263d22902c05b026d480e54485171521480651f8a25146628548aa8a48a3fb111c8efd1df152147ee08c811b0c6947e675a91ef1d6147d6860813aa3e7141427451f1890a0d3a8f7c2ed05b547a60f69078a3c7180c12051e18cba12d28efca7515122a048aa8a6c9fd3199c5bd4fc985da431278ecfe91e3a0b647e451d38892474a8eec663215e190454f51db92e207b45b94c8d8a1632328ebc0db06160ae28e9c3550976406274ace951655473e0558244a39b0b9405582950489472e47784c3159d472600e802d00d201b41c083cc87bb416c62283dd20bd226e4d884cd211e226a7b5cf6b098213144444f6b9346133444647c780be1f1a009c3a900253c9e06880cf06193b9616b82be984337c47728f5b1ed63dd46108f26a38b296433051c389ea13f450d51b586b646d28e0c52f1a4146ee357852f19b9304e3548c12a373142c66151b7a36e13d427b8af8a36f2ca427e8b04a36b0d6455951b186ae3a32638c35b18e146ae29986a298e30d6455444678d52142c638869c88af119c22b80e6a35315a42e551a78d6a0caa845c3632115469635a9081065d1dfe27b8b088ae715cc3bf51a38bb219c28d0c7070e31254627c8950891f123c338519f8bb217444f8519d8a2e23b28cdc4bd0ccd4666353869ea32f1a9c86949c78bb217444e34f3b9e762cd28cac0b30805464e27c84f3165540be13f902ea323143c5f5918f86a23a328c5cf8117d5462627c8f9c9333177c4cc51878ace172a8c2c2c90cd1460e27c84f3164542b627c84f3156d16560f685949e0f192c85649b99e0e26e28c0d2330965457e011803522bd45fe0c4818b00a604da46dc8db228a23328bbc4c9158145d60718472a2e706cc4475171890a3b028b7c43903e545b62d48b40a2bf04dc0c4515586aa12ec11c418d80ae06322abc4490aad45462828cc285070a0c13d872aa29b1444661514b88720f9a6c0c1251b013cf628986a095df3cf4577514588ee12ec1aa849296430d5411c4af1804600e41bd4aef95e213ec2798aee95e32bc427b8b20a27f44fc2e985d5136944fe58485db13b944de89b9102a27712f426084c5118544e6288802501660dd47615137897e130c56b5135966a131c561512d96ee352c5b9512989f213d45a84a6194c229e288cc27f062929862638a60a22713e427a8a82a22333a40ae510391ee232c25d88e48f2b017c3ca50ff89e62ca287ecefb1f5238847eb8f4918423f9a52cc63f0c86190452c42d1807200942b782d09bfb036c2a28dfca1db11ec76050b7812e02540c64ec39d861052856c6a51a4542ae093910f036d428631c8322a13f13ec338508586e241ee19f83e693e727cc2e985d5137927ce4f985db163941be26584c7211e23322abc4c90aad414e82985d30baa26ea829c9f10bb62c6a825c131031d408e0e481daa04313e42798b26a0370cfc1f54f118d4a3c4252ec63f0c86297280ac4fb09e62c0a7f9c4fb09e62bfa7efc56916fd3f767ee84f709e62c2a7eecb5109f62c127ecc65b0aea18d27eacb5909e62db27e7c07302b13f1635a8fc49f9b2c1c27b8b4a9f7b016c1be4b198c7e190458c4f2d8ba23cb27dccb6f09f62c52723c05d00b2129a10dce4704353ebe0f983eb085e10ec7198ef89f3b26fc27989c09f3717547844f9785de0c527c0c3510e893de6288909e9ecb13d427e8afe9c8f15c47234f5f89ea13e45a74f4f89760d642494f4d80ba0dfa7a3c5df0c8a1a427a0c46307a93cf627a84fd09f22bf279dc4f509f22d4a79bc4bd14853cb62ea899698eb142463a4f2180461b9a2abc1b30aad123e2b386470c2e123c3a24f13821e0c82788c64b0d393c362ee85c89e173be477e83e69e0f17447834ef98072009477c4efd81ca034c77e4f098ad2177c2e44b1182120a724dccb110bb2175c4dc4b1193ca176c5884f078baa174c4db4f018c4a13aa77ec29d1db93be61a6833f05a13bce2c585b706f53bbe02f87de9ddb12f482586609dd7174c2e88b129dbb10bc21d860e9dab10bc1f34ed3868a10dc1f34ecf948240a45b34ecd8c7e19145bf4ecb8ace17442e44ec98a1a100421784a108fe11f49814ec18cd63b02763c09b09021284251833f025a00ea762c4c709962312761d30308b2105a760c6550c693206286837319013afe1708cda98d71a9c6354eb580be2072759c05f10313ac602f87f49d5f017c40b4ead806a00dc11080e526053a4607080e31d213aae0d3830a9d5300dc01281369d3b18e405a82e50a223a743428e098c123822752c1690315306e31b8c1a98b3174462c4ea385ae32e2750c64705de1a4a74ec639016a0b942888e6c9d371aac34e4e978cb2169a74ac4c1159d3a46110803926053a3e243803a9d1712f42608ad4905711dc4154e898a9e389a743c4870c693a163258be69cff121c6514e77890e048273ac05d03c139b640284169cd700940f04e658d66158272fc6190d09395e22c843b0ef5394601580dd0441392e14a824899b718dc66d4e4980b209222e7c5690bbe173a723c1c50b15) (q (ReplayFast.packedGroup 6 0xd060bb822306823a1c896826f0616038c0d5839d096d44b602b817704460d04743809500d63f2c2c4858506a2006431c865d0c6a11d424191fb226a42bc916916d225a48be25d8e151a962b928b6d16d1a962d12916c2ed14c147ee7b58f830cce464c8948492a3270bb45404f6b9e76199c2498b489e77464c79d4e8780720d940fe80d11aa90d061a0809500ae05dc2c28589044635ec05b8365039a3dac31c8e86a15306ac25b4e8784461fd48808e869ed719cc854860e9af70344067830a8683015c1a0851106ca1cca3faceb500be1fd440a8eaf0ee70bb46a54733812a197439982d7186e3f2c15d473399d20b0443986331af61cca1a0c63900ae0dec00c83410cba1dca1a0c05706f60d0419e86978c4e12d20e5c213171d05de674817700ae072c08080b7080e0a74131807104c2099413380e501c203741b283710a22073431c85850b121824342817d0302158c34b4e879f96075401d89998cba3a1a34bc39d080e1444063805719d2025434b803b03aa0a7c16790bf02ce266234bce7f059e42fc34b89999ed62662842c9a7097a268a0e5c177039632dc2038d5501a642128ebcd55019a015c04a90f59aba3f2e14f922c986f01ac06e91d68ef317fc7e58684839705dc0e690f50c1e19f435981ca839b015c3bc41cba1ea05dc0e585890b0a18e40e685110816323c1b2860f0ce647ec6748873186d47ee16b92349333400c7f382ed133130de02b835119d230dc16b81891ed604dc6b391fb0cba0c1a61bcd7b186e1ccc23a90bf247242bc7bfc9af13be12ec4e44c37859e0592399c65d230212d4071839c80273f4c70c8fe301fa018400946978252121c61b8120839b43d40bb87c7039616242c28057012a355465f80d1019e034c3078bdb0ce619ec34b83670e66480c2a280352182062424e923b040207346ae489b913627d234bcd5501a2033c18580d300ae32fc674837b20ee00e41a081fd0d2e47cc8609241226a48bc1678f7f1ffe152c85789dea48305ac65182ce8d2f33a428980c70d2e21cc7b54697a47e1a5c85789f10bbe27b24ccc99913351a5e2238696a47f27d484e89eea1eb05dc0e585890b0a015c31c85ff0c0248c405b8511191e0d942b190e521ea110425b523d859e059a91cd09713be27248c48492a1eb439402b9231016e14442fe80e104e209cc00c868502fa060406387c700ae33a404a9239007643d491dcc3703a948e673f82cf02ba48d67b58f7ca463034406985fc839716242c2817700ae0874068826d016e102c647860f0d6608740728bdb0c720874068826b01ca038410f81cb246142fe85f89f4a463015c05b8511246212da919c48323e548c600c8ce90a8a031c241817903a619740af82cf21fa3dae7b5819c82ef16240bb522f8cba0dec19e84aea45b0a8401d522b886611ca910c05f0f5d3fae13881fc9f9742a400c4ab99f9623042658ab89f97131425e88c29e3f3c7c7e582d91fd530865618ad915d62ad427c8bcb8ba619c234bc6910d2e19141768a9c876b01941da485b971e48845764177816a05dc65b833f0a1e42141f5843908fa13ac0bc84a282ef0b94674863910b605dc6468a6585ae04f2399c50f08fa13bc0bc8caa82ef05dc532885b05ca33a4287863905ae086609e8bca82ef0b941208e5114ca0d9c42d8057016a05dc04a86390b0a1ccc10c92028e670b9428780ab016a3084303880508e6006407184330e65308617282410c1e19cc11081d104d233a46ae830705aa3082914c2f1140945de264890c94cb216c02b80b502ee0b94674863906f600e48bb9215048229941108c8d04d6006290ac2910c1207f4038868494cb45dc02b80b506f600e405582e50482299410682210ce60384072826b00ae02d41bd8341067a41dc90a522385ae43f290ac2e5242a488c0bc80c7096d488e0c490c105ae47cc2899137241242ca90ac0b505ca488c0bc84ef2429488e9118188a2ef015c05a837b007202ac1728ce90cf61414285817f14ca0a4430581fd06820cf490a91770a26328c257830705aa18f40b592258cc606728bbc341067a47849125137a15e067689b910322ee2cca0b5cffd1ff63ea47f38ff71c42400c78d825d0b2606740b55215a26a4852532c2410c1e2edc110485ba11e0b9442d82410522015c05a8ce90c720dec01c81fd0c1201c4342818314c948969129227a15e477a912d0af223e480242dc057016a216c07282210072423c1bd485ba11e216a763cb79161a0f445a9485b846a015c05a817701560b9431c837b00720cf41a0822101c209ac00c8c8d08e6183c33d8ec710b613bc0bc8a64a16742bc5508f4715392996674815e90b71514859922519460b3c42d8a64a44b29847c850b3a16648927ffcfff0d1e3f92859cca321660b3c42d5225a43e0b3c7bf4ec7816a083476384ef244705a416f52218ba6478e22483fe9d9f13e427d8afa9d8f15146518aef226a32168e28ecf15da2d2458f914516f5216e3478f748b83143c763417785ca478c31c826d0b820884071843b0072321400c817706f520e641c8875097a216a905c65d090e0a8431a41778a1e05da901c50f090200ec09684a2a26b482c9019134a437199c90d521f991612dc242839ca43b057c16b50c58d2e43145af851716e5486e57683551691485e3338b1ea42b199c5768b671692) (ReplayFast.packedGroup 6 0x44c009816b0b5233a465f80b701a2033c06981011af648c410d839d0a8a183c33d867d1a82076c01a81c72182457c1a3834982860b041678f1d1e3e0e2c7ff4347a26a0d2208cc16b0b16044c00985a90a6e046431c816b0b1618a40598571022616a404a8397100a05f40c086310c5e04841a343978c4618bc1cb411982d616a400981130b16188c317811902d616a400981130b1614dc311862f09161de430385228ef3183c33e87788f6b06ac2a280e506151de63bc839d1bb11de606980e3016e008402990c1031114de311862f0cf6144429181198202046414e438b883e1a3c7a28fe11f3e3f8c70c80fb0715148e245860f020648ac5fb84ae8917439429185fd01c246b21cbc40f1996417c2574349a47e199c81742d185da0c5a0d6d1350cce27d488c89848227004c0b582d0810f2674016caa11f362a72009c16b0b5233a431c822305ca02d401680130a161acc64686290cda162c1f5823704761de426a801907a6183c1f485c7060e00341268bf70b8a0a9419d847903821d448df82168027004c2b88631005a02c40438113023b42bc89a4087802615c401680b1016a025408e8087007606b475a411d8026161c08e4347a0c637f401d411d816a00b400983eb0ae2188c31780b105ca16a46748639023a090490a818302fe18c43178095069242bc75983468693025475a8347824200ea08ec221023303840728545073a12ba043c5050231004e0b5858b03ae00b40588013226a021c857811399d20254759819d007621cc0948e76810f33a404a90af1d66067401d8fcb025248f2009c16b0b1608dc11d81d7005a02c405580b505ca16a404a863900260474043839d17ee439487580e501c610f4307830b0ce6266416781131fce40043479002823b19b428286850bfe047208cc48b02ea04648a584ee823b141433684830c6a046432e8537059e474c8fc83e71ff6400c2e28eae810f08ec05880ab016a0b941f58095010e489c08e8487007606b684b8eb2823b025408e8779215e3acc01d920d1cfe266491592e2823b19d431a865d060e0b3c904408795de027442d401382d6162c11b823b03ae00b405880ab016a0b942d4809d00263b4c1ce8bf721ca10f430792330cf63f02009c0870025046628291f309d60f9c0ba906282273fa461086671691021e282862d012a37ac29b853b07ce031c0ba803b0cce3aca009c09d15de216c91386270c6633a404a90af1d6600ec7e584af060e0b3c1768ef7245638647e18fd31fca046408e8f191d6e066c0a39193049a1084009402d85ca05ac67486390ade162c11b823b005a32341e983e9027a093404886b30a1600dc67482d702860cb42b186012212171c26a8019084e17148918325010e044c190402d8f6a15bc0b5858b0b5218e41a3809505ca02d4055823704763b741cb89f7068a12140168ce91e261de430786730c6a0d2431e865d060e288c13a80e7244a21cc0d64f13872e121401c8ce90cf619d40c1817f0c1e18d47f585fd0cba09cc167815f23f53b76242802d069e3b74789866d07c61a1431a85ff23ad3c4e0f98439096d0d1e3da856f02d6162c11d80ab016a0b942d4809d0c723c4c8628345068e27dc3bc860f0ce618d47e084ad23e5483618382cf2419431631c816b0b5215bc2c5823704761ed4789802d01560b9404a90c50cda12243428635069e17fc1f191d78cba474e1838a2304ea039c29d90fd82e613aa1c5c5930715431604e82e5016a3f04789c039015602d4674867b0cea3b748f88c0913ee183c7f5865d060e0b3c87e47b58ade05ac2c5823b0b5218e431986270f6a332c25a4c219842474c90b4edd8cf6141475dcedd03e51ed6172862d191a00e401b82a30c6600b405580b519d2025404e834f243627dc307867b218a13bc8f9817902e610f40af80e705ae092c0af91e320063aec7fd8fd71e923bec3da8093084e3c4a862caef1f82298489a8671215e48b464590c50a261a548f786450b7e2e227e0caef10b6489c8eb923702d20624091866723de19c42df8b451f822d8a90dc2e50c5a323431386330ef210fc28285fd01c246028fdc19123c744dc89a41919d763c6c7108fd71f523d249048190a3af42bc8c9c2ed2189216e7f492172436199c42d516d80be37c43d746db9df638847eb8fa90db63d220b5c5a902d544b65408b451ed7084c8f74ef194be2e3c58f8ef116cd1cce32d8fcb0c690d06176922882ef17143aa416b82ee088c0e6805719d218e41a081010c06182405b829d0a22101c1b8836501c20394131826500e21a140be81810ac60e7406384ed0446073402b835119d23dac857816b033a1ccc91e416ba43a05aa7b5d1351ed6199c5a4847716cd3dd6087819519f90d060bb8223039a0d04359891b8a16158a1a0c5890b0a05dc111835119d202741a08cb7067e101c6aa80d101a635ec9848f75059e246a2abc4fb0aad43d617882da9eeb088c8eb4e8785da44621a0c58902ee088c1a88ce9013a0d0418382cf21ea0dc46aa80d1123708046f88e871eea0bc4176891a9d0f25cc4a0894f0bb63a1a87ac341059e0c1c2c4817721ea3dd485782ed2326441e5488f63154143d61678589226a3df26f8cdf1220e3d6a1a0c341012a015c0bb822306e23554066858506ce35ec00c90f4a05f072c58f8aa5205e2612743c4fb23c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49a47d78329058a436c2d485fd0bfd173e28285110b9d1c9e01a8c4c85eb1ad417180130c720bd434286290b160d26726818b031e025c28d811723ce016c00c833f00750bd6288850509e2004c17181a50b521ad417a832905ce09d60e591350f6a42bc13a922f1651072e39681cb212e2ddc3bc89de839742bc1a481ca85eb004c393913505c60694282851109e216a417a87b5a15e3dfc5bb877996162dcc5a880b9842602e217ad0af033a0b1417a47278e4e141428884f10e5b199c0b3cb4902ce2dea393c01305c6069436dc51109e242bc82986708d7b008c01c8ef28bfb141428885a90b9f17f427885050a22173a2fed0970bf9173e85782f583960bd41a4c2750a450bd6178920085d705b47498d371b79069614b824882db05ac6e781511dbd05ae0a281471bd1059e5768b1f228a2d9a05cc3d10b9d004e0b380b900261ad431c82e30a1e1a1467482868173004c35a863905c6059c287868519d205ac0b681a50e4e02e20d2cce900261ad431c82e30a1e1a14196854724f60f4c0488311063a45941f4833b22ce474403281c1208205e409882d321d20a9417b874d03761c4c38791ff0e3e07dc20c82ea817349ec1e9809100aa19b435a832d1a5e0cbc0ed80b70072070c28d83ef067601c4108806504aa442498180070326147c05c84191d1105b635a863905c6143c342927b07a6024433681e90032095c1e791091f5e1aec28f83ef016a0dc4033841d1df210d400383a1034a02e40b642758396145c34a8645037335145c4416780260b8c0dc85a905ea14142858511030605fc0b3805706f600e435e81cd04ea35520b3c5a919d2162c2b886bd0692059c8f18f7c8d7b1ad414b8241087f1bb4195434999d2087c1a4831d0d6a10fc30781032456416221fc273087d0d260af91e3069117fe8e28ef113e9072e4dd89d5039627221a4cf691e2a0b647c142f58b521ad417186390d0a18a42c586210c56434425a41b980261ad4171831119d218e402a927b02d6142c6468589065a04f41e985a905ea02440bc8211032606e41698d15006a076c1928223052e018c1f4832b049a47443a682f7221506e6196854700aa1ad41888143058a06e451185630e220cec300817d221246f412a81c10b8e088c26a82178b8a085a0b5c58924f6004c35a82e319d218e40b5818302f21a141a483d286a71d2425a43498cda1884315821105b2460425981ab03d105ae2d480130d6a0b8c674863902d60bd433a851106920a5c697832b0b0e057c1a982d28bfb2ccc5858ad716422d4217ad27b00aa1ad417183110c721a143368435027a0f4c17a80490bfa076c11180b5052e3ebc1f4801909aa09348b28335067606248e891230516043435e872c8bfb0b8c0c4851b807200d433690c12246038c245d309003105ae2d480130d6a0b8c31c862b206e1a142828349015634bc35a85a906920a5c195816b05a60bdc245843f8bfa212c21f44e392e62b6476388f900e638f21a5c34b07c9122e719922b091510fe21f84b6891727dc25b434980aa02dc65f8275820248c43bd416b80aa1ad404a82c502d602dc14b81d70656121424390e7007505ae06880cf02020c3c195401382d63224009421b8a1e333a0f8cf6b16c5072e8aa89ae810f3a543318613163219048198b8a802705ac00980870d66142c2d4856302fa009402a8bf71bb2162a0e3c6b319b906b6289855e82fb119465f4113a2663472059c26f03f9021e04380b3090644d4282811302d616a4674863902fa162c31181c7035a07c20e3c483038d05f62d480130fea021c0598483226a1414336811319d218e402a81db24f6072432e82cf02fa1a142ff8609039602dc06983e703e342bc27788730339072e32e84830a0a02540568c2d23a505f60c08167226d02ce04385050cda044c009816b0b5218e4059805503b649ec0f880ad039610141ef821b0c120a74342826502fa120c0e4865d059e359a10dc05503b649ec3fa8ce90436120c13a42b784e617f213ac1c30a0a19b46748095039213ac0be81730d0a039c2ff827523a60adc15286da8437332c33684e309ce07240e1865d060e0b3c77d8ffd1fce3fdc78d8e211fae3ea420e80f50a35072e24181ca83e301540ed8ce9016e034c0808d7b07ce120c0e1850509de21cc91140b382d616a40098087022618e42c5862f0ae202cc0e3c1c70397141433684ef081e05f440240b38166188c31781cb17da47ca0e5c5050a26452c2778169246e42ca0c8c43d073902ce311862f012a3ad40c880b3007605d462381c7999637620c8c191035b332c0f883e68323141427781690cce0b7c08cc1cb13e9021e10d851102320154089801302d616a431c81db035a071c5308087079e103c0c882e7215e2a846a58a9c8323182c0e18ce9003220140be8181243a0642043d1dd010d071e0d6805503b6070c0e3803524f602b42888ce906922fdc202848b0f6a12da29bd12d1391148e6a28b628917182c6748019100a060490e8167226e48221a4c511081e332c981905f01ca038c21d829d06164304307867d069245fa1cbc647192906b602a81db0386071c2888ce9226a2a7c0d682e7072e182c2028019100a060490e9208872f44d454f81ad05ce144420783cf217e0b041cb861114b22e3c0e585d50b990e5e331838b85d2297a10dc11900aa) (ReplayFast.packedGroup 6 0x19c41158318999f0a5414780e6995f142c6bf4cab89ee19c264ac5071afd3236325869d04e637fa637c04d010517ee32985fb0d3d311630286a298770fc47ac45618a6a15825a8c5f518dd2c7e1ef84e8954b14cc5f34a0785fe0bf407349f59d162afc2638b309137145c849472d8156392a35ec05121b1181e02b805b0275105604a809b0829173e04b809b09dd12a625a819109650af6645863305790f6607f80b6843329a42ef8a6a83970b8c61d40e183560c2a016cf8316a23e4a009c02d05ca072c00980e10a1e08641b884170b9e11a425483d9027a0b941b8850f188908662d482188b9f143c82582d684331cb4016801305ca086425481d701c21f140ec85158a1e1204250427587d6006210cc02d05ca0384009850f06ce18e42c48e09048e09243428269184e19b41f5807081c316a40704167831e062c08b8d1481c3004c01681670a2a075c28882e50c720864122822101c2181c016801302ce162428a4219802600b40b3889b0a29059e009802d05ca08640b38245041a3a9416f4219802600b41728167049209140e2867b0a16173a0b3c02d05ca004c13a81670d7a12a20b3c219039609dc27885050a16059c39b91de87170e2c55245158a220b9431c8249095218241a4868484331454288802d05ca004c31c821903ae27d4122822101c2281c303c4170c0e21ca503c5150b1208624fac5150432226e28886bd805a004c35e42198a2200b417281cb002618e41238249095209a414c829106ea021408c81d1113608624f9c0e303e6006244dc2cf1136062a28ac02d00260b944fa851503ae18e435e8245044203844f986b310e51af60eb82e50c721ae43049215140e038c43945158952091c04c82490c72161430486bd0a2a1a1258cc5710d7927d628589f3a15e44d433345cf848a088406880e504da173a44dceab058112a612382490b160a442b8822084eb00b4172801304ea00e42c4811884eb00b4172801306f6008c0ec8119848e09241488220817304c42af813b023e128a043c1db03861e72016c5a909521acc13a8caf005a072c0438b1f13ea176c08c408789521acc13a8999017100b625486b304ea32bc0e584a90d6609d40098639005a226c785808708fa32ac0bd84ee810f42bc4f986710cc62c6432084f716c100b60e590af09521acc01682751e1630940d68086913732341a4862b19a914de2928c78895300b413a889b0a6e44d41b88db509522dec576813122ed14de44d8275002614dc1b884151d92105a29bc1cb005a42bc530922d1efe325466784bb0a6d325688c893e913700b469b9135113632546dad06f217a2dd269bc1cb215e34da05cc1cb215e02e2622c6391cd900b62d4802c930b3a046ee912b1b6900b601686b304ea072c009898508ca416c77e8c450a4a39924c2cdbd13e6072c3338119954a27d44c281190ee709fc11640b9a0a602e43b94dbd839600b43598f0b212e414c3b98c250171172e10985ca817302e41769119129a25fc4c089671acf0f4478440b995422a7453a80b9151103061f480c105e5355623290569a971acc4ccc5250abd00b62d481cb1a963ad401682750026359c6aa8415082e026c77c842f08d23b0c23e84a7190204b44cc4d679a9600b41b88d5593e6199c5bd909f163d32565bd8c95163d352e2d4802d04ea072c0098d4b06e2105420b809b1df210bc2348ec308fa129c640812d0262021416b8999005601ac52c81db22d9266631c803b0ae2162c4cc860b0c021b6c8e94d4b8396425c69bc7731a96333c17691191a6e13ec4a64d4b933a2a4453a8c958bb6427a114c135095100b6333802d171e27d45a48f6316f500b664a8667039609d400985a9045210541e787730a6e00b466784f91a6f35147438980845316a433381cb002616243b98537220e333c27c86710baa08a44c082e72231333e7b58b76845347bc17682291cc51dce4ce89ed0ee627c264ac66720a631343384c858cfa063a626cc4d166613ec57c4c4d89f213f45854b359d9e2cd427e8b0c988f13e44ae49998cda26625f6cbed1ee5308617482dc97db399c1128f6896a31a3c7c84b29a182045c2014a9f89f213ec5374a5f8196035c14e4a59819a037414e4a078c72182c30486850cda4c240f98365082d26667e588da84c3098410e48db890641aa439c6852486062a42dc0c709d91fd677c83e685eb039417a47b584260b6a3bcc1ed150d1cbe06791748e5b3ad48578eb28c53038489743479af6343a13ac50f0396142c288850509e216a41a3922705da09d217ac0d30539072e009863905c61ad40e5850b191a062c0c782f523ce47620e5c6b505c6004c31c81cb0a1e1a1439686b50a1e0bd2060d101018208941e9443f808e281a17ac63905c61a143148349087e162a0e5c6b505c6004c31c82f503961a1421f872d852e450c19546db838a087a21fc2e30316063c28d872e83970bd435a82e30026072c14b81d7087e09122ffc2130459072e0e586db226917f606880e50b9f11cc30744e3834e43020e5c5110a0a13c417a86b505c61c9c2718d150b52173c19482e70395173e288850509e20b142e78c8489c70bd439385110a0a13c4009813b02d2430406783d91f5e17f417585ff212e138c47388db11dd17fe4848d93113117f6282851105ea0b8c35a801302761c9c86081a70656)) (q (ReplayFast.packedGroup 6 0x1dc8f586d70eba05dc6c2cd0d199105de14b823b17f23334383875719a610e40bb83d503e505de273817718d12fe631b91be82ef064c03b86d30df2280466840a384460a5c148860b1b1a010c1a891750cfe1a0420b80a317fa2f841d78233234e365c03b86d70e0e1d5c6018177088234345fc83e509ce062a686c3f11d8505de60384212296113c1f88bf8814745d431c8637052e088c051839f075e0e942de8603199a36546bc858d0466343412c8ed302ee3612051c0430c6e46b466680a30dba47ac03b91bf82863a8a8d6c74f234f18ec0a181511a2a464a6c6c0430c6e321c650924f075e2f7405186dd23d601dc473c14311cd05de19a83f702ed301631c8681053231dc60280951b1945d631b829722ea469c09482d6a34f18e460e8cb8a2eb45d431c8c1d19a1374e31b8dd2a2eb45d4037829706d6057c8c9c63705ae308a5e7c0f7179d461e1b58c22a2eb00848ba84431fd146161b58c18a2ef2f341b58b94a2eb18e460e8ba4976b18dc1678bb4847f1be411f516da4a6113a123c2691aae091a8afc63705ae2ed26cbc039004a365a7ffc0571ffd454633f86390c760de402e8413228b0cfc1bf4729888a105c5f98d611da61ca41f98d648bdb09642f65137802e0e22206c103081a48aa899c10718dd44be2eb89a0a25b06cc168512b820a442e0288084a20f041404447d78ba217643eb51038a163262412c50d06e210520f2c50b03c9208e881882509e6208a881c4f709f620f2874c09501322e6a873c36d17d5216e33680d901aa026c04b885aa1cb142c6094ded988604ea6d0cded1b4208946f750db81ae03540138304a1a30b9408c50c599962fdc20942a3807200dc1514e51848e09247288c04a02b19bc76741e58cd607925a7c3df0a4e13a23bfd0150efe2d3a85fc5390fd5230631c88c0998b0ea46624393872612d2859c0f701ea34a2855cccd0c1632d21ffc5d707fd230611d81dc86d70dac09188c102bd42862a88c869e373c6c03b505fa31a1c4c50048c18c32187425a83c31181415e85c87649fd3186430e84b498bb12d460dc6810786110c67482449183048c33f868119d2063a1b5c36b02aa054c091867f0d0223040c748e785ae3242460c6e917410dae46086371fd218ec472849106d6440c31c88ff0b622414471c5650afd0dae31b87a50cfe19e482f867f0d02186c33c863720ae0dac60d82d32102158c2af832b05ee31721b5c6390c7634e465c81dd183a01740f0803907020dac1bf48c1a15618ec46090bd11c5230631d85b11182131c46f90a1215e239a855c4c1216642bc85550b3a16642f42d88ff6a16719fc64c50ab8c762ae485088cca14f176476750a18cfe35fa846c3b1076635a2837d1c71b9941ae20383809a6f03dc69b505f8a62157a82bc67f0cf214b422f855c861319fc33c8308a0972d443b7502f8a822f9a811cb3b1c3a2db2800c4c12001400e5688e1d157540062638b2c9fff18e431d87769ffb14b48534ffb965e132c4714ff7897a13144794fe9824619fc34090b6909f186430e884e9fc704944824e4b8092392a7f0c65b0585165632485949faf18ec172908c9eef17747bb4fd39bf20eac7c54965804625927e1c50d06e212827e0c6550a861a8260dcc1b05ad3ebe2a781ba9f37070c6214f9388f647827c8c63b0cda14043424f839e222eac62b4f6b821e06548554f698d0609121ecc04b07b13d8e245833f00313bee23d8c8a82730d6c09c4ef5822e046c2754bff88ca2ffa70bc26d044137f632481ed1bf9371e02790228e631be43984dc59b8e055c0a58efa9b8337040ab814b1de9370670b8dc490eb37040ab88749c2f053470b4dc19bf605346e04f3d80660df278fc2e303153c7621c84e721a93c6e36986fd099d3c6601f80769e2b10bc83d4f138d6e141c2b14f0b8e0a1b8a784c2e523713bf63578562940303ec5004ef9809a04da779cb69166e12f45bf4b9f874e2e7a778c33f22953b9e031806505613b7e13882009dbb14043f44ecf8cc618442be4ec781ea0a2403c4ec38836113a75bc66d22a13abe32a869d0a723a9621c83e4912318cc31384b2911b3a9444884bd11193aae4e489df097e2262752c4cb098a270274ac48709693a4e1708297234d0dae2318c7710420f5405a82e506d609240e2803a9d1714e49194e8997063a062eb8b1a9cff10a48784e6d883a43c2733c423066e0e22731c54d03323692379c0410de5392e19983a3122712441ae47818a021e0243ac14b1dcd215e1738f3c80f703cc03d8041122520e627c8eec8fdf193c32a880f1c961fbc26590af1072423c3d347ef90ae398c32a88751a3a144c32e911f0fdd392e42b8e4b1cc61e3406e80db0cba19543f78875061a0bbc1678fe69cc7193c4004e4b8c7a198208ac115021e1252710c593088d3826287907c9bff1434250485781be195406d8d1d0a8a0b8c30c8e4d0a0a320a429c65500da1ffa311c06b0c62188c15f480f90a6215c02f85bb101d37f617482ac90a737f485e88529bfb017c2d8880e80131074004428d828a0a320c3c0b5030d31b62878c6c9bd717448c34dcf8cd642823c3c1ab0f0d36f63578cdc8f7b03b43de4c8d8d4a323229bc4ff0a6d36d632886af23091dd60a487749a6f0ebc02180768d13052c00483a920ce1cf400b80050d11023e047911a8457) (q (ReplayFast.packedGroup 6 0xe410f4c399e4a375c1028f2283bf00d401081de969b013c86c4b0383561b8257ec6b3205921063598cd8907b175c2e88b028c2330e43088641169a1b8461c8641169a316c61f8643187228dc3088303060220f440788410c7a17642eb89cd15fa1a9c8178c77210e1b0a62dcc390c822d347678c3f8b522d2a61cc61110821dba5eac2e503111846320863f0c222d4c5b08c3f16b615fc5ea85b1159d2f561ac8c3917a9312e02c804f02c530fe31f86410b522d8261cc47b16552106420863f0c822d845b285a90c7e38fc5ad4bd586a20d6466a8b2a908317c44204a3b882e104c421c33f260521063208b4d0c82190c51d852f17aa0c0c42088430c7a119a611c42f080a07ca60dcff71ff5304635b8d6e980f0a5c1934c059c8639143478e24980722341d78e36871737141c54c0188f63f0a5fec21321e92fe689490ff1665044e3f7811280ab040402a80b70a2240949274bf585c60caa5f9c67b19092fbe0d3813a97d3101465f80251da92f6607d8bd897cb057c16645218a9e14825c8c043075e2e4215bc69b056d2f8603680e700660e72449c33d11250f5e08483d697bb0a8473b44558a9611525d6c19917592f5e22683ef20922ee6268851c87af099c90342a781e6055c03b421784b2085a007c25b001d07de0e982208283106c19a83d6802310743ae91af21e1003e0d08063054e003c8d9917d23fe00540fb400f801e00440a04bad883e49d25d4c069020a039a5cec19704a21c7a5c8c0f700f12ae607e8452937b09b421d83e7007208821c6c42b07192646790808491cf100478a48df8dfe1d82449c3bb0d811b0e35380e716a21b0c5f3488d911a38bc1d49018911b0e841d28e40833b067455c913b099a131c46f486d91261d462ed88d28e7317642eb89bc8e53175c4454725898a132c59647018a9a40ca375ca8d097a29ea346c2ed152d0e2e7a48ddd029e3b621a0c341071514ee0a7815502ae39e226bc53b0569115620f8bce881f394c1128ee287b726444ca84bd13390c164468eaa856b141487e41ef8d4e3f0209fc511081d028e051813f174207bc09f8c1106d632920f7c13f053221b4648413f814645d431b863b05320a5c09f82a5059e2ed403481ef009a3be4042814318960e7c6e98195056a350c07d855114021c6438387570bda114c22a8d491a76106420d83ef180a34fc29d9048856b186430e83da83df0a5c31b813f054a0b3c611836b1ba504fe8ba8297027e0ad4182860b03dd0c1631d8ef909ad091e8c38d4683df04fc15a81ef05320a4414b8161009a1a348748247046a05e41828cff18e60b6469a430582c205e402680850286187439c82010dd60f0c38081ab06091c066258d431a7633fc6398d491a9a03ec214809104b2446a375c06b0e51091e34082990e86091a15ac0a3052e05948af413f83de028c30c86810c6e187414b82d7059e0ad409f815f17721bac12385a309691bae11a8bad02f20b645ce413f8c162f1c14b86370dd6302c0ca8c3305ae050c617905f027d1bae5e3822306d61c9411d8cd08d1b18e434641ef814607bc5d48cf519be2f1c8c244d78c6e0b5c26b41ef83de3fa22f6c41d0aa20e9c22941ef8bda028c33f86190c3e1a0431b82970dd60b5c1678143058607bc5cc8b91011a03b47e387511792180c5e9825d0e011d46036861d1756322a0f7c5ed0dd62f1c30581ee8e1b00941ce41ef84461c9438681ef06d6302a0f7c065044606541b58bd70c06309c2218c39185200f412e83fb03dd1ca65d38c8a8e4b300462f8c3f18651c365fe8c2f187e316a375c0a30cfe186430f8299052e088c15f8bb517de312c61f8c23009a02146a38c9907820ef46a184171a7215441fd8a1c8db333441b58c148bdb17b411a80a30c32187c14b82bf0dd62ed22f6c6d9046a180c2f6860b014618dc14b82d70e1a1bae3758fe88e1b050c5cc8bad1792024407d8701884233e2375c04b18351b6630182350146186430e8bd3009631722f6c25504ba345a182cc4b18e633fc30c861f060a0c2c15282bf0d0e1bac03593050e022d4420c8be70dfe353421c85ed1a7d135e8c9836b1a8d08ce31b8ea282ef0fc468685c50eb6331c1eb40a385220a5c05180f301d6321c9278bdc814718e431b860b014605dc1cf86030b7a08cc11d8cc1199a3ffc66242338466113e66683b319a108ce1cf867f044608cc8a88d69082e34146b883a904b2358439485a31da61b646728d650e4a070410b41778146182c8ba86390c760a4414b822302ee33346b48ca1249e08cc02e91a717fa365c7688d7682ef028c8ba8297044605dc26b844f192e46b45f9444f8466365c31c86370c760a5c111805d07020fbc2278bdd11ce35da227c63900ba07840e1802b046645d414b91a70c7218ec6cb838107de19fc3408637052e088c0c5874f17d22f94227875d23fe2fbc30187a9059e301c5fa82a50ea1113e3ab844f180610640d48c0489af2f845fc874e82ef028c31c863b0476330402b8177067e41aa0bbc0a30476330411a8cb101220a5c6438bf900c219fc31c863b0c3a332420d8d8d00ee00140208c1502f202d463484ef05b20de40c98cbd193205dc38686ef02de096426b8cd71096334a0bbc41b02ed363620d86d702ef1c1c3c28cd08147182c148829704460d440218d8d014608ec66683af17f2) (ReplayFast.packedGroup 6 0x10741c4463f85720b5c0b146238c4618fc3e0466180d214ec6df81491b5d18fe2dd92208c47058c32f82b905ad0e2e0c48d3d02750ae6330816307160b2415c87c1217a1eea15cc62308c20e2c0b182c90c7e197403582b90c660b0c173806d1f2620d4241884709ea213c35f88610ff6393408986a70ce244642eb87d9207220a231fd0bd0cc2058c1c582c90c7e219a230d09508c11afe2db86228c7f01b433390af10d612dc7c9852f0c7e20c2330c5b10c4518fe25e880e8c47058c1c582c9088f017c22385a9102638fc40b444780be3acc85e88148717017c22387df071620643fd805f1a3a144c3c6852f223e2072230c6b308c211ac2db91c8888f1afc0b1438b9fb2058a186c5d70ce10ae603691e082c70c341c581630cd21e943cc8e0f217a1e820b1c38b061a01a422381231002058c036806b0f4a03bc61b86610c7e190c32087a70f221e8415c86230d363a5a61bc7af107340a43c84801824641ac3d28d1d0a5e42bc3d34447861a0e2c034844702ca1e92223cd1d0a2601b46ec848d00d220e4407852f02ca01b40358029003a04dc3d38eb91d3e111c71087a08f5f01b4035893d194519a60348164871701a41c5430d861a1dc461b430d8ff6037406d85bb0ee20c3433485af0f5e0bbc75a47af80be01ac40a8ce70f5d19a62dd8eee8c9b193433447fb9d6216c43fd90b1217a2002223c06d00d6111c74b50b18b763ac284ac5071931063602d818c87ff0d5c1ff506b80d2058a0fbc26b03ed417e337849aa0b30c0c0f74cff99fe281c61f50578d6e157a787d02f1efd3a3e5ac851716d91df6340877c801b003400c4d0985ca092246fc1171a1117be81f88df0842094c2f74e598d1612147474e55a4da09123c5ce550f1639641fd8f0ea07f10842294c5588760f9a587c09918a92bd65578af506b22c3a5d7c63b175d3fb67f69058a05f130425e89a682a304ec0c7850509c501d602080f302a201d2792c091049a46ca689cf251a26399a80fd01f1626176c4f3501f8bb2175c4dd4fc3a33e279c2ea8b82991f144c8194a3b9f8618bc64746838d0628ea7e7c4c91f9d40460928dba9e7b11ec79e4fff8caa0cf4099839c9e7b12847c98efb067a0642095c47b19263e4c095833d0941215e00f8f3c8aab06cc84888570aa93fee16781609fef14c46454db79b6e053c7414dad829a36b2144c24f01fa34dc102828886171a0c33e843121690af618582bc9feb17447674fed832237627e3cfc70e253f6632f82ce869741241a584b48f5301742c487a89f8f46343ee4d1b965a1744598425b8a4a31d212bc25b04ae3e520fbc6270c3e18b431981f68267150468d412b825604cc01d4e35832638d27a7c195254917b607d85ec9e9313e47a745ff8baa17fa396c2e30e59266628589989e4b108c893414187e2050266ec6b719b9316e35a8c5a932304144c8440d8ab21032060d14301812d3e27f8b4e9e3303ac78c4185852e0612791c655205d354e6a9866d20e600623bac10f0ee9348e3568d22869319dc1a440b98a1602e24ccc67d13313c862ea903e9e2b1764117416b829205aa46dc66d11b5069617081a488c314242304f0b8a8e4622782c29f1fb13c0e0ee81e1038a3da2771c3b913ed3b8602c90949c6b03b40db405584760152716c15b22651da611287689c53015c19f840706f9300e0d38d0684db09b4631493d8c4a24f2446cc03111a0eac1d383a31c59300e6018e2907620eb471a4e29a0220ecc7144c039806404a76ccfed1fe91576357855c9da304d409685729d8709bc1004eab867a455a652c4bd08ee08e465284da9d474a141244e79888a0f3c09f4c7b8a7214044058ed318f539de32785391e09394e32490889c8b17c461e4e43838a385a5f3c53d17cd38ae14b92850349377603f80ab0215375e17186b51f21372e1728cc28e470b8c39144478bba111a1c1c2e5070537160fc81d499d71adc28582e319d630426d5c167049121262b28848908318ec4204c758d6631d2601cc03203d301e17086b5180d196632c84b4933717442ec899a9b2f16dc00946c781221b1a6cac2a31811363633691169aef17444d646518ca20b2435686689adf3cd4774814b1c01354623d8c930942016c1be833d0969312e1a88c88810f433c6258fcb010d352629c8daa9a6b011c1ae8f0b0141345e2ef91a89a0b0b246af4c83a10209ce35a8bf481c31104139869b1a2e06ac69a80e105c6063c6a48d051906025c8d290810c76045c18782c51df218040854d4d86b6160a641c27303561a6c68b8d3501c20b8c0c791e71905352613981ab0d36345c07082e3031e0c3c6e5806b0c3e3844162879c81c309cc34d80e08d1310743444d3f832a06da69acf1f0615345e282850b1095341634d81ab04e62e9c04b830b1e3e35ac28290b099ff281c0f78b508b3f167c76f48438872210a66cce2d07e638aa3c5ce551e051d963b2878b1291335602d8ea906fd103e2078ee08f1735443b2835512711d963c58d508e470b1419440bd899e1d9439190b90e260e2406280bd036d334e214854d0712415c26747ed8fda1a82662c6830cfa157a65fc3bf13ed32961f885529943398c8f682a69923054c500910f11791bce08886f2990b062c029818898e710c425b4c5d8bae174c5c24c5b85c23e4261fc655233114ae29582b4843f)))) (q (q (ReplayFast.packedGroup 6 0x2b444278a0f1a0a23140d98318909f409c1098adc908f38fc56548358536421a3f7c6a70c7638222f8c5f10d4e01b431d866b1c1117c63f78adf0be2232c353806d0cd60e2c42385d90bae26bc41a8ab2908f2b5c098867109e62b3423e84a51f022ba2414c66b0d4e3f5a3f7c7ef105120e6353806d0cd63f5a414c5f10d4e01b433588c51052222476785d7117e20d61728bae9053429c46248198caa31922f8c38b0be201b4414866b0d4e3f5c80a8a6d135e2b5c0d9831705ce20648698ae90bba20ce1098dea9053050c1c585f10d4e299c5688829036613cc5638833141e195c29c909b0d4120ce8148ade8be319ac03686a71fae19c41b185f1135120c68d189ae905b0b14365482995be3b14568481d8426316240cca6d05d2285240bc54101cd205640a814f029a37946f083f11bcd205640a814b1c5e39041f88e3c902b3d4461d8f569027204c40a83f307e239ba40acfef07f639c2014c0291b520fc41fd8da6902739cc7fc83f71fe1203e17d90db0f35202e2718fc1218120062718bf48ff72abc27b8ac88fdf423c03647e785ca30323f2c1c91ce90e2e64a806c8173143c05c8c6d026232742b1855f00ae102c08f838a8fc31aac29a832b05361aac3f047b39e461eca3f0c6690f3246aa00ec01d161d1f7e00e8e588257007409547d9803a3b82043c01d010d1f3600e8ed08f8f007460147c1803a33aa2b9c01d0ae51eee00e8c828f67007467f47af803a458a1ebc01d07ad1b0e00e86c28e67007439947a7803a31fa3d2c01d1f05145600e85148f47007482547a1803a333a3cdc01d140d1e6600e8b508f2f00749014457803a115a3cac01d1f951e3e00e91a48b8300742e0478d803a341a3c4c01d18ed1c5e00e8c488dab00745d34697803a2eaa0f5c01d03d50ce600e83388cd3007484040e7803a039a31fc01d205500ee00e803a890300742404623927244644d4406d80da14e47458d211996202a2d9c5d9225d119e2eb85d115610c0e00e86570f9a0c0c2334529803a361c29484830caa14ac23343cd862a083413b882085730b8c8a6406d879a01b415c8abb0b5e2af431b86a70cd640e461a89a285730f3431b806d0d4e19ac81c86230c7e0ae42d984770d4e269c2d78d81135622243308d05130d19862b281b08c7f2b1c4d484f50be219c2311c51108ca3bf22d9c5d902d90f361e68abb158216cc85389a2879b16cc1e68623158e0ae64d28ac50bb20ae2311c5b3079a13d43118f0f2346387456846238c460d8c0b646238cce2b7a2f8c5d515b916ce036858f8d4e19ac81c8619014611861c18821088f07141fac2211c2e09ac34f43cd80da14246bf43638bb235da15cd0ad0ce101b60368aa9154e2ab455885d102db13d4338406d80da2adc55d80cd8bae32aa036c06d019a0d6c2eb87b70f1216bc57140cd958e11dc0668d210a2640cc56e40cd958e11dc56d8add0ad203346478f10819b0f442e98f0c80db0334553801d155213d44038ab30b7a17c469086e105ce06ac558806d0c860b6c6a28a09041a26841808f2305ca31dc8e780e6822744f412240cd819a2b1c55b8c710e8a2b2a066c4f7019a044c55f8ac107a242f455e8d210a26136c30986628227044c3db8d210a2613dc5748ca523822b52089c35b0bae1edc3c48ae2819b2aec56f847715ba40cc2898d2115b6190442c406da0aa1dbc555406b958246d456f406985f61b5202fc539096500ae1b18dfe805333646d1401d80da017c0b687e700d60f3400e80cd00da326c0149153026e044c6ba82c7005601a42d987b3024a36c473d814f1d3105b6035806d022635d42c685bb057101ae1e6801d019a01b464d802922a604dc034806b1b6605b21e6c06d019a326c3ca42b980be033403682c72209044e3c6806c805701b43c6806d1c9a00740158f0903b503be319869681bf1adc171832e80db01b422340db8d6a3f5a036c4610226214c23087ef2292037c15c806900da211c38b883508ee13c424c8d1d0a26136c288867107ea20a2036c0db019a037c16282b90b1e01b48bd85110fc101b606f80cd08c2036c162880f00da1f94416864320a901b606f82b908c21fbc40784f100da01a40af84b5024611d477690331065037e1e680db08c21fbc15c82d30f4a452406f87990f3603bc28887970c46425c3d3462388ee03346cf851320661e8a1e6c4610fde037c8a482b909e2203c1e68db910690f3625f81251dda36ec42340df8a0a0ae206dc4610fde00a400e80db0286452473e40db88c21fbc15c880f229219a43cc87a5097a141441c80cd01be036c87d85450f5d0ae606682e308c23934427878f022501ae0358db31d4d03762808ca8819b037401580cd003a1e840f040dd81ba18fc311806b00d2058e43a8c3881bb0374066860b0b6e326484a850923910376066863f0c460ae43fd806d00d601a440781b301ba132c25f86611c221eec61c8a590c1616ec17283cd106a127c6e840dd8ff618fc40781b300d2058a066c63f0572017c03480cd223a03740b1c2eb0f763cba06ec80f0c7e0ae48a784cb0c9e3aca066c0cd0572058c7268f0905ad033631f86230ff603740668069053a1f1c13f8dc11bb63b5c0a78f42881f36845f6814f081d1eee15c8163005234548a982d68c7f18fc15c87958b761e523d0c5b90c7d1e460b48c208d7f) (q (ReplayFast.packedGroup 6 0x143c28883789bab15c42c54c458f363112326c6b10c99363e0a78ee89aff381c1d18e049acf359c70583b11f69359e1d983ad1c09352e7b08dfb040a3dca635cdfb1f1e0ea47c645918b220ebc7c44c2586f22232601c58911192c267068fb7075e3efa55bc0ed2261297617e86c2948f291c7064a59882e07ca523cfb7074a3eea50fcdf71bf20e846fa41bd81e606f228fc3b107563e1223cc51f086a0e8423c46159db218546ea8e1e869f18c41a746159b1e0e8470d457b81ca4752249c57b0c2a124a181c52f060522be33685051b851e9e3d38c02913f22bc26584c514f10d8e1b1889f195e29743314363a2f6227c5238363211e466c518489f913e287c517c65f1bb5287e50f84f1113e45ec5178d7f1bd528be44f888922f6227c50f8a2f14b228a68e18a2894b313c46a54a2f9f02393a50fd17b113e222450f489f945e227c337917b06c6423c7678d86913f28bc44f917b0cce28d4522c5d10ce128be44f866722f6198c32085a9145d28d679b8a2c943f19c42e885d3143d205e40b84fd09f22c2202fc4830caa017a24cc615093128ae6748e00941b195455b49b585ca144461248ada206004a454c2e718d5229e0f68b54914b117452c48a3a1d21e2496980e691430b946f0489fa11e0d8a44ecd67230613d45a541f78c4e385c0fb869e908f3d9c41144b189fa26d21b1c66706c645ec45484cd098a284c5189045217a29521b1c36322f6199c25888a1098222745158abf215e22b2258d17b06c6199c4238c01113e174c600889f08f6143c87384a1113a0d9c33884c709ee229425888a2908f45ec1b188a708f6143c7c084a086c7199c26284cd22f6211c1b1917b0cce28ac55f90af1469211e333917b099a132c2878a45141a439c64a8846941b439c5064a458cce45ec26684cb148a393c1a88c950e8a37ae8578a52948b283482290bd148922be45784bd1165379631c871a9bc314146124ddda1de41840c74ddb8b6e32bc0094dd998623b7c3074c3f826a04b43d3426f84023b7c1378c3e99cf143c612c5b713592bde1028ce68963309429284b0902f2bdc27d8b308a87150c40b4ac380da2b0a6e8c0fb0d2915b62b68baa81fb03f481f476981d61da2290c41f0a412e7e07d8b9e9b4f03ec6d3468981e61a226e7c6b71235046e24e811a9b83142c77e4db98cee3952099c65502650d2633a834895c301b45704db38cee04626d8c06122d505de20d8176891f17442474da98c9e3542379c1550de52e7607c8b9c97b306645ec4521833214825cfc41d173d369e0cc8fae9b473dfc842902f098e27023bfc77f0e8a3fcc7e648cf86b20d5c4674b7996f213e45a34da1967a13e45b74d87945a13e45214d7793b213e44e14d4d98ca35341098f5e9a9b084c6a64d67a3062cb26a6d02116612f56098850f17a934761b68e4e9a0f13e44b54aab819e2aaa67fc46f12a613ec4a14ceb8cfa0902515ca2b097a132c4504c45988a0caa673c24f1d8d3366317863102411fae2a187ea8c87190c3208a4c999f0b4c3c7c2e31e461ecc067878e99533d9457984f716452c1e54684f914f52ade26b85390fd91f8634d87e0945722942628a2a9347268c55b8b0696eb2d0c25e8b74945f291425e8a2e969f1c945a74ca58c72409250eca2709fa28d250cca19143a13f45154ca3948e13e45184a1989f613e450c4c8f890a12d2641c0d1019e034c18787ba8bdf03f42f74c7f93363cb454a4ab180b200ea4d6cdcf0025268655889a10ba626b2558c5d50bb62ac263cc4f7158d31de081824498e305a404e8f1e945328a427b8a1898cb3c2c7ce84f51399312628790e69877121c6064301860217dc8cb4c398a161adc83e4c37a02224d208dc11b24090c7e4b684f912ad0c6e18d831e984306ac2a24c0d8cba12a2601c7951ab92fb632f8012975715bc7f64ba788d2116407340b98d6602e25a8c5d31acd2d3e47884bd11c12c3e1b0879695ab13fc3424abf88d6439255bc4fd16592aae171850502e6321405b8f1e89af120c26b4aa782c205940978084928f0b8c879446f89f213f44a340c185c238aa038c0710181117622e846f01cd296607387891bb9281e3748b9a88cf281c2338adc942f143c31787cd0945282e0518628940f119c2e98aac8c7f18fc2b145279b3e110461e4069858a01a21f1c52709d22d3c7e283e31da920b617d882c934713ec27c8af2918b0be40734395872a3e4a45fc465070647f41ea805d228920c6058837c8d2b05147b5455f8d2a213c50a806d15da0bc4323855f15ae20c441c87c1159920c656f8ac109f220c414b806d15da0bc445f8821041a0b6a45fcadf11370c345594695909e157c56b806d15da29b434a8a148f230bc444d469585e2191c41c8695159a144c282879118f1157e42786b300da2bb450a82f10c8e142c2af48898d661194435c5090ac5219e2eb8d4c8abf157c2898694909f45ec427486185ca214e05a85110315213e0368847a15e285a3e0c2f12126144c3e082dc9073145c34a47c182d21e022f8c6b717e90e2e35b832e86c7282c262889c863335ac3e08cdc82973bfc712814b1e9501b6036850f063219ac2f882b90c96354218cc5f100da0c6428085af1ced0c662f8838b063220e42d78363109e19c42798846909f269c61a8ad2863320e435385f114ce26a449c827f0716) (ReplayFast.packedGroup 6 0x25c68287710ce619ec06382bc915f22bc4a984f512bd22be27989508d970b84365412b88f63c14095486d846231c416e453f8a7e367a14dc36f053506362878135031a12921b7c13506de1292427cb7b09f22d22194c2e305f20ca23cbcb7309f62c5a1b9c4c30f5908a6015879706e608a2407ca8109f22a42258c9b3096227023efcf851f0e0ea450f47cb8af22bd41ad886c8e2f1a2c3ef81f912791a66623897287bb11c405683dc8267444c099454394fe13e4547453d820e105a28acfeb1aae183a1ffc35906ae29ba1c3c01f00660dfc20a433989fa29e214dcb0f0a29099e68a818e826729dc2798a78825300ac3cb411d8a7a2c7a02fc11d00be0ffc32f8ba3211e0b8c09487cb0d6a320c5d780831ca904a609a9194823b017c31d83ff05c61444191405f87fe047402f82e30a221aac22e8d9b20da02d4230829519de3c7c08b81330f36099a02fc11d0d560ffc288866b05c61a1432f829b065e0b4c19c90db05fe0bf41c38133101e02b4201812900bd04ce2a08132870f1aac83f87170a8604ce09983868bf314f42fc90708537047419c829b1e46203a19cc11d0d560ffc28882e306561174301869e80bf017c860426788ba1a8434f81a904ce0ce486084e7082504761ff811d016a144478f82971d26314c410445d8c42397a08ec45d0d3216c408e90af2052237a34cc45d0d324712405c1dd19a11a662bc880b0bb2277425e89c689c704bc8ca4305a14e0c12184c3091af9117644483fe888f00e4735411d8cbe04721ffc65f0af21ad41ff8027131a362c14b8bf505fa0bfc22386530d3211742de4447852e1ad4361844723990ffe35a865f0af20ffc013898d183a0a5c62d8bf509c634bc5ea82d287ff0ffc85788ae87ff28bc14b86b517ea009c2bc82e3209e142c60780c1220602740558a1d088a213c85783fe943b38cc36a8fc487ff45ec5138a1d07fd28be2bc898d83ba009a46fd0a7131923061ab858290db0d5c55e48358af221b22b0c6a90ac107de2bc8e0e83a307440fb4823806e30ea3f7c66b0fdd1f862ba8dc488ff1ad441a402b88fe00aa3c7c66d20e60064335843d184219cc33a8d328edf03ec5d64177866a05da2fac5f50f751c8e0d488de80ab230402a4309874a35b2117c18f022e138a013c22f004e0bec7498121045e009c29386ab05f61c8c184876f0f1e41643dd478f9372208c338476f85c62aac28287bb1ece3f6a013c121045e1aac32f8027052e360c3968bf505fe0bf43cc86c308ba194c2de46438c86198a013c121004e26e476740278242197c1178309004e1e3c169908f146a199a2edcf011d350c26117876f1ad60b8c3f08d6b05c61aac7e2847118890b7e31d90ec845f0484857822f05be0c247fa8b1c8613317476742df962a3ee462e8670845f08bc090865f0d6e0a5c0c281a505be176c7498ce91cea09ac143830f06121c6a457cb350ce2175c586919b15f5176e35b82e1052e0b7c6978e9305a60bdc17c88a30b7a17cc22f860e85bf142c6b5846b1d26399439686d51c6508be090822f215e176c767422f824242bc2ed8b15115e143c17189e90bb62e1410982df02d2486411748af947a2cf2436c35b06ae2b0a405cce3215e2dd23a8c46d00fe042a151c2a321911ca643687510e51201e1718d8c8c5f0b9445746158c2a201a090c5a90b6e0d8c5f6866b145e39bc32f86a710163f5c71d8b191756162c31786310ade43a41728119016205fc0c1812100752eae33586a71fae2eac0ce8bab05ae3df25d5c66b0d4e3f5c58c8e3b05ca195c31c83f5023209040588ce903062fec0ae86030566465a405ca2f10162eac2c58c3f108e1f243384bab86c63034405c80b1756162a405ce7717da0d8c35386391ffe41dc35386570cd6181e8f0880b0c66181c5fd4e7797da0d8c32b8be70fea3a2a3a9c7531bed39d617182c5065d30fe3178c3f094939be2db8e6e9ce7324c096837691f3131c47c4c0d88f60d9c60648f9899a23e21bbc37706ce1e9a738d13f098e2682737c36317da39bc3018c3c95e32bc46ea4dc5853e3712737c3630cbe1ad400982fb17e90e2e162838a9cb30b140b246cb85f61b2a72ac2d3027939361718ce6988b117c6224e41820a092271ec6b70ac52b563598ad49c5f16146ae49dd93ba17444ec4815902a1e2a710c6031c4121ae01880330aed115e22b886a9c5723b41e888d8864719ac1914e218c02042c3cc4e1f9752057a70ecb1316b20f445c149b389f613e44d94e1b9dd63a222fdc6ab05fa17ea22ec2fd05fe1174719406b8f9e01aa346c68d170d38267048b829c232cec25f8b6c89b31364880869e8d47138c86081a90d450ad629f82b48e7314bc90f45db8e72176a707ceeb1d01176e58a85db13d1377e6ef8157029a37226efcddf029e3b6a705d14520b5382610989e6869f18cc1a74a35a2f628d26a7d0032002408a2d9c5b3155a176c4d447cf9c12382c59d47c98f9e353c3e44e0b86aa0d645894e0986ae0d6457c47518bb21d4260dcc1b12092b563368ad48b933b2c7ef85c89027302425a480781360254409880694b319d433680191ec629626b3c3a51f152c266b38b089c0f06541924e058c1a158a6ffd073096937e607d800e8cd314c429686689bd737ac44284c710f937ae26684c912e12fce0b090ee82a32fcc0a8832a9bc3))) (q (ReplayFast.packedGroup 6 0xa5c8a144b1896213c4577866d1b963134491917b1431139629d84e5115a248e5778c4d215e352459a48ad89ca14ec1b18c4c89cb14ec49184e5115a203a491c4e5202a06e458389230372227417283fd1a923682491c1b9160e16b46c34905967613e45b648ad85ca0ff42c7884e8b5b0ba41e644e58a7622b46bb8869120a16b485e84e4923f0c0407349058a7621a46d18666915b4054434487d8b5a004a434c9c909f2277a3cbc9f909f227f2391c91f09f2248a19cca9f067229c231fc3831c86208229dc6370d5a14ec2c084f11b9619ac3368f3b02660bb41e68aee8b033634632453b8cde0b942d785b509ca338c6bb44e593b613e44e244dd9c0e0cb20f5c51123fa07ac274449986c62a841748a5a837316d44da41879d22430a02ac05503722e342c78b89162e174c02a818709b90f361e682da841b1c8c0c5405593da015454e897f0be62e220dcc055153a0bb429d827723de0b74106816909322dcc0dc8b171042139229dc0550e6e2a72272c9ed04262e2224cc055153a0bb48488905211e2d0427c867123de015454e8737044e27b417283fd162e015454e82ed05b60b7439b816903721e5c54786708373126465581b88933089c0c389ec87fb214c0b49236837314dc5af4187830e1acc300891a830f1acc0c3860f08d611945728b1703722dfc149c5d7118106e60dc86b3030e183c2358012837319ac35981870c1e11ac6f285bc830f01540c38a9d171a09dc39b4187814619ac38d40558372061c02a8b8d0fde2d04170863903ca2dcc355862f16be282458b85b722aa2b9202ac1870c7201540ec8b5e80ab015452b82930f222dca149c687115a061e5bf8b8905260ff41e781b90e8a0d440c384e487fb0a4c5bf8b890ba206e4170829718b23b2c10685dd048a38cc04e85bd08c611ac58b84e50f2e0ff21f6c4990b0106e60dc83ed13d913763cb8670837313740dc89ec89bb2dcc27984f910fa2d7a02ac6b500aa0b14171832f04ee0a5c4f685ff1711015635a829316822414171805516e613e46c08b5f0ce2363431c8a9080ab015429d8b5e80ab142c55582931682241443484f51b7611dc2618cdd0a622b94289863f09ba0bdc0b4805485272bd41498b730ce213cc6eb8b5e85270a4c5bf8e3f17110a4e287863b17120a4c4f6906d1a3a004a57acb890ba617542e88b1713da26d45bf4aab82463f8c7118b4095232dfc2e88b88951f174c5c4487d9bae2d021f6cb890527084c6c982db02d20b9c14940c18a160b8c0d28c0f0181015660885f10a160b8c0c48bc700aa0a4e2f88c110a160b8c0c48bc70316040404e8c8504ee1adc14b89ed016e0a4c5bf85d904610a4e43e821121960fb202ac1e90be20b8c285818b0526015465e8c3894f3049482f905c8f7b3094036472b8b6a01b21fcc041179d0a0e2738ea4841f1b7c1fc8425012603b43de872b036a083c141822c812302445dd43a994f20ea46f383a71bd10ea61d483ab1eb129e67a98de307663d5253bc78701c129be36a809501c10c161828b4e94b3303c0ed4a35a33a243250bc02514660a1c50b8446946719ac674808501a6041c86e8a58942f19dc33a85b51359282617186390cd61aac81a48e783561e323f3ce050be11f862878da88faf0bbc84844a988f6193c644836709510ac60f682b08f8b07b413f82068e8f13e425f85548e67174467145cb8baa172a32dc2f11ca517ce13f85fe8b8f31ac2b9cf5d1fa50f866f78f6f07563dca1c7c5b51b2d0bce57682ed14d9076635a880683af07640eb803a83f32ad41788a08813316ec04c4153831e062c08b8ef8828b1ac45fa412987921af204cc14320c202640a2814d1d79026674181531dfd00361b1865b001901c602e805702310036711850f17d612740068579026a16c41be833d0cb1003631d800d0cda11f47b38c8106c601c439983e1211501c60068f6706c611f464085730f9a05d45ee400d801a285c3e282e50fad00362bc858d08f604a40068071211607e404c8d8b0fce1f5a0fccc810c761ccc1b140719d9204a2006c463190211a4042845907de180430585c707d200341e788e722124c0c8b086bb086a0bcc198842b008e1d1c1c7400d8032003403880b503ba0a1a094c47b1902143c2bc8a2f06c604a431d80391e0a07e43f0930320e617cc2d347e1803247f488081dd0fc128be04a809b08251f5e3eb8ece8b8300e401285c08b4312ac2d04a27946613e45244953860e006243ec639205921ee0b48d928ec7084c44c44c58ec6132c26289528ec721ec25e887c8a77149427f9056885312b425581c885d7106c1f88762847b456c85c8429226e08f20b5c04300ee34dc0798f3882ab0bac29d815502d6054c6df41558a7636b46d7414b9bbe052a0a4cdb702aa05246e44a1d80da2b8441a8ab493bb1b2477e49c78dd2390404447a581a22eda38ecec31dbe315a363c6050f4909560758d0b0e39070603281c104aa1b1a4e0c2e51b5502ce0598feb18ad15c62b881d70b1526ce56084fd1565257e31b866b0d4a40e24a8cffd01cd237e6068e4e89b711dc11c855309b60d4473c412b82563cf2415c05d00750dd65d3841686cb0d941ba87948a2b070c28a44e385ca02e405a846509c6382c6aa42bd968a13e45bb40d992e213e44ad40d7a3fa0f3c41540c79b6a036406b80d50136) (q (ReplayFast.packedGroup 6 0x5cc07480d302ce1d743b6844d07de0fcc1fd8fa51f422ee486a4167807e05cc8f5828e82833eb479a806702e6027c7d381410eae1d743ac81670ed617a4290416782e646bc1c641419e6a023404f8fa702e61dba057c0c31f463eac0578fa5066e03fc700809f1f4e3eac0b9814102ce3e820a0c04305d60fc43ae875b0e7e331c0a041679f4a0cdc79a819902023e64033809f1f4e107c0b980e902ce3e5425c8f2482cf015c7ad82370f0502be0808f99013e3e9c20f817301d202bc36686d721721c1c0b3844d01fa0cc41f78c551f5902be04f8fa7083e05cc07480af08a5059e0b9809f1f4e107c1c440af9e6a019c04f8fa7083e05cc3ae8759235e02bc4be8bd8815f04047cc80d304a609347d68f95015e0f9c01c8e16815f04047cc824d1f2a094c7d680ff1c02027c0578fa68187027c7d38fab083e059c1168fa5068a030c73480ff020238047cc8253049a081c7d68f950eba31548f580af815e101c1368fa11be22e42061cfab013e3e9c20f80c30dc61c1c10340c39f56059c1168fa5068a032c0618e01020a3e6479a8253049a3eb47ca8c5507de41cc6e685031eb63a7c77a81c51561030e1168fa50186027c7d3841f02e603a412a86cd0dae1dac3838bd684ab3cd401f8173051d08b604f8fa7083e05cc116875d0eb647ac39f8cc7238e09547cc8101020a39a479a8e01007e0a3e1538fa884ab027c7d382531f5a0954734843f03d5095607f8e011f5a05cc04f8fa711263e8402183f1066a05060a08e3f06bd08b60b9809f1f4e03a422683f31cd2040455c8f9882cf027c7d38fab083e059c73480ff040e380479a809f1f4e05cc074822d02ae3ea2116c0610eba1d648f58bd9000601da103c173013e3e9c074845282cf059c79a41eb91263e820b3cfab0332059c0bac0631dd105ce04f8fa71f520ecc70081051f320e9c7d183ad1f42224c7d6825308423cd42a880ff1cd202340748ee900c605340ca887682cf027c7d3841f011a03a471382a907de0fcc26890491f4904ce1d883ab1f4204364498fa2813f027c3008fac813f3ea40748109020e040c7348f35021a3e84700803f07620a9c7ad86cf238e3e640688769013e3e541118c62821b04247cc8253020e380403081031cd200fc0468f3501d204347d1842b1f520eac15386cd0e3e0654774410d87720cf482181091f32094c0838e01020639a401f808d1e6a337c6708fa902ae04cc774810d084e3e94200903d0506134478b884d0b523ef474f410d832a0cf407480cb1b620c846f8810d085220aa099c1071c023cd47d4815702123e641298061020639a404680e91f561534216819910ed04763ac878481b3036408e817502e6059c08e81331e422c1a0bac2e9223207ac06c8e13023905ce06c82a502ce0d8c08e85b5040d03660b980d9023a328c2f9872282e703640b387968267059c2a140d9826605cc6cb80d902ea2de485782bc82eb05d471f8da082eb0474857821302ce04743378773101d036634c90af01b105ce2d785bb0b6a05cc193831f0e6607aa0b9c167023a05d45838f21186a05ca0bac66f02ea3684671858316860d6457341759d0e0472099c13302ea16d40b3811d040f203c15e85f301b105d6103866f19c605d2103c11d02ea081c7908172840f047479085af057905d60b3811d160e0a542f98326826704cc45790bd063e14e4690413382ea0fbc0b3811d040e352409942078cde09fc85e8207041608b4118882f007e09520bac11d02ce0ce467f85f3102d059e0ba828f02ce19b408e84f1194a429c4d14175851e197c0b382e3023a088c0ba83d30d6a36340ee8cb9058a0c1466841758d6a0a3c02f817502ce047433682e3043e361c6d08bfd0529087e31c903482eb087c0b3828f09e2282435585fb0bf205d402f917b1b0d05d635582e30a7e0bec61e80691b3e3f6c073907f015a2fd40ba84e7128e0f5c9028410843f0f4c0b3828f05c613c435a845d206e173c1ef8461043e40546d0421f85f6087a230c28f00be190a1efd0af051d0f4e0b3866d09e23292147c4f102ce19b4652828f120a268c0b3866d05710c9e6838954852b2dac27c8b38851f13c417181670cda336c08e8f210579087e5f382b50f7507ae4b784f912b105ce5b884f9167d059e577811d0446059c0ee8a091e7605cc8578bf882e70474111816703ba2bbc17184f10d62336c2dc86db1a9a44e41e986b9169a39d45194167823a0b8c11184f102ce2fe466d8d4d1966087c880821d01ca122a0b3caef202a227450490af1e75047629d811d17f212c42c081b9202a227208ec11d0b0212c427284f102e641b40348c3d0c3a059c31f4173823a13942588581016a13c442d84610c3a19e419382c51382059e05a82e3052a0a3c429816702e607ac1ef8e50864f02d41718329064e30b43d04327a2820c9a230c1d909c9047608e84e5096216040dc853b17f2017c44e411d8962160427284f10f5641b43558d9b0c3a186408e82b50f4211823d5c4e5096216040dc853b0f56368402f884e8f5721a429d84e500be289c3d581690962160427282e310a521a625885810372361c29d84b10b0206e48bd89048b033194336853b10d213942789015194a35da29dc53b09ca1ac431b82e30b0114ee25884e509e23afc05a853b00320a5c60385bb1cae0b1c50b93088a77) (ReplayFast.packedGroup 6 0x3ea41d58fa3208616a475541419f4e3804062c3b31f51027e79a81411f4e00240238fa1018a00047d4809d0a16151c00885630cfa062c04f8fa3074e10747748131832a34fc0b9870e813f016c1de809f0262020a0a0c009008e3e8406280010a8e00441e380a71dd204c479a8d3f0e26463404f8140822f3eb41298f98808f011c062c0ed1e69011e7d48ee90012011c08b874b0dbe03140508fa307de0fdc7698fa4822f00242a380110df2043669f8f34818b0ccc1d180470a8e004473683891cce3e9c062842b1f4a3eb479a8d3f15461c448e3860501423e641f78225137a3e52057cf1901d62f42004c10d00120e7c00881171cd20f2c3058e011f3202bc3a74117821a337c670899e821b3e9c7d4816b022e3e847d48fa700120e7c0088f35021a0ef47d18ee9083a06540b987590bd905ce85c915b0712005c8f2410d9c023e9c79a81731f56045c7d08fa900120e7c00881671cd205e478b819314021c4c8c6810c82cf03ec008803f1e321b3c36991c70df2028468c8e3507de059a0b9cee91f4e3ea4004839f0022068c0b98e01033a456c8f28f35000a32820b9c513022e3e840b98008833b0e7c07b841f0a962f8a0b9c3bd096d045e79a8ee9032a3e9c7d4801114021c448e3843f1cd205e47e38f168187203440d84bd102100260048d9d1f5206740008aa6814b16f430580c2813f016c08b8aa7026d0026008809f1f4e3ea400480a502e604c44614173813e3e9c0b58fa8814b00041d683b31f42380402d808480130e7c7d4809f1f4e1234008800108f602947d18c6d1912112c70080090dfa133c0b5c5511e6904363ee8ee8814b0eec644409f8002027c0528fa1021a3e9419a816b13ee48ac7d58fa3091a00447d483a319a63cd20b5c0a5021a3e941cf8fa1066a12340088beb030639a402383f706ba1cec38290b90dae399c78c8fa307823802086c09f085e029410d85c107c902961e2809f00023b8c7d18fa9093e016c0088cdf19c21cbc3d287af1f4a201469e8e69021a0214700409f99be3384052802b013e3e8c21886d106d2016c24e837120d22ebc17281e31eb5027e36884011f4a0dc41b48f351f520fbc24680011dd205ac09883ab013d05ae19b801100da334c7338d131f561d2c26884330a8a419c0d481418fba3c5a086c3ab066e108c3f18f18814b143433e80a4817f18147cc40af844608947ca86db1eb5029666f8ce11009027e2258e00811b03c48b680a080070fec69a4001800202bc734400180063eac79a8199013e3e9c2a7841f02e603a404680bf089a1d6c3ac875f238e1be46d381b70142050c000803f17b23d6c70080811f3209ec05240bf813e3e9c1fd8fa1017e027c7d380d307de0fcc86a8fa4817f134479a809f1f4e000c7d5841f01d2153c0cc8ee90a3a1c2c38c81b7029a3ea2057c09f1f4e000c7d58f350a9e04047cc80ff1c0205cc07480d31dd235bc69f87130e1e1c648f5823d0e0e05ac7d180fd1f422f6c2ce8fac8007027c7d380031f42004405f8e011a6e1b34369915b0df23ea477480af1f3e068479a85511b4902fe00880031f42027c7d380e901fe39a479a8fa91dd2154412686df0df234fa008cf35045a3ea2001c09f1f4e000c210841d021a3eb2001cfa9000600447008d8f017d004600886270c6605cc04f8fa7019604140288f991e6a154425a833d077a1e540c890dd0b1a1a1c34d85ef1f5902fe0018e011dd2027c7d38f35015e1c0c3838784815f3cd40ca801102e6027c7d380e91e9e1cf43ee82a5000a3c5c6808311015d000e79a8f9f0282380408280bf1f52050470081051f320c4c1288197000639a40b9809f1f4e1544116808d156e1fdc3f987510f2505060cb80031cd205cc04f8fa7007e3ea42a8811d854e1b4c37c8da4800705cc04f8fa701d203fc0808e011f323cd418981971f5202bc001811c815f15440ab92f7054d004604f8fa7015e050473481bd1f42004466f8ce10842107420d8fad1f463e9425584ad080e428a008cfa90022380479a8157013e3e9c2a88bcf1e6a0044700809f1f4e07147d681eb1f461a2477441eb837a07aa0e2c00500063ea40088e01028239a479a815702023e6412983211dd104760308b9d023906f67d480111c0205047348f3502ae027c7d3855102023e64057817302d61b4c36b86f90e0e03f47d68207018a06f418883131f3e1a6c3ce8f2682833cd40088e01007e3ea40578173013e3e9c2a882a702ae1b3c36991c70df238d478b82551f4207141f783f3028109560088e011f5200fc0b982a70d9e471c126c09f087e3e9a008c0ff1cd2027c7d380111f420fec7d48f350aa205cc074843f0dbe1b8c37c8707089a0314500822d829a3ba2008c0111f4602bc0698cdf19c20cf41de85a0802303fc7348fa9015e027c7d380111f4208b41f783f31de23e92116c09f1f4e107479a8fa902e62e7c3ae875b235e471c48c80ff1cd2071607480a080233cd407f8e69013e3e9c1fd8011173d059e78b81419e3a3e92061c5891be102be057809f1f4e3eac2a78f34815f3eac0618fa3015e39a479a808d00ce027c7d381730ede050404f8fa7083e05cc0b38e01020a3e641268f95040e1d743ad91af238e07147338fa4838b027c7d380e901a207147ad8c63044602920e2c3ef07f6315419f8fa082cf066404f8fa7083e))))) (q (q (q (ReplayFast.packedGroup 6 0xdc7cf825f032e3ea400b8fa50126022c700806123661dd4774408b873e00240058fa1000201440ce405780163e847d4808b00ae0284700405780ae00041d983ab1f4e3e8c0e6840b1dc60b940b9408b806e3e7c12f81971f52005c7d2809300123a7c0458e0100c20104079808da2d20a9a045c00b1f4200dc7cf825f1f523eac004800119be338400a8fa300ce022c7d38433039a102c1e382e5208e11ca045c197002e3e940498011110d00561de8bf2801700dc7cf825f032e3ea400b8fa50126002474f801106a2124401f8e01002a002c0338fa300ba39a4025808b07e23e9c64e83c11011022e00b8fa5066a002474f804900220d743a08215024d01761fb8a20802b005c7d280931f5200dc7cf819704be00fc70080091d3e00540258e6901da0fdc837927880970e7c6744015802e3e940498fa9006e3e7c0cb825f007e380400a80fb01da022c7d34015802e3e94049819704be00fc700833500123a7c2488049002246cc93c8c4f0dea1cfc8de870f06ba0fbc1fb8e6900960f6411180c9117a3e6400a8d31042e3e5201fc061076203cc8b4803e806f3ea47d580171f4a002474f8001035600dc219878d1f2a02347d0804909220cd40578e0100c20ec4079803f0d9e47ac362835d07ee017473440af806e19947ad408d806e011c7d581ab000200dc219878d1f2a3ea400b8fa50126002474f801101e602340998fad04b23dd4774408d80123a7c0208fab0356000401b84330f1a3e547d482a70d9e471c0468e690ed202463058f98811b47ac079806103560004219878d1f2a017617380950daa3eb4048819305b900de7d480091d3e00447d38551006e0fe47004037800639a47d48fa70aa203ec7d580171f4a002474f80a100ba3e8c01b8fa107e202340574037879200da057c3f11c9500de001803680bb000404a86d51f5a06ac00b8fa5087a0174073878d049609947ca8f9901fa1d840bb86ff1f4217ac19e83bd172d0286004839f17e5017600b80010f0e06ac3c681fa806f33a47344017806e3e8479a80091d3e3ea400b8f170222064c648810d1f4d00de02e81411cd1005e01b8fa71f52017473480171f5610e427390e11f42002474f849100923ba479a85511ba1023639f875d173d005e01b8fa71f5200442a58f35033203ec0db87190e0e02347d080170ead023607d854b002206640db87190e0e0eb43ab403780ba39a401b8fab080a10bc7d48f3507ce15340048e9f00220cc419f83451f423e8c24883a3017900de20284e703520a0c01b90c080bb3ea40048e9f0022011479a80ed00ba000c7d5842f011a3c5c273903d1f421244774810f0d2a28842a383ef0e4219541a5408d9e6a0434001405d879e01740048e9f008a3ea4008800119be03b40cc854d1726000c0db83ef02d61c4c7d091af1cfe3e8c1e0808c80bb3804075805c811b10dc824847313322b52045c90b1cd101767d48fa500123a7c70080410022017422a8fa680bb3ea40048e9f1c0201040088001085e01740458473073e01dc36690b9078a00047d48fa11cfe32fc7d1408b80123a7c020801107de10142008e691f420ec4057405d9c0201742a38fa900123a7c02080111f420ec42488f1a80bb3d6c1e28009000201742c4845f08ca022c1bc885712ca1204251408b881211cc2838378802f0e9c0458fa280073e9c07880091d3e01140088fa9011a3e841d68491087e000c36e80171a0502367d48fa701e2002474f8045000205ec19e81671f4a0fcc20d80a1011a1b8c1cf83b30e0e380422880510e86152c0c88faa82cf05ec0458fa91f4e00240008f350aa2059c7008051077a06760b0808282f73ea47d380091d3e01147d183a7083a02341f98fa5067e3cd420e80091d3e01141d3808d07e63e941f780f1002215442f6875f0df206dc71a81991e2e0a0c7d541418012388c004814100ae101c19f85b7070105067118cb681170e7c00081412216022a0a0c39f067e10dc6658009000205ec82484e102823e9c23985a920820de20a0c445073e00240a08c9300a20dea0bdc39f00021004885814081173804045839f02f610040a0417b999641243c085a906f1022e1cf80011f520ecc7d3903d0802139c29b922a80373ba40ca80091d3e043c03180ed008a024c0088001051a022c37d918d20ce151c8e3910d0e26373409383ef07ee12347d08051078e0dec91583311f56083c00d416f851a3ba2086c10d1f5105ae19f8051078e06fa086c19300123a7c0888ee9021a380407987750de61c247d0816f09a240f2086c00902c23ba474f81110022029c7d088bd14061bc2062c3ef07e60dec02b8e68816f00440868ee8813f34dc90782ea807f010c153400999c2337c004803f1cd20004029809f007e39a4004818119be338457e409f8e3602da023d0cd1c0100fe0048547008e3e8404f8e011e6a00fc7d380c502cf03ac0088f1902ce1b4c11f8faa807f05ac78b817b1e6a027c70080471f42016c0048fa9012e03ac2a38011000200fc0b98fa307563c6436786d3238e1be40db8e63032e3eac7cf84330f8e1a5c7ca87691f3105ce28583b91aea26b4755403f807e03ac66f8ce107de028482386df1f561be4731416b9e6a027c700803f01d6011c7d0805b013a00242858547002205a471a818b0e261c4433e91eb238e3c6405083ef1236) (q (ReplayFast.packedGroup 6 0x231a0c3ca3b024105ee2eb909e82eb1324261801482e70bb41e64147828e21fc71f888282df142c71d4147811616d40a3816f1bd63124005416f8cce22120a3c885098a16a484e888080f7051c03d416b8cda061a0b3c50f0451031e16480c682c313fc1f1415189ea2f7a0a0c84701b104ce1a2843726121d9a098c61b0cee19d4339851b14b208ec43981a70cda329c0f081b913e504ae0f38590824f0db4606411d890a204a08bc2e302a104460dc88be821f0b94451410d8e4a3842048c2cb0631002e005810f10f1002e08689290122002c05f82c90ee20442087c10d1252002c05f810f23760442087c10d1252002c49b810f02230bb44a0410f821a24a404880bf0c9e1ec433586a500da1d1c499850f1ce62faa086c091213202fa04cc2e30d6218dc28587e6812302fc04889290d62247400582e70f6202644a08c5701e33f042fa409985e2002a048c91d05d2002e07880bf001621e464d8929211e036449985b50176219c49883cd2346243a005c0f1126e02fc0059099212224a2005c00b017e193c048893308f612ca048c0f1021a24da005c91d01e20244499800b013214e461b40998a26424c4a04091821e02640788937017e193c2878beb08f612d4848833d032224a42d4864d00da0244610410f813206ac0728541061d04368488929017e1ac417186371b02363449a40fda20e2fd204cc14301e202fc0a586bd20c2026464e800b1e9503c605f80f11252326c43c8dcf0a160b8c6ee863701f7318440240f1817e46ec4a080f110f236d46de891d01e7144c88f40f1862202fc8dd850b0286277407982e5121e03ec6bd834701e203f40c08cc50a621e341c781dd081d03f605f850b028627740aa40fb817e050c28589dd029503ce05f81430a16277463091b881e314b4639855c81db0c1c075c66d142e09d2064c67b0ce604aa05fc93f017e16a485e893a817f01b48578940817b0e3c05dc0bb017a02fc50780c914ce0b8c1638d2f03ba32ec8a685b30ce1032649c80bb15c20bb488c89a9079a119c33840bf854a02f45708a0f1272196c2d78ada81772b8405d8ae1017e299c176862315c202fc53382ed079a0b945568eb718f102fe27880bf05c202f4661866d158e13cc27b8ad1155a031605a80c0817b02f456f40bf95c202ec4d480bf141e2b745fe8ae0817f1ad416381dd197602fc3728aba817f13f415c8aac817b42bc57040bba15e2b7a05bd1db149102be16386ca814f11ec14d40a190663ddc3da409fa1de022435e853c812709fc10540918c761404336831a811b24343e088aa811716d46ed40759c56242202ec6b91805015e2b485ca80971cc414540498b5e3762023d21125090116877815280830c0482c8ba6807f07b40004015807e0054596403f9c7e2cc201bc2c71a5d00765a689c68037080c6188240802b16d459980151666198c3208b2f0b52006a00ac0151a35006e7678b2c802f1ed417387ba802b16a485e8b2e802316bc38e400b926e12fc499400987620ecc7b690431ee100060008f348007110415b4001802200040cc80151f4e03ec2a781b70e26007400080151f4e153c07d80031cd2006c7d080370016005c7d280091d3e0cf4062848d1dd21a540208a2a806f00540008fa70a9e03ec00b8fa5084a06640088451234206da00ec0151f4e3e8c00e83a71f51007600b8fa5066e46bc00a86bf1f4d006e0058015000639a40008fa70a9e005c7d28011013e28aa005c001002a3e9c2a780fb002e3e9421280091d3e0e7c0058fa100920cd41f8844d0eba1cfc4898fa88017006c7d1839f002a00047d3854f0332002474f83bd1f52002c700401b873e00540008fa70332005c7d28011066e3ea435f874b0df2280200ac01d002e3e9400a8fa1000210940cc80931f5200fc700801b002e3e9404980151f4200042128199003a00fc70080091d3e124419a8011073e0f046698fa2803b182c3008116802b00040cc80091d3e0044774828d231a419c38986d3002a02ec0da90cd1c02007403a401580023ba40048e9f021e00541cf80171f4a10940cc8093002233f419080f31f3244ac700401d84fa024200acfa9000206640048e9f0a9a011c005c0410239000600b8fa500123a7c7d4800b0846109c7d18fad000200547008041054e1b348ad816e802b005c7d2800b08463e8c20d8fa700120f0400a8fa10037002474f8fa90922005c7d280111dd2058408790ef00ba39a2000cfa9001200041cf81331c021b04012819c802b0584053400b9f52002c7d680150266380400d8003014239a200dc00b1f5a3ea400a81331c02005c7d2804b003639a200ac00b1f5a00dc7cf81971f523eac00b8fa50126002474f8001002a380402080f3054e0234369825104ae1be47cc801d008a02dc0d48e690aa23c5c11a8fa70de607347d0401580163eb401b8f9f00ae05d404582511f32182c0048e9f1f56002c7d68001006e3e7c02b81750116095c00e81a91e2e044477481971f5200447d380030aa2324473481311f4200547d1405781f603e402b408b80163eb401b8f9f1f52065c00b8fa501261c7c38780110192280402bcf990c0a3e9a022c1970022000c06480be801700dc7cf81971f52005c7d2809300123a7c12f800b1f42015c734804501da000c0458047011b0184046408b80123a7c02b8e6901da) (ReplayFast.packedGroup 6 0x19cc335866d0f1e122c120826b184206ac22b41458f9a35720a0c7df143e0ebc6b341199892143c17289ad01fb11ec64480fd06ce0db408c85ab0e92478208cc0fd191200cc71740fd8a1e322407180fd016a0d2207ec65d08f635441dd91e081d71dfc33840e385ca143c66140c3803e0e3a019c033191102a674982d680e33f74338403380660a7c1508071012a00ec19e8f9280e30a7c17281190b120a7c172811903c200ce14f82e500e100be3c48248803f00bc791805d20f63a2c017805d003e19ac31c858524160ddc01986a70b6e195c303405d8066195c3ff8f23005e007c18085a901fa030c0a081f3028a00ac82c85b70cd6038c393815301b202a402e89a10ce102a600f80330cae1ffc791802f060216a407e80c3028207cc0a2802b0d4e183c2c3815f015203ac00184b682bf050432b9059003e00ac18085a901fa00cc3ff80e30e4e16dc335863902be2d346e391f502b624f20afc6a70602007c2d480fd0186183c82c8e2081c73c8c35382e50f1215c405580e282a711ec25281350f4d05162b791f0828316dc2b6858a81fb07f46a08dd48187030c3009196818716dc00f802f0066195c06182fb0b520afc30088230d4e16dc32b85b50d3a0b5c2b680331f26144c00f802f0b6e030c0158107088a18e48b8858b1d82075c23a815f0246036407e86711ce2414a07ec0d9092a154c00a40c38056040c08486a70cae19ac31c86330c620a842c58601217e1a8c75d834f0fb204ea019c01f005616a479186a70b6e195c33586391ffe0e7401c80250ade30242c581db05ca00cc0e880fa80671a9c00f85a90b6e3c8c1ce8039004a3ffc2b7858b03b60b943358dc320b21e24015860f1c2e02ac7b4402f803e00ac056801f060241645d3802b1e461a9c3358639043e3de42c2836511b61a0a00fc01f1412007c41285b7005e00cc4fa86668067007c01785a9006642f43fe4033803e00bc2d490bd0f7e17cc2c787d2805f16d4335880310de1f0c2f98e9d0fb5007e0a086710d4e1f24172801f1a0a2fc200fc7c905ca4134065801f0b6e021404a803102323c8c2398033005e1a9c32b85870b52162430190eb0d3e1854159805d1036199c16f80c281f7182c63b40eb8cd618e490587950076070c16040e590e20cba071c3f50489026637481528053356c1658029028e038c04c80e501d604942da85bb01f6002c3b2846f02ea126a075cd5b059603940a380fb0029039610387e10b5612a2071c5bb0052038c04c85b51ab60b2c0a3800b0992151c84c87e106f21d944a18449203218043d285af044a4074100895717ee3edc2c9901281c700a404c84f91ab60b2c0a38125091a002c26485b50eca126a069c08921b2034c38640998b5e16ec10d402d89fa175c1ad83ec805316bc0148d5b05961ac484c85b50b76086c3f0837901c603f40758099005a0394446860b0289039606c819301762af40b187cb0f5900b607185bb2132356c075809905961ac407e85b50fc216bc112822917ee0e74360819103ba0394100802d1a9606940b1c17515a612fc55e402d9ab60b2c35880fd04ee07741bc802d0459038e2d78d5b0b6a038c0ee90991d860c74165821502c6069647d8903022f3c8444a40e39ab60c742dd85b50fc2193c2d78225059608a40718ebf1d2a12dc08b81831a2a0692016c02d02ea06c40ab820a83630de47948f331e563cc43478a1c805b0de46fd802d1f1201cc50e40e38c56085a070c6490362165c23a90ba805316ec2c682e32132086c3278225005207340c886c1073a3a6c07280e3061e03820e6c63705c600a432785b50fc212d43158dcb100a26e46e7814b81b219c2070c0eb198500a60148d5b0b1a085428282250b6a1f841bc864f059612dc74a8ea50296045c68a80e0822f142c28286b1028a045c425840d0c1d03862c68d5b059642640c181451d8603843a981631a96064c0e6859303c5052e6ad82cb213209dc18e82971862180c305822d18ae22340aa814b03f2060c40a40298b1a142c10a82250b6a1ac43f083790c9e356c165909903221b045fb839d199608a474d80490ef615ec0ee827704c23fb4259889103aa121c831822d02aa052c8ae805302ea00a40fc422d83ba064c584820b02560ec41d98f8684531b045fb8e32844b193c84c8637142e3654647421b8d620ae481b8217a132285c3108352842b16ec35882e31ab60b2c37480fd20c2377486c8bef0a0a00848fa420f8cea37742b540fb85c6356c16586370a16373c4ee80fa840f193c103404f8492013c781420799120eec8a34203867607ee37b8a3283d7307468a41e3948e35fc1d883ab1f6507360e69017075638c20e6c3a3076238e20e2c08b08cd06fe3cc80e70d3e099430740298f16053c01441bd8d4a034464682910bee183c2ac85bb245506de0949061193906d61ac8a788347168c511402b9e46416448f40078326001c28585790b5e07744ee8287198600ac2e38465111636a41bc83571bea068628f8f88805722542bc8ccb06162f6c5ff872919c5001e0d085070af236a428386af08ca00ac63a809f0a263f5c00391fc834318dc2bc82e50e36142c0d08465016a0f5466a818e83430b942bc8193119e0de46ee84348327064c464419d8b6a02ea0c9c1931c7e02ea0c9c5b51196064c03690af1199064e46585a9217a))) (q (ReplayFast.packedGroup 6 0x4b6791866b03de04b485441138d0e0b94791811320b2070a089c579209e1a9432581bf0f12042608780ab0225032e34380f1073e073c39787a5039a032c084810305ca044c01741cf8a5e073a07dc39f01f61cbc29a81cf8c023c4207dc39f195e0734081810901961a9464d8d0505ca00bc30080fb0232315c67b8dec839b11cc9158e84839320f467181c906ae2c020e4c74519c62d720e1c18d0c9606ae0148d228337130c0da40f1831a03c40cd806d0b7616c45b18b590e6601520cdc5b70e562b32078c19b035603c42d490bd159106ae0cd85b701e306ac078883f1fea21120d5c06900be45ec51c40f18d5606ac17d80f1187906ae32f8cce833706ac0cd806d1552022c56284fb0ce2174c565419b8336070c1b186630cce190425e85b716460e545aa41c3907a3b3a0d5c1ab00da2e8c2c791030386466c4df90a71645070e5a590a7139906ae2db81b914c6269432f8acb0be602fa0cdc6110cc506360c681ab16cd06360cd818d214e275a0c6c18d03372d6c0cd85b7159d06360c6917b165600cc520419b833606ac3338b6683630e7c00941ab8b6a2d6c71f8b64834b06cc0928fce8337066c0d58b67098206920d5c19b0b6a2d6c0c681a5a11e2caa0cdc969073e23bc8e58073099a13245958b6716a600a46ba8a8b12d20b34019809313ad06360c68b670336440c8cd8b5283371f54567418d8b762b3c1ac85af11c62d820c2c345069a169a0b1cb6912d607b4521415f970e14a45b641538116386a0a8cc33172a053c605407582be23640a988f71212061447f8567031a24340a888ed00ea28d42e985cd2066184c26f82d9107105460a988f7030a23fc0af88d909f6058c0a888bb18b6468c44c418d82c620a40c688991212058c0a888bb013a143c43d8f1e831b06140b188291132242447f87631e2906160b181511c9a22ea0afc18502be058c0a888bb02a623dc48485d11bae2f0c476418582a222ec0b186ab0cd60b8c5d7416b81b235120b1c16b02a603640b1890903722f2c46c4163921223fc2e8816282d7242444c85d502c7052c0a9c1511176054c28484651c79054e04588ff11b2175c67180550b6223040c941519212054471f88fe82a306340a881b911b105460a988ed011623dc0c6890907a20b9467388e508ee054451a85a9003e015481d88aa82a7054c48681631212061476e416382c623fc0b581b9031b226448485f3110905ae46c890902a6243429480d91795058e0a9890d02c605ac3c08909030b21ec414889882d7054c29c890c82c724240a9890d0a5203645224153910a0bb488c889902a60f3446c41538d0e054c2eb815f871e23fa0a9c2ed2232226433884fd02a618ec472415389f623dc1728ad4828b0a5c31f8e3281af31f406b41359d0e29b2099c5d51a2d047632f887c81ff022c00f40db801a276a053c2f71189023619e8fbc8107029c28782e5031211ec172808d0a1e423c053818d010604740718829006618ec06d884105aa0d8c07f830706823f9c70c83b3100a3f92096cd95073903fe0c98a6d15da2b5c3eb8a148107020c07f818a823b029c847808d006611ec6b9866d0c4212d46ff801921be31bc259832504221e3c36a819b0e9a0fa2071c829011a00cc23d863b0c9e00a425a80e30c5a0c1c0998018814f388c096908f011a00cc053811d053231bc166813d0c123f5a08ece2302f20b941248135025a025c08c803b048a029c0198cf7023a1ab4046850f135a111a08ecfd702d60062053cc5b0d6a0a5c400402f85ca3c8c017408d811a029c06d4119a5060922046c2e5014e21042dd808d19120db4847803310520d8c54b88ff14a22db43eb8b86811b16ec5d18119011a07dc038408d85ca3e443538119211e00cc16a830706823d1477b8fe7029a023208cc03306c503f63e1803f0fe102a65288b6d16b21e445c340a7806619ac5d1866d0cea2fac80d80190af6188423d868b17b6451a019c47b006603f4053908f01522e8c6448361023219b41f580190d1619b4335865d21ae12cc15f84b5087a06ac82185451b9e0b5a08cc0a70c760464644865d08f61f92054c119028a143c054863b0cba029c23d81c90232391c0f040a99f2619d423d83990736128423d80a70cea391c08c82e506fa02a4517860b209902a623d80a70cea391c08c837d091619b433580a918423bea054c47b0ce63fdc22b826504d62082053d08f023200cc32e847b0c7604740538031012a21ac6d98634814f04740548c8906c211ec1b78e23025a029c07e865d0c7600ec0a98269039e0b5c503813c82a7029c07e80330cba3b92053c63b02a61974054803308f6047408c8d5d10d6029c0e9818482a702a45d1865d05ca11ec339866b0cda19d473084a12036006439682f905ee25448c0411da08a02a608e80fd05ca11ec0548675094e054c0af8249184e29920afc15321de29920a9c297049243bc14340a982a600cc23d863b19f60b9408e811901522e6c120815f106212920afc2e50c122eba054c153006635742cd847b0c763c1407e86ed0cba02a415d41538232051607e85bc823b04d408e8033028a357408c847b0c763e4c0a985990aed054e01981451aba04742ba8fec823b00cc0a2865d0c7604720a2c14508f619d4250414585ca398408c80330cba11ec25a8c8b067a10f40c8837d028a) (q (ReplayFast.packedGroup 6 0x5e00b80bf000226ba00bc017159a02ec0668ad709e6226c05f89af002e01b457680cd05ca2b5c566881b016a0ff453686b5052e39d408c81931b02059c56040cd80da02fc4d7810914da0bcc06683cd1565033605d8017019a2b32084c0bf135e0a5c3598017159a04240a98cab1565042605f89af0c7e484a05fc017159a042405f812101fe004a090c017159a02ec2ec867109ea13cc27b8ac115ae2acc2328f12821329b4084806d024104260848a6d01fe04861798111a232002a084c017159a02fe2af808b15ae13cc6a28ae8802f04244d78111017617640368aed0ce2005c06c8dd7017d005e08489af022202ec2ec867100da2bb400b80bf826a02fa00bc109135e206c090847d0a56058400b8ae88243096c4d94111821226bc045801300e205ac574410982122acc336850505ca26b4088830d0175044655989b309f6210456b41098212157c57480bb0ba2206c616803309ae1e24088814a8213004c000806c81fb18a417a8a5f1c3d038600e800d23762cea00ec00d1676007451689550caa16bc59b81ed167215a4070401d801a2cec3528d05001a2cec00e909901b5007647080150366255400e91591385007647080150366255417280fd00da007403981751bd103f600685bb1675030e3c480b280d3130403440b385ca473c361402b86020b940158f2320b20a64084400d801a0d8a058c5650ad22e0a056c66b05460faa052c2e320fe02b459440278476009a02ec2e3045e3c7a01dc6ab0d3e11fc3cd402f8a7200ec0b48e5b005d00ee32a86ab224a1a82017c5050d5613ac2ed84ed0c4a122421d86a107ce41fc3cd4001871e00042c4808b005e01741b1402f871e1a9c0dc85b5022e00042c485b70b520154075862f01160364052802f16362ba45a28b631c2a2c82017c08b01b2022c338802f0076174c6fe805d144902965bb8bcb161500ee53a85d3154100060dc80010116030a017c94d0ba62602000c5b5022e0b3c04585a90b6e00bc01d8001225633a4684402f84d2167c1008c3119d617f2000c03b024216dc2da85a9011602c400080b7014a1f0c172801304921a9c30187eb005d0296000805503da029450a8a2508923dea058c1210b6e16d417289ad030602ca01dc5b7030e16a42da812100aa15c40ff81170b1615bc16780fd05ca26b4058817f0306336401d41878ae2434208bc38f1b0619ac14b86b5010e20a43d985b71d3a2fd408b91cc823b093c08041178dda44f457840eb905201c206dc0eb0b6a29ec53f85d101b6338c53e40eb9502036c85e8a7c81b7036c2d7800d1501036e1b185af150102365bb85ff13bd007e04586a7003e2832038cc011e461fd4745808b003e0d8c60085b520a601c2043c2fd0bee2eca034c4c700290036034888901d6023404390af01b601a40458667001a045c55a8aeb0f6e2b0a08bc4c115f62d1c41a8744811b021c034808b0cce42bc05d84c1167a41047278f9311120232075c5b101b7021c3318641215e01a40458b812206198c3208667215e2b9c26090a7168600cc4f7408780d2198c31e8aa523822afc39c40698cce198c32080db010e0bec2938e45003e416407584cb00d2198c32086670cbe306c48188fb0066045a075c8550f75021e06d8667215e03ac0ea8033023a061c04388f90326132c56c411d83aa198c32090af073e16c40eb40db8cbe036c0ea81b101b607543318641215e075c06d811d03a9075e2db8ae683ab03ac01986670cc6190485781d5098e075c2d889ef214e2e020ebc0bb214e26c20eacb6f214e27820c3c85d098e207a075c6670cc61904857865f226a16c45ba40db8cce198c320801f01b603ac00a84c100da16c45b48e3f16e103ae00f86670cc61904857865f097a131c56185b11de638fc59f40db803e199c01980db098e132c0368ba3211e3224394835118f603aa06dc033003e198c0c3864101b627645b486e105ce44644b540dba14e036a0c3c01f0cce198c32081870066075454690a713290756265908f116e003445a4187a0b23c8c00f83010cce197c530889f0dd6429c1ed82e5209e2292043c2c5010e061a0e9c1d315022d142f9895a83a72d1441b87b3019e3c8c00b41d198ce2efa0e7cc6710ed073663382a88393319c19041c398ce0ed20decc67124d06de6338cf882bb319c377412b98ce43da080cc6722f1032e63390f8816726140ae807480df31d436a92128037288c00d4025932645cc4e640098af2032c0ee85af0012258c0658009186a2442004c0090d0e00a40658a5f0c520bd407880250d8e1a9432581bf020a171a012c009019600a417a868701e201bc1cf86a51ffe0e7401c80250166110c7b0812b1bf501be004802901961a1c078839f0d4a192c2bc85af0c16077452f82f50c5206fc08081050ae63ffc6658411039100260048c3500de1a1c06581bd122215e40ee80f1073e1dc4164888f00e606d46fd81b7137d06f634380f10ee20b2444784c9195e2732037c687019624442bc81dd0012159407885af0e3a26243248cf303da165c1d58f60801316bc01480cb0d0e03c42bc8a8713a207744b1809304fe01bc7b9800907c1044e5818d208197257c065410b85fe3a4a027cce9009d032e34380cb01e20e7c352864b0cd615e431b8f2305ca413c66185af037a044c682812d037e1e24055804f0215) (ReplayFast.packedGroup 6 0x17c0ee4037800a0dac0078017077616c485986790c721a0401b86cd22b600e40ee85150446014c023805f00b24a1202fc0b51da5011e00b8151183e30bc1448c18807300141b5800f0776018433f8c151882053c3ee8c69218e05e420b4037801e0e7c31c863b00ee050c0a881eb0071001600b86790c1e003c1dd90b3073e00140fa8047006a1d748f58038800b0dac00b800f21660e7c31c863b006e1d748f5800500ee01e40a1815103d6017a023c00f002e0eec33c860f073e07d46668d85198100de00b800f21660e7c31c803703ba088c0028053008e003c1cf80171a5234346924053801e0e7c00b8052800b005c00280431a3e35a46728d6518a2106c127814f0392325a029cd1f15ee3392023caf719da34346784037806a3304664800f073e005c859805f00f21b5c3838d0d1999003e01b8053001e002c02383ab076601ec2328d78806f003c0058047076218e431d805300d211941bc8c5100c2325c0ca80370c0235c4129814f01ea10f430c85250696359421381c3036e339415281a3198101a600b867900d1014e007800b008e005c30c86790c3a12d402980698c1e224c84640538c32003c31d86370c3a002c02384b506d618e46a783b100d20de465f8c2902063a346d18053014501a6007800b008e186431d861d096a0dac1d8806918521ea436c4069801e002c02383b10c7618dc31c8d4f1d1a02da023cb99002e2ec4023800f0c022f4c129806300c210cc30c80690a8e14942328ba1069603e40a68195178a109c0e74069801e0dac5ca800b00da2ef431c86370c7603646a780690f9e468c05bcda300a602d4051c0170c721a047514053802e1a040298e4880db003c31c86190c7618741b584b500da2e52023c00f0016005c33c860f17920e9c1d68bc111262ef2007cbcd0c7218ec7f4800f1ada0cf47a68cd0801f005c6968fe900160ebc6c88061087a005c33f86390d0218ec05b838708ca028c00784050e42011c668400f9fd2002c1d78d91016e317c3008d9904a611a41f780f50c7218dc6c483350b7a109c030843d0b1a168c3aa8cf50b8a003c68888e71ab1028e30080a2816f002c31c86370c76199c3e7407b801618e431d837900f5028e30c803b0082374a03dc30907620eac6b040618c321874259405f80be2e941028cac80bf005c65a4039802e32d407a8077029e310201bc01717620ec468f4035974a010c6604017807200dc01a80170c32187c15f831d1fc100e600b861d0b46196201bc035002e163413b8639014607742d886030c1600dc18e8039190e42ac6208cbd19ae32b42108df88073002c31c81dd002e18ec37389910b46008c01c837f028100de31c80a300bd00d601a803680bf077465c40359416187c01a826504c60b0201ac63901460bd40ee8a5f17522e94051861d002e1a2c005863903ba2c442274017802e18e430c86370c3a44842de4017806a005c051863903ba08ca00bc637006a18e405181dd002e01d45d28c8702ae334200bc0a3002e18dc31c81dd04ee26341f78ba5195a42ac65c80610c0616f407b831d19ae0e7c6438cbd04ba065c0e840358c7218dc2de8639014601ec0ee8035002e09dc33f86371932017c65690ab19a2428405b405f8cfe326431c80a303ba09dc02f80bb017e18e46568c870aa2058a05fc63903ba42aa05dc639101501ee01a8037814600da036c05b0eed00de31c863703ba0b3c65c4035802e028c13b867f0c72187c33c86370c3a1e7416081dd058a09946878a5f0c5249ac17a80e90b7a180c1cf91e117b60e441ba83471d5e087466490ab1982335c0bb8cb0802f028c00b82630c3218742ad8105004600c4042907504020a748528393014d005e6ab8263014619fc30c863b0c3a08040fe82a5004600d401c84b3096a06441cf8c99002e04dc8bb8c87188201ec60a40178c76036413180370c720b149358b11002e209c4dc8670806f18ec1238165026d005e131926b0cfe1a0430e8c8b041a03f2005c017005202ec036800b14d20bb40058a69017e2af401b801701e628446da850b05ba0b6c0b48315021219c4113882313560b948bf4109801613f455783cd1356084c57140f3801629a40368037002e035e0798dbc817f00dc036800b05da02fc4d583cd01ae071433840d78016005c01b86af1fae0f3433687fa817f01b4176811080db002c00b80bb0e562b9a01bc0370016005c03680bb213229a2036c0bf006e002c00b85b50d5a01b4682819303660b442d78ae6817f002c00b85af15a502f628b80d6806f005c2d78036817716bc00b40378242002c5738a1115a602fc534803705de191c0058839159211f46368166806f002c5088135017604845738abd0016123c571400b82d60584084858d002e0b9400585b5006e02f410c867107fa119a05ec161001600dc00b85b5017605ac3228e3f0d2629aa01bc037002d002e0b082e50b1a002c00d80bd03da080c00b85b5229a02ec2338ce2817b04845098e3f017905ae00b819d02421ccc5754161802e16d40908109017605840058c351362191433885b323d2261c0bf816b0d2505fe39b89b082d7177400b86ad04ee484c4d382ed002e34140b3d0910325058605f898f026a30d405d41358b6a005a090c72b002d042600b85b5017603363378ce2817f00a400bc00d017e26bc00b80010abd)))) (q (q (ReplayFast.packedGroup 6 0x19b402940b7879a054a056c2e500d9028e05181a101460ec41d28f8c814737d46fb83a31bf502860ad90608007000c0564085800604b203fc0031b2901ee00180c880f3000c403407780060c8a036c0031b1901a600181e480c7000c61c4061800641b2029c0030e3501460018afc809b000c81c40498006292a023c00310e5010e0019064807b000c30640378006201201ac0030d0900960018634802f03e4095401180060762004c0530b6a00940088a85007a002401b80da8013014c0128011150a00240c6801713f601a40058035088a370454186ad05e20c1c25d85af009224ac3bc8fb0807b0044012892b002200944588069001601cc00b89fb00a633cc2d78a86806b00940088a85125600f4458803500d2002c03980250022036c1ac84c3076d00f6034800b00220094029803701b60d642d788e3150d00de00b8011004a27ec0298c6d0b5e11d43308a86806b0094008805301c632248c78992804b00a4029401780a600a400880690016014c00b88b1006a2a0c2648037004a036a01bc011010a3224041835113263a340938a84806b00d4008808500d23224041835113263a3446f8a84806b014c00880690016005c45880db098600960da8042802f1944029401180a60044004818d004a00d400b86710bb216bc0234017804a014c0088009031a005c0a180991d423e5c88f839701f215240cc842d04a6018c0e74035806a13c401b40358022014c004818d004a19c401a85d7006e14448f48944806b00442eb80530012063401282ef054a0c4401a85110b5e2c0201bc053002200240c6802505de0a9418880359b960c1c2dd81fb03d1009602980170ca2005c008908f004a286c514830c804b014c0088009031a248417683cd22322622008c017211e01dc0128b4b164601ec00882ef0d0e0a94188805312c244644e782e50b7616bc0058b55003612ec0f683071f61009603d801101ae014a008c053031a16d4030818d00a6005c2da896101e201ec00889cf0f8a44648188b548023014c2da8b2312c20e7c152895f15fe03ec1bc80110b5e0d5422488a71f69005e01a80a100a60094028803d006e143c012807900a6005c357804c802f005c0294037804a0144029806d006e00f2036c02500a201e40368a36806f014c357850b009a01e2012c0530b5e00d4012805300fe028c0cd8036814730d4592407fa322009202fc48d0295009603c803500a6017c03f8025010601b405b80a3002a16ec0058175036902de0288a38814700d4050c1b305a201e204cc2ef062d024e264800a804b01fc1888025139a017c01a80530b76002c0ee84c91e5d01fe02f807f006a014c4e7850b0b76002c0ee891100e627746fd84c3137e462c4e9407f80d201fa042c5af00a501fe005803500fe014402982e50a16020c661820f098638fc593407f80a60c44695405f80f21a1c18880530af2014402f86af00fe05bc0dc85b901d901fe029805f0d5e142c2bc805100f201344c4405f8af2014403c805f0af201e403d808300d901ee028803d00a501e6029818d001201441888f06806b014c01a8079111e0bb488c814680f3088c172807b00f20ff44684079911e0fbc475808300f101ee01a805280f301e44684035831a002401a407991ba13f45e5406d81b20bbc03687d711ba0e5c83c8315062e447c12785190a9a04540e4406d85de20ec83c8ea1223e0c5418b825d033210b407c81cc80bf262444787d71399014602985b500da017c4e78b5700a205cc57f85d3010632a4338406d80be01b403b807900a6258435689cf0106341459181a511d101e601b805280ef16d4029406d939a00045a540698b76014a030d1bb1695017e02985b512c217cc5ab4059a12a002a029c00d00a62c1402c8b590bae19c402991b700b22d6402f800b019a411402a405f80b22d6402982931609016600089d500a6022c7ee852280a7014c34380591b2e2d6202cc0030af2144402c82e30d6a1a1422e805f13aa02d40a282972286118c22c863f1b72006424581850b79017e7908b6280b3014c54482ed00b20f344ea405980a607c4544405380b2063435380eb1052014c5ac89d50cde338c02a865301422d8a02cc05101b2014e001818d0a220c8c2c782e313aa2a2402980ff23462d62029c9d5147e0ba488c896680a332bc0c6404d835a447a023c9d123d22442022c3590015010e2da8a84807b16d451c403980e6024a01bc5bb001500d62da88e8802f16d45a5400f8e2a1bfc0ae81bd00ca0aaa001c003001e041c1e5800319d20214026877c801f003c00b86790c1d003e01a800319d2000c007803702b61df201bc0030cfe1a0431d8044806b0184220800f0006005c33f86190c3e1a0433c863714ee0cac01a815b00fe3fec0c490b7058606a413880e6806b000c33f86810c760262007c00f00060f0c7f4400f8c02350c01a8d3b001e351a01acd43001600d41d08d38806b000c33f86390c7601441bc837f067e33a4209400f8006224c1e18d39000b0eb400540039fd2003c00b8679000a0efc307800303ea2e92001c005002e187c340867900060cac1608bb48007003c1df8679002e183c2d8800300c1001600783bf001e0eec0028d6d0086334400b8d2d001e16c41cf86390cf2077428a822315ee33d2002c00f002e0eec31c8681000a00dc01e8035250a) (q (ReplayFast.packedGroup 6 0x2ac033804f004e02b417683cd147a02ca006c0ab02da019c02784d1001a02a405584f500ee030406180bd1c2a118c8fe83d520e6210c25b400d815613d400680810116468c001400d815613d43388067009e009c05682ed079a0312001c00d00050236006808c819300340e940c5801a054a02ac00d00a9030e0068e1a818300347e140bf801a1fc205cc00d15f102de0068a24816b00344dd40b3801a2c6a058c00d14e902b60068aa0815700345a240a9801a2dda053c00d140902960068970813b00344e44091801a277a043c00d1339020600689f080f30034524406f801a2d22030c00d13150166006894c80a3003448b404f801a2e3a016c00d12b5009e006804f005a1ad408b8011004e3f5c0268b772042035a027c061005b003403b8fc30d6a00b45bb807917860022016c00d009e0b8c4f8807700063f0c437850b05ba21b40b482770312048c028802d163501462f886b520fe01ba027c00d05c627c403b80031f860b9c0ee804f0be209dc118809d0396048c0168c11178e2c6c1438050805b003401691b100b22d12027c00d00ee3f0c5bb805f1786013c5a2407780ce0e3a035c00d1301019e006886f00ce01ac07f8003234600ac4f8406b801a01dc550849900d60004040406b801a019c00191a313e2163c06b4067801a01dc550806700d61264040c9f122322602035c00d00d601dc5508b7700ce13ec52d85ad163501de006807710de195414b8e930216021c52e80b3227a1cb203bc00d00ea414c0358b77213e2c6a03ac2e30a2201da035c08b001a01ac58d84650a161aa4294886f18ea158429983dd0caa06fa035c00d0006142c03a806b0ac2044c235805500fb212400540758a1611c4609406b801a21bc3d14067801a01ac5bb806709e602b2035c00d10de0c0a033c00d16ee019c006886f0ce200ac034c00d01fe3f0a033c00d01b2423c848807480bb2e144f485f31531013e6eb8008809713a400440478a1e01dc23e80dd056a06041ba40359e460e7c352866b10520b9482780350f12257c02780fb0f79010e1aa800a804f004417186730cd619b433a8009004e0a5c1c18241008639d4195832f0af6314c61081f30312056c39a4043804e0b8c14b82490dd2009c1718297048249b4339822306220fa419d8065049e47dc26e832b23a21d340cf80ca804f19d41718047004e19b41718673065619ac0088e750af630848714027804e020433a866d0ce60b8c19586e900b9009e09e866d05c60c4408b802703d20064839804b0086002c0338c231c5211e2033c04b05c619d408c8c43031d012e33a82e3008f08ec098818a80870f3c35d80670cda088c1f4825122c2010c0f9916f083205c408040438cea19b45d180b510423ab413340278cea19b433982230622017418e916509ba02ac05a823707d2178c8b3874d23a229bc2d28ebb0202109426a4011822e0a5c2f88047004e00a400880df1ad6373c219846d0085011e0138297005200442f880df1ad63f14236845b0087029c16940278052142c00882e31bba030401380ab1ad61adc111831105a60a5c2f880e5014e1064021832d1c0e0fa419d85e301f20472013c50b027a010a008c6b70a160b8c04880b92206045c062801100d60d8c162838b0652009c0234011822e440c05c80c506f2014c0608ce90869000e00180b7152e012c07440038022000c0524011816e2a5c0088fd51f8619c2001c0a900d2002405b8a97058a000c0058b6d05c6423c59d8d4f22aa36ec58981232222100a001c0b7152e218c05482c500061c5c03e8e588007000c5c38ecd00aa01a4004908f167611dc05886168153000c05b8a97002202a205bc003016e0c443468b8701c602fa05bc00306221a340348009016e19c427b8b13079a382416d40b780060c4434680b700060c4434680bf81d6279a056c00905ce1a9c40c400380061a1c64a80c8800701a4004800300ea2db46c08b3b017e01a47ea8670814b01d4034800916da36040664003a11e2cec034800908ee1a9c32a8caf16da000c5898b831c3638748aa90330016144c2d8869d0bba1722001c003152e2e0c2c780ad13cd000e188868710c6195479187b301a2033c03480a50006030c89e810e80d3039c0768b1300d219c404184fd167503b628280ed0a721fa40b488a905b903b60088a97170e1a341e689e700222a5c17680eba23225e2073cfc300222a5c33682e500da1a9c5c3805301c502b62f9897880c31ad4056404b8622039c52880c504461adc2858547008601847498297015a2e1c1738ebb1c3a191c6938c9f01f20abc1568195049e012c0dd40e7952e1adc07580ad01cd03ae54b80e993ce018c5c18e0903ba17fc6598277220217c2073c0c51c3a1adc062850b008634bc14b80c1058a3aec37484d4819b020c59d40c9970e2cec2a3815f001213d4335805313ce35145c1406980d2407c3388b1309ee03340044069a03e427c5894003952e0b8c5c380691c122db435582e317062c4c32a84d90fde01e459d80c90012387447f8477105a000c7e887011e7d038e04180d902e6035e70d8670819b2db40af85370a4a05a466e9237152d03260648a97019a2e1c8968a96819b2cec32a86a70e8d032617180c90a22151c0868b3b09f201dc35a806d170e002474784da81932cec27c901f0ce102fe0418fc28177) (ReplayFast.packedGroup 6 0xce01289968063009454c401580d2024c00a402d805a0004018897309f216d42dd897b00c2011401984928063007c4bd8889006100ce2e889828063253c433802d80122572014c0010b6a2552012c029000100862dd8000802304940ac400d9b3a0002001c06d0415000600480310002022c02781dd0022000c60b80628007000428582e30116013c00181dd1b9e32647168287006d000e00e8001009e000c6cb81dc800700c40008cbb00c5000600080250062022c2c18002800300b4006808701b6008400080b0801b00b406d8351004a28f433880b101b22ffc04583cf00062074006402d803a00cc03782ed007a00b404e403d803a01bc01281730ce202e406c84f7015100b688c802c80030d6c000402186a206e47a080208067007c0018045220600c6012814a8003000400140258082000c2e8800c80270364004c0250062002400940318b6e009601e80098012193c84781aa801300242da8009002616dc004c50f006611ec649803d17d600a401f8051004a025c018809b0fa21fe4004908300b232544328e870f7101663cf80290ff2025442881b309e608ac72e4025807a2fac01f8033004a07740948286804b00f401285bb0d5a2ebc6d4402588f6324c01e8beb00b6060401287cd068616ec01e80330052014432e847b1b520074862804b095e144c02c805d12f501667a3805913c5009632e802480b3084c16d82ed026616bc01d404b970a279454a8e8712ed00fe01f804a804b00948f0833d0f290146028803d006615942b38beb06a23a342d789ea80a32fac1a8857e809734147c983bb00f500f6644835100d500860228002803310e402f40118246142c17181890022072c35b8019007a17c401080371b9d00860d4808b218600840ef828702fa1e1c307403d9ad619a200cc50b02460b8c0c48011039639940be8be90042012c01e91230031012e2858e650246072c008817d00422fa417181890be2069c02c80510095002e1d0800a80e30e9c005406d80e6002a034c4c30015019e1d1800a80c312ec005405f89a207ca02cc4d121810026277800880ab1414004405189060022024c66d0011011e33b820e8057022c0154041803a365a01fcc9b018d00e60708b3c806b19ac4a9402ba206138a00fc01d071d004e009801d807e00ac00f80350b7600742da86a713721444682809e806b00ac00f8301003a00fc2dd85b500ce1a9c4dc8511006a0104234845901aa10545f08d051ac6046c8f04035805600fc2da801d137216ec03386a7006a3ffc665813e806b00fc01585b503ba16ec2e3800a803b007c01f85bb001616d401a8067195e1a9c3358049003a00547eb8d05008e2764478803912d5011e67189db12da00e4479401d807e19ac00e8dcb09e219c200ec03500920c0401f85bb0016192c2da8067195e1a9c028801d0a1e341402a87b9028e155c0d984c90aaa011c4a44055807e1a9c0248caf0b6a014400e8d050b76015435e80671ffe077401a800b0ce2171c27d84f30c0200248698f6705ce010488c89b680ab00fc0248caf0b6a0144644801c80a332bc338858318960362023c4f30082002404f80471ffe0ea2024ccaf00bd00fe0338055003e03fc00185650afa007c034802b80020b94827802b003d00d601a803f0d4e19ac0248001009a20a400180b110ce036a024c01f006a00fc0338055010e03fc61a8002807f007c17d8c3d0c0609ca01ac03f006a02bc00f4035807e20a433586a7009a16ec005803507fe0b94036800901b611dc6e584f1195e007c7a483731a0a22ca01ac03f1052036c35382e500da00242dd85b50cd6372c6f0804d001632bc546803509760d54224901901f6360445a403f8b6a007c84c803f00a20b9c02489970f6a2a52028c01f213200fc2da86a721a61774028899700ae2a52028c01f0b6a426401f804998fe338a01fc5b500ce00ee5498e3f153500d605885b514e500be63f8ce31535007e00f864b0356007c2dd802f0c96019c353866b010a1fb401d84b5006a007c2dd864b00ce021401786a70fda047c01f8ce9027500fe00f802f0d4e00d45f28d5e806b007c2dd864b00ce0214005802f0b6a19ac35387ed007600d46af803f02b603bc25a866b0016077409780490956028a01fc02f003e192c23d8c6d1a4500ee03f8190805f00a400fc0670d4e007c76f8ec31855007e017858f003d00be0338055001a15a40178071000603042be402f995e03640178d4500a100be32a801f00ce01540178061007e01d4167402f80ce01542b4801f005e02fc2f980570bfe029c2ee82771d3600ec219877a805f019c02a86a70c92422417390510b29007e03380550d4e007c02c80b7005e00fc167804f016a30d4729800305ce01dc32a905100ad00be033826e803f020400085b7001632bc0338071005e0d5406c8055001a15a400f80a500f20244046864906e616546c9828104f20ac42f0808e803f020400080710b6e00bc0059155003e0022017c0c90139007e040802f003d020600185d700ce338c02a40678b5216bc0018e3f00cd009e2d7800d0b52009a035c0030e8a0032027c00d022e009e71f8002801b01ac0418067010200341c780c0801b02040068009004e02b4033804f05ca22841fe80c2815302ec0044081815201ae0408027015a019c02782ed004e02b488c806a8153))) (q (ReplayFast.packedGroup 5 0x1ec349805a804b01ec0178025003a002461a89ca805f01ec017403d804201b2017c009003a00bc57d40258012163c71f8b468047008403440178092012a007c00f1d410036013800d000a005c5be8005007a217c01186710b7e409a011c5e5223e10b41778647062a0c5c07c806f0b8647ba00bc00d001e001471f805e801f0bbc002911f01323e5c216819904a603e40078e3f0bd50036002800d002b009c526400d800a009c005ce3f14a90016010801f0bbe005c0028a4f001228c402288e2800b008401285df0b1a001400a800d0016007c01181dd00da37ca006c0050bbe007c006802392ee30d448a400d803e00542ef8005001a159417680770af900360ee8009001900562ef800500aa01040a38e87112d001601285df00aa01ac1118023000a007c47e800111ea05ec46b801500e6013200ac1e90099001601280230bbe01ac00a81e9003e001401f89770aca0f347eb894b02722562002c01f002a0094011806d000a38940a48f9b1be5005601185df008601b400a81e700da0822021c2ed007d008e02a90d901121ba45a69107004603441108242802b010c2c980151c19010e01280550b1a177400a8c051c6e06440048ea902a90056004806905da016a002c06d0b1a00240028d530016389402980148017015435e86c901a6002a002c055070a164c7018fb10d7a1b24002400d80da2ce403481251d3200346fd402f8bae338a012c68700ea177c02c82e700aa163400f802101120194012802f0086446444b40658042007c2ef80590bce0194031856500f215fa032c055003e0b9c03288fd05ba01f40b4886111ad0196111806d0e6e47bc1688209050a06bc0e0405985ce01543438021007e051c00f897700ea022402183cd00fa252a021c1dd10ea0b4200bc5e70bd201c402182ef00b201940f680168087010c033807b8aca0084022857e80f30024010804500b501c661a8067803e019a037c1990a92185c26981cc80cf1a1c03382230bbe0092033c5df00ce47a400f806280cf019c00f805c80cf191477382ef0bce17a400bc397062e0c540ca801680b30bbc32282ac801b0284006405580de0032025c05500f1010e004805a80170014806900f00164022002c0052016019c8034005800a01c4802402d803a00b201dc05b008a010c02c4025804a012a017c025005d00d6012803a800f009401a4001800e000203ccdcb000101de012899a80eb00946bd4073804a4452037c2c9000101ae356800080c7009454a405f804a2a6a02ec0251259016e01280da80b300945394051804a2a32027c0251169010601288b8807f0094497403d804a2a4a01bc02513fd) (q (ReplayFast.packedGroup 4 0x2c4838e8d0002225400988f3002e0c3403080bd11a9002e002804500d2049424d866f092d0016003800311f601a4092803f000625d45c080051d0e278a003c003000e2e0471f8b8a800f0154002800d00163a84003400b80aa00140078003001500260048b3e8023002459b400780060052002c027006a000e00480250006001402d801f000e015400e804f00621914008801700a6360402840118012016c024806308ee2162003c58d004a000c002801f005200dc0f6802100d60024172805b002e006c1018053009a014401d80610471001600f80050022015400181c7002e014c0158019000d00160088055000600940118645000a3a8400b8a430a2e1a42011c02500220154001801d002e294c004803908ee40ec5c24011801200a4012801d003e00b4011802f00722dbc0d984bf007a0042011c02d003e000c0128009002e014c0108047004600e459c817316a22bca016c01f003a000c012890111fa005c5a8817311a500a60018025005200b400f8033124a01540a38023024a00fe6dd80168067007c02e80051d41000e0128033005a00fc02a801d003e27a4480803104fe0084001403f806600b4012801f003a27a401887c514a500ce017801f004a00cc002805700c500a60048025005100be0028fc8804b002401280050c8a) (ReplayFast.packedGroup 0 0x21003e009c0018001002238fc0044001803a000c0038005008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40455 : (runProg 6 (evenMask 217) (s40455,get4 s40455 0) p40455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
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
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h118 h120
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u154 := (R (R (R (R u26 (R (R Z1310 u18 18) u25 25) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u140 := (R Z3433 u208 208)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s40455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4462,(R (R Z7763 u28 28) u108 108),(R u1 Z3 1)⟩,⟨(R Z968 u84 84),Z5438,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1951,(R Z6086 u108 108),Z1951,Z1951⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6808 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4763 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1194,Z5615,Z1194,Z1194⟩,⟨(R u121 Z2119 121),(R Z6280 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3206 126),(R (R Z7043 u28 28) u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4893,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1597,Z5727,Z1597,Z1597⟩,⟨(R u126 Z2380 126),(R Z6456 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R Z7265 u75 75),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5188 u84 84) u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1763,Z5856,Z1763,Z1763⟩,⟨(R (R (R Z2585 u18 18) u58 58) u178 178),Z6650,(R (R (R Z2585 u18 18) u58 58) u178 178),(R (R (R Z2585 u18 18) u58 58) u178 178)⟩,⟨Z3866,(R Z7532 u18 18),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4516,Z7824,(R u65 Z21 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5459,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),Z6128,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4803,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u121 Z1277 121),(R Z5648 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u108 108),(R Z6330 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3260,Z7099,Z3260,Z3260⟩⟩,⟨⟨(R Z436 u75 75),(R Z5094 u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1643,Z5761,Z1643,Z1643⟩,⟨(R Z2426 u43 43),Z6506,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3503,Z7378,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),Z5247,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R Z5970 u80 80),Z1819,Z1819⟩,⟨(R u116 Z2647 116),(R Z6717 u18 18),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z4030,(R Z7589 u28 28),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4630,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1124 u118 118),Z5487,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2023 71),(R (R Z6178 u18 18) u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z6874 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4839,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1392 u75 75),Z5670,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2256,(R Z6370 u18 18),Z2256,Z2256⟩,⟨Z3321,Z7146,Z3321,Z3321⟩⟩,⟨⟨(R Z519 u43 43),(R Z5137 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1694 65),Z5781,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2444 107),(R Z6548 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3637,(R Z7437 u80 80),Z3637,Z3637⟩⟩,⟨⟨(R u1 Z823 1),Z5270,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1851,Z6002,Z1851,Z1851⟩,⟨Z2731,(R (R Z6750 u18 18) u75 75),Z2731,Z2731⟩,⟨(R Z4182 u84 84),(R Z7629 u108 108),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4686,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),Z5588,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2067,(R (R Z6220 u75 75) u108 108),Z2067,Z2067⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z6940 u80 80),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z330 71),Z4862,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1541 126),Z5697,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2330,(R Z6412 u28 28),Z2330,Z2330⟩,⟨Z3378,(R (R Z7203 u18 18) u75 75),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z5166 u84 84),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1740,Z5831,Z1740,Z1740⟩,⟨(R Z2504 u80 80),Z6602,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3694,(R (R Z7497 u18 18) u108 108),Z3694,Z3694⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5297,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1902,(R Z6046 u18 18),Z1902,Z1902⟩,⟨Z2837,(R Z6785 u80 80),Z2837,Z2837⟩,⟨Z4326,(R Z7733 u28 28),Z4326,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4473,(R Z7772 u108 108),(R u1 Z7 1)⟩,⟨(R (R (R (R Z994 u18 18) u28 28) u52 52) u148 148),Z5443,(R (R (R (R Z994 u18 18) u28 28) u52 52) u148 148),(R (R (R (R Z994 u18 18) u28 28) u52 52) u148 148)⟩,⟨Z1961,Z6100,Z1961,Z1961⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6812,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R Z192 u84 84),Z4772,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1205 u56 56),Z5630,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2126 121),(R (R Z6296 u18 18) u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3228,(R Z7052 u75 75),Z3228,Z3228⟩⟩,⟨⟨(R u71 Z370 71),(R Z4899 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1602 u93 93),(R Z5734 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 Z2388 126),Z6468,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,(R Z7273 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z5214,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1787 u43 43),(R Z5864 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2602 116),(R Z6658 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3967,(R (R Z7542 u18 18) u108 108),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1086,Z5465,Z1086,Z1086⟩,⟨(R u7 Z1995 7),Z6138,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z6856,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4809 u117 117),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1360,Z5655,Z1360,Z1360⟩,⟨(R Z2188 u108 108),(R Z6340 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3293 126),Z7106,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z467 78),(R Z5115 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1655 u80 80),Z5766,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2430,Z6514,Z2430,Z2430⟩,⟨Z3525,(R (R Z7402 u18 18) u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z746 71),Z5252,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,Z5978,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6726,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨(R Z4121 u84 84),(R (R Z7593 u28 28) u108 108),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1128 u118 118),Z5492,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2041,(R Z6192 u75 75),Z2041,Z2041⟩,⟨(R u57 Z3033 57),Z6888,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4845 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1430,Z5682,Z1430,Z1430⟩,⟨Z2260,(R Z6378 u18 18),Z2260,Z2260⟩,⟨Z3326,Z7153,Z3326,Z3326⟩⟩,⟨⟨Z550,(R Z5142 u84 84),Z550,Z550⟩,⟨(R u65 Z1701 65),Z5788,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2458,(R Z6558 u28 28),Z2458,Z2458⟩,⟨Z3645,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z847 65),Z5275,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1860 116),Z6010,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2740 u61 61) u181 181),(R Z6755 u75 75),(R (R Z2740 u61 61) u181 181),(R (R Z2740 u61 61) u181 181)⟩,⟨Z4212,(R Z7649 u28 28),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4704,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),Z5593,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2072 120),(R Z6238 u18 18),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3120 u108 108),(R Z6961 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z334,Z4877,Z334,Z334⟩,⟨(R u29 Z1554 29),(R Z5703 u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2342,Z6422,Z2342,Z2342⟩,⟨Z3385,(R (R Z7217 u28 28) u75 75),Z3385,Z3385⟩⟩,⟨⟨Z599,(R Z5171 u84 84),Z599,Z599⟩,⟨Z1749,Z5838,Z1749,Z1749⟩,⟨(R u57 Z2518 57),Z6610,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3729,(R (R Z7508 u18 18) u108 108),Z3729,Z3729⟩⟩,⟨⟨Z919,Z5302,Z919,Z919⟩,⟨(R Z1921 u117 117),Z6054,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2843,(R (R Z6789 u80 80) u108 108),Z2843,Z2843⟩,⟨Z4350,(R Z7738 u28 28),Z4350,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4488,Z7798,(R u1 Z13 1)⟩,⟨Z1027,Z5449,Z1027,Z1027⟩,⟨(R Z1973 u118 118),(R Z6110 u80 80),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2939 57),Z6817,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4777,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1212 120),Z5636,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2151,(R (R Z6310 u28 28) u80 80),Z2151,Z2151⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7076 u80 80),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5065 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,(R Z5739 u117 117),Z1606,Z1606⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6478 u108 108),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3470,(R (R Z7283 u75 75) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z705,Z5237,Z705,Z705⟩,⟨(R u107 Z1793 107),Z5954,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2630,(R Z6674 u108 108),Z2630,Z2630⟩,⟨Z3990,(R (R Z7561 u18 18) u108 108),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4570,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),(R Z5469 u117 117),(R (R (R Z1102 u18 18) u30 30) u150 150),(R (R (R Z1102 u18 18) u30 30) u150 150)⟩,⟨(R u71 Z2010 71),Z6152,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),Z6862,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4830,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u155 155),(R Z5659 u117 117),(R (R (R Z1365 u25 25) u28 28) u155 155),(R (R (R Z1365 u25 25) u28 28) u155 155)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z6354 u18 18),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨(R u126 Z3303 126),Z7121,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z479 78),(R Z5127 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1659,(R Z5770 u117 117),Z1659,Z1659⟩,⟨(R u107 Z2434 107),Z6524,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3548,(R (R Z7408 u18 18) u80 80),Z3548,Z3548⟩⟩,⟨⟨Z775,Z5257,Z775,Z775⟩,⟨Z1833,Z5986,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6734 u18 18),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨(R Z4144 u84 84),(R Z7601 u108 108),(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),Z5497,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2054 u56 56),(R Z6202 u75 75),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3048 121),Z6900,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4851,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1443 u90 90),Z5687,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2295,(R (R Z6386 u18 18) u108 108),Z2295,Z2295⟩,⟨Z3353,(R Z7163 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z557,(R Z5149 u84 84),Z557,Z557⟩,⟨Z1712,Z5821,Z1712,Z1712⟩,⟨Z2472,Z6572,Z2472,Z2472⟩,⟨Z3663,(R (R Z7464 u80 80) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z854 65),Z5287,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z6020,Z1879,Z1879⟩,⟨(R u62 Z2777 62),(R Z6761 u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z4232,(R Z7674 u108 108),Z4232,Z4232⟩⟩⟩,⟨⟨⟨Z158,(R Z4718 u117 117),Z158,Z158⟩,⟨(R u71 Z1174 71),Z5601,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2076 120),Z6252,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190),(R Z6995 u28 28),(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190),(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨(R u7 Z338 7),Z4883,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u29 Z1566 29),Z5710,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2348,Z6430,Z2348,Z2348⟩,⟨Z3412,(R Z7232 u75 75),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z626 78),(R Z5176 u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1755,(R Z5843 u117 117),Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z6626,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3756,(R Z7517 u18 18),Z3756,Z3756⟩⟩,⟨⟨Z940,(R Z5308 u117 117),Z940,Z940⟩,⟨Z1925,Z6068,Z1925,Z1925⟩,⟨(R u120 Z2856 120),(R (R Z6796 u18 18) u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z4364,(R Z7743 u28 28),Z4364,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4506,(R Z7808 u108 108),(R u1 Z17 1)⟩,⟨Z1050,Z5454,Z1050,Z1050⟩,⟨Z1977,Z6118,Z1977,Z1977⟩,⟨(R u121 Z2949 121),(R Z6839 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4782,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1224 120),Z5642,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2161 u58 58) u170 170),(R Z6320 u80 80),(R (R Z2161 u58 58) u170 170),(R (R Z2161 u58 58) u170 170)⟩,⟨Z3255,(R (R Z7091 u18 18) u108 108),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z421 65),(R Z5072 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5746,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2409,Z6492,Z2409,Z2409⟩,⟨Z3475,(R Z7353 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z714 7),Z5242,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 Z1805 107),(R Z5962 u75 75),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2642 116),(R Z6698 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z4010,(R Z7578 u28 28),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4586,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1113,Z5482,Z1113,Z1113⟩,⟨(R u71 Z2018 71),Z6166,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6868,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4834 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1388 u75 75),Z5665,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z6362 u18 18) u28 28),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3317,(R Z7130 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z514,(R Z5132 u84 84),Z514,Z514⟩,⟨(R u1 Z1677 1),(R Z5775 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u107 Z2439 107),(R Z6538 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3613,(R Z7418 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R Z781 u14 14),(R Z5264 u117 117),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1845,Z5994,Z1845,Z1845⟩,⟨(R u116 Z2706 116),Z6740,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨(R Z4168 u84 84),Z7613,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),Z5502,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2059 120),(R Z6212 u75 75),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6911 u75 75),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4857,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u29 Z1461 29),Z5692,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2313,(R Z6400 u18 18),Z2313,Z2313⟩,⟨Z3372,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z5153 u84 84) u117 117),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1726,Z5826,Z1726,Z1726⟩,⟨Z2482,(R Z6586 u108 108),Z2482,Z2482⟩,⟨Z3689,(R (R Z7479 u80 80) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z909,Z5292,Z909,Z909⟩,⟨Z1895,(R Z6036 u75 75),Z1895,Z1895⟩,⟨(R u62 Z2790 62),(R Z6780 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z4246,Z7705,Z4246,Z4246⟩⟩⟩,⟨⟨⟨Z164,(R Z4756 u84 84),Z164,Z164⟩,⟨Z1183,Z5610,Z1183,Z1183⟩,⟨(R u57 Z2100 57),Z6264,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3200 126),(R (R Z7038 u75 75) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4888,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1585,Z5715,Z1585,Z1585⟩,⟨(R u62 Z2360 62),Z6440,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3422,(R (R Z7250 u28 28) u75 75),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z683 78),(R Z5181 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1759,(R Z5849 u117 117),Z1759,Z1759⟩,⟨Z2560,Z6634,Z2560,Z2560⟩,⟨Z3823,(R (R Z7524 u18 18) u28 28),Z3823,Z3823⟩⟩,⟨⟨Z958,Z5433,Z958,Z958⟩,⟨Z1934,Z6078,Z1934,Z1934⟩,⟨Z2868,(R Z6801 u18 18),Z2868,Z2868⟩,⟨Z4448,(R Z7754 u28 28),Z4448,Z4448⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4464,(R (R Z7765 u28 28) u108 108),(R u1 Z4 1)⟩,⟨Z969,(R Z5439 u117 117),Z969,Z969⟩,⟨Z1952,Z6090,Z1952,Z1952⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6809,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z189,(R (R Z4764 u84 84) u117 117),Z189,Z189⟩,⟨Z1196,Z5625,Z1196,Z1196⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6284,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3209 126),(R Z7044 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4894 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1598,(R Z5728 u117 117),Z1598,Z1598⟩,⟨(R u126 Z2382 126),Z6460,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,(R Z7266 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5189 u84 84) u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1764,(R Z5858 u117 117),Z1764,Z1764⟩,⟨(R (R (R (R Z2586 u18 18) u52 52) u58 58) u178 178),Z6652,(R (R (R (R Z2586 u18 18) u52 52) u58 58) u178 178),(R (R (R (R Z2586 u18 18) u52 52) u58 58) u178 178)⟩,⟨Z3868,(R (R Z7535 u18 18) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4524,(R Z7827 u108 108),(R u65 Z22 65)⟩,⟨Z1076,(R Z5460 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z6130 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z6849,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,Z4805,Z270,Z270⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5649 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2185 u108 108),(R Z6332 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3261,Z7100,Z3261,Z3261⟩⟩,⟨⟨Z440,(R Z5095 u84 84),Z440,Z440⟩,⟨Z1650,Z5762,Z1650,Z1650⟩,⟨(R Z2427 u43 43),Z6508,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3505,(R (R Z7398 u18 18) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),Z5248,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R Z5972 u80 80),Z1820,Z1820⟩,⟨(R u116 Z2649 116),Z6723,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4034 u117 117),(R Z7590 u28 28),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1125 u118 118),Z5488,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2024,(R (R Z6180 u18 18) u75 75),Z2024,Z2024⟩,⟨(R u57 Z3022 57),(R Z6878 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4842,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1393 u75 75),Z5671,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2257,(R Z6372 u18 18),Z2257,Z2257⟩,⟨Z3322,Z7147,Z3322,Z3322⟩⟩,⟨⟨Z546,(R Z5138 u84 84),Z546,Z546⟩,⟨(R u65 Z1695 65),Z5782,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2446 107),(R Z6550 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3641,(R (R Z7440 u80 80) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z840 65),Z5271,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1854 116),Z6004,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2732,(R Z6751 u75 75),Z2732,Z2732⟩,⟨(R Z4184 u84 84),(R Z7643 u28 28),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4688,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),Z5590,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2068 120),(R Z6224 u75 75),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z6950 u18 18),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z331 71),Z4863,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5698 u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2332,Z6416,Z2332,Z2332⟩,⟨Z3380,(R (R Z7204 u18 18) u75 75),Z3380,Z3380⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z5167 u84 84),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1743,(R Z5833 u117 117),Z1743,Z1743⟩,⟨(R (R Z2506 u80 80) u108 108),Z6604,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3696,(R Z7504 u18 18),Z3696,Z3696⟩⟩,⟨⟨(R Z915 u90 90),Z5298,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1908,(R Z6048 u18 18),Z1908,Z1908⟩,⟨Z2839,(R Z6786 u80 80),Z2839,Z2839⟩,⟨Z4330,(R Z7734 u28 28),Z4330,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4474,Z7777,(R u1 Z9 1)⟩,⟨(R (R (R (R Z996 u18 18) u28 28) u52 52) u148 148),Z5444,(R (R (R (R Z996 u18 18) u28 28) u52 52) u148 148),(R (R (R (R Z996 u18 18) u28 28) u52 52) u148 148)⟩,⟨Z1963,(R Z6102 u75 75),Z1963,Z1963⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6813,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z194,Z4773,Z194,Z194⟩,⟨(R Z1206 u56 56),Z5631,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2128 121),(R Z6300 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3229,(R Z7070 u80 80),Z3229,Z3229⟩⟩,⟨⟨(R Z386 u80 80),(R Z4900 u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1603 u93 93),Z5736,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6472,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3446,(R (R Z7274 u75 75) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z5220,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1788,(R Z5865 u117 117),Z1788,Z1788⟩,⟨(R Z2611 u118 118),(R Z6660 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨(R Z3978 u84 84),(R Z7547 u18 18),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1092,Z5466,Z1092,Z1092⟩,⟨(R u7 Z1996 7),Z6144,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),Z6857,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u78 Z287 78),Z4811,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R (R Z1362 u25 25) u28 28) u155 155),Z5656,(R (R (R Z1362 u25 25) u28 28) u155 155),(R (R (R Z1362 u25 25) u28 28) u155 155)⟩,⟨(R u107 Z2226 107),(R Z6348 u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3294 126),Z7107,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z470,(R Z5119 u84 84),Z470,Z470⟩,⟨(R Z1656 u80 80),Z5767,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2431,Z6516,Z2431,Z2431⟩,⟨Z3545,(R (R Z7403 u18 18) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),Z5253,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,⟨(R u116 Z2694 116),(R Z6727 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z4123 u84 84),(R Z7594 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4646,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z5493,Z1129,Z1129⟩,⟨Z2048,(R (R Z6194 u28 28) u75 75),Z2048,Z2048⟩,⟨(R u121 Z3045 121),Z6889,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4847,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1439,(R Z5683 u117 117),Z1439,Z1439⟩,⟨Z2261,(R Z6380 u18 18),Z2261,Z2261⟩,⟨Z3328,(R Z7154 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z551,(R (R Z5144 u84 84) u117 117),Z551,Z551⟩,⟨(R u65 Z1703 65),Z5817,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,(R Z6560 u28 28),Z2459,Z2459⟩,⟨Z3647,(R (R Z7457 u80 80) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),Z5276,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1863 116),Z6012,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2741 u61 61) u181 181),(R Z6756 u75 75),(R (R Z2741 u61 61) u181 181),(R (R Z2741 u61 61) u181 181)⟩,⟨Z4216,(R Z7651 u28 28),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4706,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5594 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2073 120),(R Z6240 u18 18),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6964,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4879 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u29 Z1555 29),(R Z5704 u117 117),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2344,Z6424,Z2344,Z2344⟩,⟨Z3386,(R Z7220 u75 75),Z3386,Z3386⟩⟩,⟨⟨(R u29 Z615 29),(R Z5172 u84 84),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1751,(R Z5839 u117 117),Z1751,Z1751⟩,⟨(R u57 Z2521 57),Z6612,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3750,(R (R Z7512 u18 18) u28 28),Z3750,Z3750⟩⟩,⟨⟨Z922,(R Z5303 u117 117),Z922,Z922⟩,⟨(R Z1922 u117 117),Z6056,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2848 u56 56),(R Z6793 u18 18),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4353 u117 117),(R Z7740 u28 28),(R Z4353 u117 117),(R Z4353 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4490,(R Z7799 u108 108),(R u1 Z14 1)⟩,⟨(R u29 Z1032 29),(R Z5450 u117 117),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z1974 u118 118),(R Z6112 u80 80),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2940 57),Z6831,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4778,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1217 120),Z5638,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2157 u58 58) u170 170),(R (R Z6312 u28 28) u80 80),(R (R Z2157 u58 58) u170 170),(R (R Z2157 u58 58) u170 170)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z7078 u80 80) u108 108),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5068 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,Z5741,Z1614,Z1614⟩,⟨Z2401,(R Z6480 u108 108),Z2401,Z2401⟩,⟨Z3471,(R Z7313 u18 18),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z707 7),Z5239,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1796 107),Z5956,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2632,Z6680,Z2632,Z2632⟩,⟨Z3997,(R (R Z7563 u18 18) u108 108),Z3997,Z3997⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4574 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,Z5471,Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R Z6154 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z6863,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z291 78),Z4831,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1368,Z5661,Z1368,Z1368⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z6356 u18 18),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7122,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z481,(R Z5128 u84 84),Z481,Z481⟩,⟨(R u1 Z1663 1),Z5772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,Z6532,Z2435,Z2435⟩,⟨Z3550,(R (R Z7410 u18 18) u80 80),Z3550,Z3550⟩⟩,⟨⟨Z777,Z5258,Z777,Z777⟩,⟨Z1836,Z5988,Z1836,Z1836⟩,⟨(R u116 Z2700 116),Z6735,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨(R Z4150 u84 84),Z7605,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4654,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),Z5498,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),(R Z6204 u75 75),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3055 121),(R (R Z6903 u18 18) u75 75),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4853,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5688,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2296,(R Z6390 u18 18),Z2296,Z2296⟩,⟨Z3355,(R Z7167 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z559,(R Z5150 u84 84),Z559,Z559⟩,⟨Z1714,Z5822,Z1714,Z1714⟩,⟨(R (R Z2475 u64 64) u176 176),Z6576,(R (R Z2475 u64 64) u176 176),(R (R Z2475 u64 64) u176 176)⟩,⟨Z3666,(R Z7469 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z856 65),(R Z5288 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,Z6026,Z1885,Z1885⟩,⟨(R u62 Z2780 62),(R Z6775 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z4236,(R Z7688 u28 28),Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z161,(R Z4719 u117 117),Z161,Z161⟩,⟨(R u71 Z1175 71),Z5602,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2078,(R Z6254 u28 28),Z2078,Z2078⟩,⟨(R u126 Z3195 126),(R Z6996 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4884,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u29 Z1568 29),Z5711,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u62 Z2351 62),Z6432,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,(R Z7241 u75 75),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z629 78),(R Z5177 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1756,Z5845,Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6628,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3757,(R (R Z7518 u18 18) u108 108),Z3757,Z3757⟩⟩,⟨⟨Z941,(R Z5309 u117 117),Z941,Z941⟩,⟨Z1928,Z6070,Z1928,Z1928⟩,⟨(R u120 Z2857 120),(R Z6797 u18 18),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z4421,(R (R Z7744 u28 28) u108 108),Z4421,Z4421⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4508,(R Z7812 u108 108),(R u1 Z18 1)⟩,⟨(R Z1072 u117 117),Z5456,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),Z6120,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),(R Z6840 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4783,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1228 120),(R Z5643 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2162 u58 58) u170 170),(R Z6322 u80 80),(R (R Z2162 u58 58) u170 170),(R (R Z2162 u58 58) u170 170)⟩,⟨Z3257,Z7095,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z422 65),(R Z5089 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1633,(R Z5748 u117 117),Z1633,Z1633⟩,⟨Z2417,(R Z6496 u28 28),Z2417,Z2417⟩,⟨Z3498,(R (R Z7358 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),(R Z5243 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1808 107),(R Z5964 u75 75),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2643 116),(R Z6700 u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z4018,Z7581,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4621,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5483,Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z6168,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6869,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4836,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1389,Z5666,Z1389,Z1389⟩,⟨Z2253,(R (R Z6364 u18 18) u28 28),Z2253,Z2253⟩,⟨Z3318,(R (R Z7133 u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z515 u43 43),(R Z5133 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1678 1),Z5777,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2440 107),(R Z6542 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3632,(R (R Z7419 u80 80) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R Z782 u14 14),Z5266,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u116 Z1847 116),Z5996,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6741,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨(R Z4170 u84 84),(R Z7614 u108 108),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z5504 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2061,(R Z6214 u75 75),Z2061,Z2061⟩,⟨(R u121 Z3059 121),(R Z6912 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4858,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61) u157 157),Z5693,(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61) u157 157),(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61) u157 157)⟩,⟨(R (R Z2316 u61 61) u173 173),Z6404,(R (R Z2316 u61 61) u173 173),(R (R Z2316 u61 61) u173 173)⟩,⟨Z3373,(R (R Z7193 u75 75) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z586,(R Z5155 u84 84),Z586,Z586⟩,⟨Z1729,Z5827,Z1729,Z1729⟩,⟨Z2488,(R Z6588 u108 108),Z2488,Z2488⟩,⟨Z3690,(R (R Z7491 u18 18) u28 28),Z3690,Z3690⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5293,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,Z6040,Z1897,Z1897⟩,⟨(R u62 Z2792 62),(R Z6782 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z4248,(R Z7708 u108 108),Z4248,Z4248⟩⟩⟩,⟨⟨⟨Z166,(R Z4758 u84 84),Z166,Z166⟩,⟨Z1184,Z5611,Z1184,Z1184⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6268,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3202 126),(R (R Z7039 u18 18) u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4889,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1586,Z5716,Z1586,Z1586⟩,⟨(R u62 Z2362 62),Z6448,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z684 78),(R Z5182 u84 84),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1760,Z5852,Z1760,Z1760⟩,⟨(R (R (R Z2581 u52 52) u58 58) u178 178),Z6636,(R (R (R Z2581 u52 52) u58 58) u178 178),(R (R (R Z2581 u52 52) u58 58) u178 178)⟩,⟨Z3824,(R (R Z7526 u18 18) u28 28),Z3824,Z3824⟩⟩,⟨⟨(R Z964 u84 84),Z5435,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,Z6080,Z1937,Z1937⟩,⟨Z2869,(R (R Z6802 u18 18) u108 108),Z2869,Z2869⟩,⟨Z4450,(R (R Z7755 u28 28) u108 108),Z4450,Z4450⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4467,Z7769,(R u1 Z5 1)⟩,⟨Z976,Z5441,Z976,Z976⟩,⟨Z1954,Z6092,Z1954,Z1954⟩,⟨(R u120 Z2914 120),Z6810,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4766 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1199,Z5626,Z1199,Z1199⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6292,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7047 u75 75),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4896,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1600 u93 93),Z5730,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6462,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3441,(R Z7267 u75 75),Z3441,Z3441⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5192 u84 84),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1765,(R Z5859 u117 117),Z1765,Z1765⟩,⟨(R u116 Z2589 116),Z6654,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3895,(R Z7539 u18 18),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4528,(R Z7845 u108 108),(R u65 Z23 65)⟩,⟨Z1079,Z5462,Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z6132 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z6852 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z271 u14 14),Z4806,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1341,Z5652,Z1341,Z1341⟩,⟨(R Z2186 u108 108),(R (R Z6334 u80 80) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3291 126),Z7101,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u26 Z456 26),(R Z5096 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1653 u80 80),Z5763,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2428 107),Z6510,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3517,(R (R Z7400 u18 18) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z725 7),Z5250,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R Z5974 u18 18),Z1822,Z1822⟩,⟨Z2658,Z6724,Z2658,Z2658⟩,⟨Z4042,(R Z7591 u28 28),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4636 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1126 u118 118),Z5489,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2030,(R Z6184 u75 75),Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R Z6880 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4843,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1426,Z5680,Z1426,Z1426⟩,⟨Z2258,(R Z6374 u18 18),Z2258,Z2258⟩,⟨Z3323,(R Z7148 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z547,(R Z5140 u84 84),Z547,Z547⟩,⟨(R u65 Z1698 65),(R Z5784 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2451,(R Z6552 u28 28),Z2451,Z2451⟩,⟨Z3642,(R (R Z7444 u28 28) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),Z5272,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1856 116),Z6006,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2735,(R Z6753 u75 75),Z2735,Z2735⟩,⟨Z4196,(R Z7646 u28 28),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4692,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),Z5591,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2070 120),(R Z6232 u75 75),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6952 u18 18),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z332 71),Z4866,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5700,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2334,Z6418,Z2334,Z2334⟩,⟨Z3382,(R (R (R Z7205 u18 18) u28 28) u75 75),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R (R Z5168 u84 84) u117 117),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1744,(R Z5834 u117 117),Z1744,Z1744⟩,⟨(R u57 Z2509 57),Z6606,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3725,(R Z7505 u18 18),Z3725,Z3725⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5299 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1919,Z6050,Z1919,Z1919⟩,⟨Z2840,(R Z6787 u80 80),Z2840,Z2840⟩,⟨Z4338,(R Z7736 u28 28),Z4338,Z4338⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4476,(R Z7778 u108 108),(R u1 Z11 1)⟩,⟨Z1023,Z5447,Z1023,Z1023⟩,⟨Z1965,(R Z6104 u75 75),Z1965,Z1965⟩,⟨(R u120 Z2924 120),(R Z6814 u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4774,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1207 u56 56),Z5632,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2136,(R Z6304 u80 80),Z2136,Z2136⟩,⟨Z3230,(R (R Z7072 u28 28) u80 80),Z3230,Z3230⟩⟩,⟨⟨Z387,Z4903,Z387,Z387⟩,⟨Z1604,Z5737,Z1604,Z1604⟩,⟨(R u126 Z2391 126),Z6474,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3449,(R Z7275 u75 75),Z3449,Z3449⟩⟩,⟨⟨(R u78 Z703 78),Z5221,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1790 u43 43),Z5868,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2613,Z6664,Z2613,Z2613⟩,⟨(R Z3979 u84 84),(R (R Z7548 u18 18) u108 108),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4558,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),Z5467,(R (R (R Z1098 u18 18) u30 30) u150 150),(R (R (R Z1098 u18 18) u30 30) u150 150)⟩,⟨(R u7 Z1997 7),Z6148,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z6858,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z288 78),Z4812,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u155 155),Z5657,(R (R (R Z1363 u25 25) u28 28) u155 155),(R (R (R Z1363 u25 25) u28 28) u155 155)⟩,⟨(R u107 Z2232 107),(R Z6350 u18 18),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7110,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z5121 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1657 u80 80),Z5768,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u107 Z2432 107),(R Z6518 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3546,(R (R Z7404 u18 18) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5254 u117 117),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1829,Z5982,Z1829,Z1829⟩,⟨(R u116 Z2695 116),(R Z6731 u75 75),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨(R Z4130 u84 84),(R Z7596 u28 28),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4648,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),Z5494,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R (R Z6196 u28 28) u75 75),Z2052,Z2052⟩,⟨(R u121 Z3046 121),Z6893,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4848,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5685,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2262,(R Z6382 u18 18),Z2262,Z2262⟩,⟨Z3351,Z7155,Z3351,Z3351⟩⟩,⟨⟨Z553,(R Z5146 u84 84),Z553,Z553⟩,⟨(R u65 Z1704 65),Z5818,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,(R Z6566 u28 28),Z2461,Z2461⟩,⟨Z3649,(R Z7461 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),Z5285,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1866 u108 108),(R Z6014 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2744 u61 61) u181 181),(R Z6757 u75 75),(R (R Z2744 u61 61) u181 181),(R (R Z2744 u61 61) u181 181)⟩,⟨Z4226,Z7654,Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z5596,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,Z6244,Z2074,Z2074⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6985,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4881,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u29 Z1557 29),Z5707,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2345,Z6426,Z2345,Z2345⟩,⟨Z3388,(R (R Z7223 u75 75) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u29 Z618 29),(R Z5173 u84 84),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1752,Z5841,Z1752,Z1752⟩,⟨(R u121 Z2535 121),(R Z6614 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3753,(R Z7514 u18 18),Z3753,Z3753⟩⟩,⟨⟨Z926,Z5305,Z926,Z926⟩,⟨(R Z1923 u117 117),Z6060,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2849 u56 56),(R Z6794 u18 18),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨(R Z4354 u117 117),(R Z7741 u28 28),(R Z4354 u117 117),(R Z4354 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4494,Z7800,(R u1 Z15 1)⟩,⟨(R u29 Z1038 29),Z5452,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z1975 u118 118),(R Z6114 u18 18),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2945 57),Z6832,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4779,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1222,(R Z5639 u117 117),Z1222,Z1222⟩,⟨(R (R Z2159 u58 58) u170 170),(R Z6316 u80 80),(R (R Z2159 u58 58) u170 170),(R (R Z2159 u58 58) u170 170)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7081 u80 80),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5069 u84 84) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5742,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2403,Z6484,Z2403,Z2403⟩,⟨Z3472,(R (R Z7316 u18 18) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z710 7),Z5240,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1799 107),Z5958,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2635 u52 52) u179 179),Z6686,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨Z4002,(R Z7568 u28 28),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4582,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z5472,Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z6156 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),Z6864,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4832,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1372,Z5662,Z1372,Z1372⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z6358 u18 18),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7127,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z484 78),(R Z5130 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u1 Z1666 1),Z5773,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2437,(R Z6534 u28 28),Z2437,Z2437⟩,⟨Z3610,(R (R Z7413 u28 28) u80 80),Z3610,Z3610⟩⟩,⟨⟨(R Z779 u14 14),Z5261,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z5990 u28 28),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6738 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨(R Z4162 u84 84),Z7607,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z5499 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2056 u56 56),(R Z6206 u75 75),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6909 u75 75),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4854,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1445 u84 84),(R Z5689 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2306,(R Z6392 u18 18),Z2306,Z2306⟩,⟨Z3357,(R Z7181 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z561,(R Z5151 u84 84),Z561,Z561⟩,⟨Z1723,Z5823,Z1723,Z1723⟩,⟨(R (R Z2477 u64 64) u176 176),Z6580,(R (R Z2477 u64 64) u176 176),(R (R Z2477 u64 64) u176 176)⟩,⟨Z3668,(R (R Z7470 u80 80) u108 108),Z3668,Z3668⟩⟩,⟨⟨Z859,Z5290,Z859,Z859⟩,⟨Z1893,Z6028,Z1893,Z1893⟩,⟨(R u62 Z2781 62),Z6776,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z4238 u117 117),(R Z7690 u28 28),(R Z4238 u117 117),(R Z4238 u117 117)⟩⟩⟩,⟨⟨⟨Z162,Z4730,Z162,Z162⟩,⟨Z1177,Z5606,Z1177,Z1177⟩,⟨Z2083,(R Z6256 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3198 126),Z7002,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4885 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1578,Z5712,Z1578,Z1578⟩,⟨(R u62 Z2354 62),(R Z6434 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3415,(R (R Z7244 u75 75) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z632 78),(R Z5178 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1757,Z5846,Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6630,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3818,(R (R Z7522 u18 18) u28 28),Z3818,Z3818⟩⟩,⟨⟨Z942,Z5312,Z942,Z942⟩,⟨Z1930,Z6074,Z1930,Z1930⟩,⟨(R u120 Z2859 120),(R Z6798 u18 18),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z4422,(R Z7749 u28 28),Z4422,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4510,(R Z7814 u108 108),(R u65 Z19 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5457,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),Z6124,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),(R Z6841 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z247,Z4801,Z247,Z247⟩,⟨(R Z1229 u84 84),Z5645,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2171,(R Z6324 u80 80),Z2171,Z2171⟩,⟨Z3258,Z7096,Z3258,Z3258⟩⟩,⟨⟨(R u65 Z430 65),(R Z5090 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1637,(R Z5749 u117 117),Z1637,Z1637⟩,⟨(R Z2423 u43 43),Z6500,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3500,(R Z7359 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),Z5245,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,Z5966,Z1814,Z1814⟩,⟨(R u116 Z2645 116),Z6708,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z4022,(R Z7584 u108 108),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z35,Z4624,Z35,Z35⟩,⟨Z1116,(R Z5484 u117 117),Z1116,Z1116⟩,⟨(R u71 Z2021 71),(R Z6172 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z6870 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),Z4837,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1390 u75 75),Z5667,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2254,(R Z6366 u18 18),Z2254,Z2254⟩,⟨Z3319,(R Z7141 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z5134 u84 84) u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1689 65),Z5778,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,(R Z6544 u28 28),Z2441,Z2441⟩,⟨Z3633,(R Z7427 u80 80),Z3633,Z3633⟩⟩,⟨⟨Z783,Z5267,Z783,Z783⟩,⟨Z1848,Z5998,Z1848,Z1848⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6744 u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨(R Z4171 u84 84),(R Z7619 u108 108),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R Z5505 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2062 120),(R Z6216 u75 75),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6932 u18 18) u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4860,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61) u157 157),(R Z5694 u117 117),(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61) u157 157),(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61) u157 157)⟩,⟨(R (R Z2318 u61 61) u173 173),Z6408,(R (R Z2318 u61 61) u173 173),(R (R Z2318 u61 61) u173 173)⟩,⟨Z3375,(R (R Z7195 u75 75) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z5156 u84 84),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1734,(R Z5828 u117 117),Z1734,Z1734⟩,⟨(R Z2501 u108 108),Z6592,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3691,(R Z7493 u18 18),Z3691,Z3691⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5294 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1898,(R Z6042 u80 80),Z1898,Z1898⟩,⟨Z2825,(R (R Z6783 u28 28) u80 80),Z2825,Z2825⟩,⟨Z4319,Z7713,Z4319,Z4319⟩⟩⟩,⟨⟨⟨Z182,(R Z4761 u84 84),Z182,Z182⟩,⟨Z1187,Z5612,Z1187,Z1187⟩,⟨(R u121 Z2115 121),Z6272,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3203 126),(R Z7040 u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4890 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1588,Z5725,Z1588,Z1588⟩,⟨(R u62 Z2365 62),Z6452,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3425,(R Z7258 u75 75),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5183 u84 84) u117 117),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1761,(R Z5853 u117 117),Z1761,Z1761⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u58 58) u178 178),(R Z6638 u108 108),(R (R (R (R Z2582 u18 18) u52 52) u58 58) u178 178),(R (R (R (R Z2582 u18 18) u52 52) u58 58) u178 178)⟩,⟨Z3825,(R (R (R Z7527 u18 18) u28 28) u108 108),Z3825,Z3825⟩⟩,⟨⟨(R Z966 u84 84),Z5436,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1949 u166 166),Z6082,(R Z1949 u166 166),(R Z1949 u166 166)⟩,⟨(R Z2877 u117 117),(R Z6805 u18 18),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z4452,(R (R Z7759 u28 28) u108 108),Z4452,Z4452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4472,Z7771,(R u1 Z6 1)⟩,⟨(R (R (R (R Z992 u18 18) u28 28) u52 52) u148 148),Z5442,(R (R (R (R Z992 u18 18) u28 28) u52 52) u148 148),(R (R (R (R Z992 u18 18) u28 28) u52 52) u148 148)⟩,⟨Z1957,Z6098,Z1957,Z1957⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6811,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4767 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1203,Z5627,Z1203,Z1203⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6294 u18 18) u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3211,(R (R Z7049 u75 75) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z367 71),Z4897,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1601 u93 93),Z5732,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2386 126),Z6464,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R (R Z7268 u75 75) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5210,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1771,Z5862,Z1771,Z1771⟩,⟨(R u116 Z2590 116),Z6656,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3947,(R Z7541 u18 18),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4540 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1080,Z5463,Z1080,Z1080⟩,⟨(R u7 Z1993 7),Z6136,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z6853,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z273 u14 14),Z4807,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1358,Z5653,Z1358,Z1358⟩,⟨Z2187,(R (R Z6336 u80 80) u108 108),Z2187,Z2187⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7103 u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z5098 u84 84) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1654,(R Z5764 u117 117),Z1654,Z1654⟩,⟨Z2429,Z6512,Z2429,Z2429⟩,⟨Z3519,(R (R (R Z7401 u18 18) u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),Z5251,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R Z5976 u18 18),Z1823,Z1823⟩,⟨Z2665,Z6725,Z2665,Z2665⟩,⟨Z4046,(R Z7592 u28 28),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1127 u118 118),(R Z5490 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2035,(R Z6188 u75 75),Z2035,Z2035⟩,⟨(R u57 Z3031 57),Z6882,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4844,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1427,Z5681,Z1427,Z1427⟩,⟨Z2259,(R Z6376 u18 18),Z2259,Z2259⟩,⟨Z3324,Z7151,Z3324,Z3324⟩⟩,⟨⟨Z548,(R Z5141 u84 84),Z548,Z548⟩,⟨(R u65 Z1700 65),(R Z5785 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,(R (R Z6554 u28 28) u108 108),Z2454,Z2454⟩,⟨Z3644,(R (R Z7446 u28 28) u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),(R Z5273 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,Z6008,Z1857,Z1857⟩,⟨Z2738,(R (R Z6754 u28 28) u75 75),Z2738,Z2738⟩,⟨Z4206,(R (R Z7648 u28 28) u108 108),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4702,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),Z5592,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,(R Z6236 u80 80),Z2071,Z2071⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z6955 u18 18) u108 108),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z333 71),Z4867,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1553,Z5701,Z1553,Z1553⟩,⟨Z2336,Z6420,Z2336,Z2336⟩,⟨Z3384,(R (R (R Z7211 u18 18) u75 75) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5170 u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1746,Z5837,Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z6608,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3727,(R Z7506 u18 18),Z3727,Z3727⟩⟩,⟨⟨Z917,Z5301,Z917,Z917⟩,⟨(R Z1920 u117 117),Z6052,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2842,(R Z6788 u80 80),Z2842,Z2842⟩,⟨Z4342,(R (R Z7737 u28 28) u108 108),Z4342,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4486,(R Z7787 u108 108),(R u1 Z12 1)⟩,⟨Z1024,Z5448,Z1024,Z1024⟩,⟨(R Z1971 u118 118),Z6108,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6815,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4776,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1210,(R Z5634 u117 117),Z1210,Z1210⟩,⟨Z2141,(R Z6308 u80 80),Z2141,Z2141⟩,⟨Z3231,(R Z7075 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),(R Z5061 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1605 u93 93),Z5738,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6476,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3469,(R Z7278 u75 75),Z3469,Z3469⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z5235,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R Z1791 u43 43),(R Z5871 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2625,Z6672,Z2625,Z2625⟩,⟨Z3984,(R (R Z7557 u18 18) u108 108),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4562,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u150 150),Z5468,(R (R (R Z1101 u18 18) u30 30) u150 150),(R (R (R Z1101 u18 18) u30 30) u150 150)⟩,⟨(R u71 Z2007 71),Z6150,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),(R Z6859 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z289,Z4828,Z289,Z289⟩,⟨(R (R (R Z1364 u25 25) u28 28) u155 155),Z5658,(R (R (R Z1364 u25 25) u28 28) u155 155),(R (R (R Z1364 u25 25) u28 28) u155 155)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6352 u18 18),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3302 126),Z7120,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z5123 u84 84) u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1658 u80 80),Z5769,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u107 Z2433 107),(R Z6520 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3547,(R (R (R Z7407 u18 18) u80 80) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z764,Z5256,Z764,Z764⟩,⟨Z1831,Z5984,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6733 u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨(R Z4142 u84 84),Z7598,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4650,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),(R Z5495 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),(R Z6200 u75 75),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6895,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4849,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5686,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2264 u43 43),(R Z6384 u18 18),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3352,Z7162,Z3352,Z3352⟩⟩,⟨⟨Z555,(R Z5147 u84 84),Z555,Z555⟩,⟨Z1706,(R Z5819 u117 117),Z1706,Z1706⟩,⟨Z2463,(R Z6568 u28 28),Z2463,Z2463⟩,⟨Z3651,(R Z7463 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z853 65),Z5286,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z6016 u108 108),Z1871,Z1871⟩,⟨(R (R Z2745 u61 61) u181 181),(R (R Z6760 u75 75) u108 108),(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩,⟨Z4228,Z7668,Z4228,Z4228⟩⟩⟩,⟨⟨⟨Z141,(R Z4716 u117 117),Z141,Z141⟩,⟨(R u71 Z1172 71),Z5598,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2075 120),Z6248,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 Z3191 62),(R Z6993 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4882,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1560,Z5709,Z1560,Z1560⟩,⟨Z2346,Z6428,Z2346,Z2346⟩,⟨Z3390,(R Z7231 u75 75),Z3390,Z3390⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z5174 u84 84) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1753,Z5842,Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z6620,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3754,(R Z7515 u18 18),Z3754,Z3754⟩⟩,⟨⟨Z938,Z5306,Z938,Z938⟩,⟨Z1924,(R Z6062 u28 28),Z1924,Z1924⟩,⟨(R Z2850 u56 56),(R Z6795 u18 18),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z4362,(R Z7742 u28 28),Z4362,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4498 u117 117),Z7802,(R u1 Z16 1)⟩,⟨Z1046,Z5453,Z1046,Z1046⟩,⟨(R Z1976 u118 118),(R Z6116 u18 18),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61) u185 185),(R Z6835 u108 108),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61) u185 185),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4780 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1223 120),Z5641,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6318 u80 80),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7090 u18 18),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5071 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5745,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2404,Z6490,Z2404,Z2404⟩,⟨Z3473,(R Z7322 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z713 7),Z5241,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1802 107),Z5960,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2637 u52 52) u179 179),Z6688,(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩,⟨Z4006,Z7572,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4584,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z5481,Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6160,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6865 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z296,Z4833,Z296,Z296⟩,⟨Z1374,Z5664,Z1374,Z1374⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z6360 u18 18),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨(R u126 Z3306 126),(R Z7128 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z5131 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u1 Z1672 1),Z5774,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2438 107),(R Z6536 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3611,(R Z7416 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R Z780 u14 14),Z5262,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1844 u52 52) u164 164),(R Z5992 u28 28),(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6739,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨(R Z4166 u84 84),(R Z7608 u108 108),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),Z5501,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R Z6208 u75 75),Z2058,Z2058⟩,⟨(R u121 Z3057 121),(R Z6910 u75 75),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4855 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5691,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2310,(R Z6398 u18 18),Z2310,Z2310⟩,⟨Z3359,(R (R Z7191 u75 75) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z564,(R Z5152 u84 84),Z564,Z564⟩,⟨Z1724,(R Z5824 u117 117),Z1724,Z1724⟩,⟨(R (R Z2480 u64 64) u176 176),Z6584,(R (R Z2480 u64 64) u176 176),(R (R Z2480 u64 64) u176 176)⟩,⟨Z3670,(R (R Z7475 u80 80) u108 108),Z3670,Z3670⟩⟩,⟨⟨Z897,Z5291,Z897,Z897⟩,⟨Z1894,Z6030,Z1894,Z1894⟩,⟨(R u62 Z2789 62),(R (R Z6779 u18 18) u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R Z4240 u117 117),(R (R Z7693 u28 28) u108 108),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨Z163,(R Z4751 u84 84),Z163,Z163⟩,⟨Z1182,Z5609,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6260,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3199 126),Z7017,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4887,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1584,(R Z5713 u117 117),Z1584,Z1584⟩,⟨(R u62 Z2356 62),(R Z6436 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3417,(R (R Z7248 u28 28) u75 75),Z3417,Z3417⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5179 u84 84) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1758,(R Z5848 u117 117),Z1758,Z1758⟩,⟨(R Z2556 u117 117),Z6632,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3821,(R (R Z7523 u18 18) u28 28),Z3821,Z3821⟩⟩,⟨⟨Z943,Z5432,Z943,Z943⟩,⟨Z1931,Z6076,Z1931,Z1931⟩,⟨(R u120 Z2860 120),(R Z6799 u18 18),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z4441,(R (R Z7750 u28 28) u108 108),Z4441,Z4441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4512,(R Z7823 u108 108),(R u65 Z20 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5458,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),Z6126,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),(R Z6843 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4802,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1276 121),Z5646,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,(R Z6328 u80 80),Z2180,Z2180⟩,⟨Z3259,(R Z7097 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z431 65),(R Z5092 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1639,Z5752,Z1639,Z1639⟩,⟨Z2425,Z6502,Z2425,Z2425⟩,⟨Z3501,(R Z7361 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),Z5246,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z5968,Z1818,Z1818⟩,⟨(R u116 Z2646 116),(R Z6716 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4028,(R Z7588 u28 28),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4628,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,Z5486,Z1119,Z1119⟩,⟨(R u71 Z2022 71),(R (R Z6176 u75 75) u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),Z6871,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4838,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1391 u75 75),(R Z5668 u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2255,(R Z6368 u18 18),Z2255,Z2255⟩,⟨Z3320,Z7145,Z3320,Z3320⟩⟩,⟨⟨(R Z518 u43 43),(R Z5136 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1692 65),(R Z5779 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2443,(R Z6546 u28 28),Z2443,Z2443⟩,⟨Z3635,(R Z7428 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z811,Z5269,Z811,Z811⟩,⟨(R u116 Z1850 116),Z6000,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2723,(R (R Z6749 u75 75) u80 80),Z2723,Z2723⟩,⟨(R Z4172 u84 84),(R Z7623 u108 108),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨Z88,Z4673,Z88,Z88⟩,⟨(R u7 Z1149 7),Z5508,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2064 120),(R (R Z6218 u75 75) u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3071,(R Z6939 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),Z4861,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61) u157 157),Z5696,(R (R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61) u157 157),(R (R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61) u157 157)⟩,⟨(R (R Z2319 u61 61) u173 173),(R Z6410 u28 28),(R (R Z2319 u61 61) u173 173),(R (R Z2319 u61 61) u173 173)⟩,⟨Z3376,(R (R (R Z7198 u75 75) u80 80) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R Z5165 u84 84),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1735,Z5830,Z1735,Z1735⟩,⟨(R (R Z2503 u80 80) u108 108),Z6600,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3692,(R Z7494 u18 18),Z3692,Z3692⟩⟩,⟨⟨(R Z913 u84 84),Z5296,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1899,(R Z6044 u80 80),Z1899,Z1899⟩,⟨Z2836,(R Z6784 u80 80),Z2836,Z2836⟩,⟨Z4322,(R Z7714 u108 108),Z4322,Z4322⟩⟩⟩,⟨⟨⟨Z185,(R Z4762 u84 84),Z185,Z185⟩,⟨Z1193,(R Z5613 u117 117),Z1193,Z1193⟩,⟨(R u121 Z2117 121),Z6276,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),(R Z7041 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4892,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1589,Z5726,Z1589,Z1589⟩,⟨(R u126 Z2377 126),(R Z6454 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R (R Z7261 u75 75) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z687 78),(R Z5185 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1762,Z5855,Z1762,Z1762⟩,⟨(R (R (R (R Z2584 u18 18) u52 52) u58 58) u178 178),Z6644,(R (R (R (R Z2584 u18 18) u52 52) u58 58) u178 178),(R (R (R (R Z2584 u18 18) u52 52) u58 58) u178 178)⟩,⟨Z3854,(R (R Z7528 u18 18) u28 28),Z3854,Z3854⟩⟩,⟨⟨(R Z967 u84 84),Z5437,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1950 u166 166),Z6084,(R Z1950 u166 166),(R Z1950 u166 166)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6807,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨(R Z4453 u117 117),(R Z7762 u28 28),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40455 ok40455)
