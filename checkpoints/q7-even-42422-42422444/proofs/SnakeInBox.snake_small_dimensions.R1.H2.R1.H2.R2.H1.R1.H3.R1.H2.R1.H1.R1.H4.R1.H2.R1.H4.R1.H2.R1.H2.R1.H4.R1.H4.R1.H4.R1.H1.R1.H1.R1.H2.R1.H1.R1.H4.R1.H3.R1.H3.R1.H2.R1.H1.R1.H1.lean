import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s40119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293473) (lf 7305793443383040573466) (lf 57349)) (node (lf 6644129827) (lf 1117018059967332363) (lf 6644129827) (lf 6644129827)) (node (lf 127008023109831) (lf 7822284280641524072506) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789603) (lf 720657306387382280) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155085) (lf 3260753) (lf 1071957877390688292) (lf 1155085)) (node (lf 129204227498147) (lf 8412670146501176623132) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 8486529200181396406336) (lf 5436465223) (lf 5436465223)) (node (lf 57731139051561) (lf 101166881308680) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117108525670547) (lf 3441021) (lf 891813893100847152) (lf 117108525670547)) (node (lf 1466419) (lf 123159530078248) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1035951074228093018) (lf 52232641372183) (lf 52232641372183)) (node (lf 974899) (lf 7969732107153134878732) (lf 974899) (lf 974899))) (node (node (lf 51129505521691) (lf 125351036895239) (lf 51129505521691) (lf 51129505521691)) (node (lf 141300197695665) (lf 8043744281021662281772) (lf 141300197695665) (lf 141300197695665)) (node (lf 121510733373595) (lf 138001058627616) (lf 121510733373595) (lf 121510733373595)) (node (lf 25636487262) (lf 7969885233938512265236) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 1204359) (lf 3260715) (lf 828753601639006240) (lf 1204359)) (node (lf 10773348921001831055364) (lf 1116978477548240924) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729259986953) (lf 1008922877246472250) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678076773038304034852) (lf 101165136265224) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 385031) (lf 3539291) (lf 7453250308979743342630) (lf 385031)) (node (lf 59926403964965) (lf 9150611967044938924060) (lf 59926403964965) (lf 59926403964965)) (node (lf 184723389923400) (lf 9150548940839411433544) (lf 184723389923400) (lf 184723389923400)) (node (lf 61030211084363) (lf 909834881834975240) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10256632915856606773254) (lf 126452897726475) (lf 8560199074089963962416) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 125359358771240) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 137998641561608) (lf 135804653068487) (lf 135804653068487)) (node (lf 991349) (lf 8560081960708442816524) (lf 991349) (lf 991349))) (node (node (lf 121506840682637) (lf 1026926274868150283) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 9150620983040286703660) (lf 15235342531) (lf 15235342531)) (node (lf 14832853149) (lf 1130512369261789222) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 7453205264187376533526) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 7305793446681575456800) (lf 2483134469)) (node (lf 56628540203047) (lf 981870486713974812) (lf 56628540203047) (lf 56628540203047)) (node (lf 118760746303684) (lf 9150620990736868098106) (lf 118760746303684) (lf 118760746303684)) (node (lf 108203214782563847118569510) (lf 792721498568917000) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1433759) (lf 3309929) (lf 7453367402570055188518) (lf 1433759)) (node (lf 96768634421388) (lf 117653515976744) (lf 96768634421388) (lf 96768634421388)) (node (lf 14430134467) (lf 1008923978502946900) (lf 14430134467) (lf 14430134467)) (node (lf 7315742821) (lf 1044953867785797640) (lf 7315742821) (lf 7315742821))) (node (node (lf 14564139157) (lf 116557292929064) (lf 972888582535184458) (lf 14564139157)) (node (lf 11584825526706189451290) (lf 1116987273641377836) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1549304248486510664) (lf 138001058463756) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16577781975) (lf 7305586274501646270484) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319071) (lf 123159530496084) (lf 1319071) (lf 1319071)) (node (lf 125908377182403) (lf 1116998268757737526) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025162959) (lf 1130525564072607792) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293453) (lf 891813891356016662) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368199) (lf 3195205) (lf 7969741127546529169444) (lf 1368199)) (node (lf 57727649128485) (lf 7896071240443822080028) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772377291) (lf 9150539929242110165056) (lf 15772377291) (lf 15772377291)) (node (lf 135805189808295) (lf 1044925280483049480) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403111059) (lf 3473779) (lf 7305703380186586021930) (lf 10403111059)) (node (lf 16040452263) (lf 954868679756480552) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 9150621005030519259220) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040911023) (lf 8559955859918876213260) (lf 16040911023) (lf 16040911023))) (node (node (lf 87421711769747) (lf 954857684640038923) (lf 972885277557784644) (lf 87421711769747)) (node (lf 12886425774) (lf 8486367059599694495788) (lf 12886425774) (lf 12886425774)) (node (lf 16711950553) (lf 1130525562327777302) (lf 16711950553) (lf 16711950553)) (node (lf 1153058409375531192) (lf 747678907372978196) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12953329823) (lf 1026940568519524363) (lf 12953329823) (lf 12953329823)) (node (lf 56630151028807) (lf 1035945568885194806) (lf 56630151028807) (lf 56630151028807)) (node (lf 1153045214564942040) (lf 675616911396012040) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293463) (lf 7305631313796454940698) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548869) (lf 3162407) (lf 891797393983979546) (lf 548869)) (node (lf 15235063971) (lf 1117021358502264843) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489772093574) (lf 8412580091001303466042) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15772442819) (lf 882786895388639240) (lf 15772442819) (lf 15772442819))) (node (node (lf 1206988891270258698) (lf 3424597) (lf 7969885242734605287460) (lf 1206988891270258698)) (node (lf 129205167022243) (lf 8486466129995403804700) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 9150620994035402981440) (lf 6375989323) (lf 6375989323)) (node (lf 15638257893) (lf 96762392346632) (lf 15638257893) (lf 15638257893))) (node (node (lf 14295474325) (lf 3359103) (lf 1044936280431722544) (lf 14295474325)) (node (lf 1532083) (lf 1117009263874179112) (lf 1532083) (lf 1532083)) (node (lf 103367511405016791359471638) (lf 8634103167064992415834) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13651122103079349665842) (lf 7453232280287582666764) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 85837127537679366701088780) (lf 954865381221548043) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4765294659) (lf 1008926174841880620) (lf 4765294659) (lf 4765294659)) (node (lf 9224371956933029675210) (lf 1130534359092019232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105569) (lf 7969903248337021779988) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1335435) (lf 3391789) (lf 8560036935707285307424) (lf 1335435)) (node (lf 11611185285) (lf 7379472334386467536924) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 8486466146488078221370) (lf 48933166948361) (lf 48933166948361)) (node (lf 127558718603460) (lf 82468740972552) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 9961593105864873558022) (lf 3318163) (lf 792724799251415078) (lf 9961593105864873558022)) (node (lf 90671650296583557193433100) (lf 837764092583575592) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839167571) (lf 8634058121173113978952) (lf 5839167571) (lf 5839167571)) (node (lf 13355938164705535475786) (lf 909835981346619400) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 14429642899) (lf 981870489734168604) (lf 891820490707484740) (lf 14429642899)) (node (lf 1396180759362289686) (lf 1035953265466703912) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9076798002144061571270) (lf 137999849668616) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 991351) (lf 7453367388276404027404) (lf 991351) (lf 991351))) (node (node (lf 990879889489084556) (lf 954873081225707592) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 954865381221548086) (lf 1613893) (lf 1613893)) (node (lf 1810645) (lf 1130525563401519142) (lf 1810645) (lf 1810645)) (node (lf 3547567) (lf 738672807629848598) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 7969885240535582031904) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 7084387479601361141788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557845983428) (lf 8043681241621995257920) (lf 127557845983428) (lf 127557845983428)) (node (lf 135805726957799) (lf 909815090625380360) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10805715085) (lf 3457387) (lf 7969885243834116915238) (lf 10805715085)) (node (lf 7449485359) (lf 126450682740776) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 9150548947436481200212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1957999) (lf 5903624713299868942348) (lf 1957999) (lf 1957999))) (node (node (lf 118759605059732) (lf 15033491496) (lf 118759604551760) (lf 118759605059732)) (node (lf 12550758555) (lf 8043618180232095678508) (lf 12550758555) (lf 12550758555)) (node (lf 123709622509769) (lf 1130514567077117972) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693419988264583272) (lf 693635711844433940) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14966579355) (lf 1117009263874179083) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 123158724673590) (lf 125908377215173) (lf 125908377215173)) (node (lf 8265145767599913156766) (lf 138003608961118) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244303) (lf 999900282413105174) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152082650513412) (lf 3227975) (lf 7453250307880231714852) (lf 9740205152082650513412)) (node (lf 10920940888539839889416) (lf 8486367050803601473564) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8634058124478159274122) (lf 8486466149786613104704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9076843046387410583718) (lf 882796790993436680) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161240211) (lf 3375481) (lf 101166478917674) (lf 14161240211)) (node (lf 35737416605737) (lf 1026926274868150312) (lf 35737416605737) (lf 35737416605737)) (node (lf 990909030104334484) (lf 8486484176279750525014) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16040927409) (lf 7453160222693544607756) (lf 16040927409) (lf 16040927409))) (node (node (lf 102815008776339) (lf 123156845395979) (lf 972886377069412422) (lf 102815008776339)) (node (lf 12483674270) (lf 7896107278036934131756) (lf 12483674270) (lf 12483674270)) (node (lf 52233044189259) (lf 1130493676758532122) (lf 52233044189259) (lf 52233044189259)) (node (lf 958573) (lf 7453277320681902964756) (lf 958573) (lf 958573))) (node (node (lf 12953329821) (lf 125359358771207) (lf 12953329821) (lf 12953329821)) (node (lf 56630687948871) (lf 1035947767908483126) (lf 56630687948871) (lf 56630687948871)) (node (lf 1153045214564909216) (lf 747674506507681800) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244315) (lf 7305649328194964455450) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 8191264180520473935898) (lf 286739)) (node (lf 12013887651) (lf 864776894657396764) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 7822320309438543102010) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731139264581) (lf 972858889278226440) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 11611021453) (lf 3424599) (lf 7969903257133114802212) (lf 11611021453)) (node (lf 8633913990596238000266) (lf 8634058096983858167836) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449862223) (lf 8412670170690432434248) (lf 7449862223) (lf 7449862223)) (node (lf 15638257865) (lf 108863999754248) (lf 15638257865) (lf 15638257865))) (node (node (lf 10537312389) (lf 3473791) (lf 882802289357127728) (lf 10537312389)) (node (lf 12550824083) (lf 1035945568885194792) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1035953273654001764) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 7305676342096147333132) (lf 2023603) (lf 2023603))) (node (node (lf 85837127663781805736230924) (lf 1026922976333217803) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6644359235) (lf 9150566939844758159404) (lf 6644359235) (lf 6644359235)) (node (lf 9224371956382669815962) (lf 1130511269615927332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 972858889278717972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 3522861) (lf 7453277327278972731424) (lf 1597603)) (node (lf 1026915284114751620) (lf 1008900885000323100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 8486484160886587736122) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 747682203089190920) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 3391845) (lf 891813892429758502) (lf 1433745)) (node (lf 97318390292645) (lf 963864884028997672) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 1053965471529648200) (lf 6107619411) (lf 6107619411)) (node (lf 13355938164155175485482) (lf 1044943972181000200) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10805764245) (lf 1035913683047514123) (lf 1044942878038360132) (lf 10805764245)) (node (lf 16711688377) (lf 1117021358502264872) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061472918) (lf 16845832200) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974951) (lf 7969885229540465754124) (lf 974951) (lf 974951))) (node (node (lf 2214846491) (lf 123158725189704) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021381) (lf 1116994970222805046) (lf 55531042021381) (lf 55531042021381)) (node (lf 52232909938767) (lf 1130511270018580522) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227913) (lf 747680006884605974) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 8560199065293870940192) (lf 13221666949)) (node (lf 126455515504774) (lf 8043618171436002656284) (lf 126455515504774) (lf 126455515504774)) (node (lf 12175328513094792527882) (lf 8633977051981774651456) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 135805324288167) (lf 1071944679626637320) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1204243) (lf 3244399) (lf 8191264187117543702566) (lf 1204243)) (node (lf 11879702699) (lf 900822184887795752) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 8634058127770183745620) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449960495) (lf 6493920523659648335884) (lf 7449960495) (lf 7449960495))) (node (node (lf 32437539397651) (lf 126450682626059) (lf 999917876880851032) (lf 32437539397651)) (node (lf 4094124077) (lf 8633913990591875072044) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 1130494776001740822) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456473) (lf 7969714097152671875092) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1318945) (lf 123159664746582) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 1117002666804314166) (lf 15369543813) (lf 15369543813)) (node (lf 1004422578034032798) (lf 1130534361642156102) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178773) (lf 7453376400973216923670) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106507) (lf 3490121) (lf 7453277329477995986980) (lf 106507)) (node (lf 90067113590792198824411146) (lf 7896107269240841109532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832672909) (lf 8412697187890150195264) (lf 14832672909) (lf 14832672909)) (node (lf 66527500755045) (lf 972868784883023880) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46731190509573) (lf 3473785) (lf 891806190077001770) (lf 46731190509573)) (node (lf 1369129474381430824) (lf 954873077803057192) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 48934106587159) (lf 1053965472469172310) (lf 48934106587159) (lf 48934106587159)) (node (lf 140753462165680) (lf 7969687071156861091852) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 6862900449933387776138) (lf 1116987273641295879) (lf 8560289158177139441734) (lf 6862900449933387776138)) (node (lf 175926222913568) (lf 8633977040986658373676) (lf 175926222913568) (lf 175926222913568)) (node (lf 12765570287955625000986) (lf 138001058578458) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1711431637323710524) (lf 909828289731313684) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 12953329809) (lf 126458870685798) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 126458870415414) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181475939) (lf 891789696731021320) (lf 7181475939) (lf 7181475939)) (node (lf 3391773) (lf 7453232287984164061210) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3522857) (lf 7305649331493499338784) (lf 1106053)) (node (lf 55528088969251) (lf 981870486713860124) (lf 55528088969251) (lf 55528088969251)) (node (lf 57729796874311) (lf 8412616119798322495546) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678076773038304280644) (lf 720658405899026440) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 6346382602072256233604) (lf 3359067) (lf 1044925280483409956) (lf 6346382602072256233604)) (node (lf 33538393350187) (lf 1053965468576858140) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972615) (lf 1008923977697640520) (lf 14966972615) (lf 14966972615)) (node (lf 136904835899593) (lf 122058139484168) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1237015) (lf 9060024331) (lf 8560181059691454447664) (lf 1237015)) (node (lf 12349489316) (lf 1026940568519524392) (lf 12349489316) (lf 12349489316)) (node (lf 119311441649815) (lf 1117021365481701482) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 7305703363693911605260) (lf 1859795) (lf 1859795))) (node (node (lf 86322065875085) (lf 954868683447631936) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 1117015864433901612) (lf 14161584323) (lf 14161584323)) (node (lf 6241820701) (lf 1130531060825522212) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 7305604289999667413014) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3260721) (lf 909828290536620064) (lf 1409359877)) (node (lf 56628003282983) (lf 9150359765465805717532) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147973) (lf 1035951072080609338) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273252903) (lf 909811792090447880) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695883) (lf 3539301) (lf 999900283486847014) (lf 1695883)) (node (lf 792728653582860428) (lf 1116987273641295912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 9150611991234194735176) (lf 14698586323) (lf 14698586323)) (node (lf 1126030764498763946) (lf 118753162035208) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 14563942551) (lf 94560953106443) (lf 999907981276201030) (lf 14563942551)) (node (lf 32439015923739) (lf 954857684640120876) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882133) (lf 138003608223752) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 8560199054298754662412) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375596059) (lf 1035937872303685643) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 981890277923356726) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376054815) (lf 1130531061228175402) (lf 6376054815) (lf 6376054815)) (node (lf 3178765) (lf 765694405394120726) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188423) (lf 3440961) (lf 828753601907441700) (lf 188423)) (node (lf 26940786663433) (lf 8633913981795782049820) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698537163) (lf 1008922877649125440) (lf 14698537163) (lf 14698537163)) (node (lf 127008828350631) (lf 891802890870751240) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10134659219) (lf 3482023) (lf 999890383050244134) (lf 10134659219)) (node (lf 11745452199) (lf 1026922976333217832) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 1053965472334954580) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040943847) (lf 7453151215494289850380) (lf 16040943847) (lf 16040943847))) (node (node (lf 50031738707987) (lf 864785695783780396) (lf 891820483728162884) (lf 50031738707987)) (node (lf 4094009373) (lf 7896071249239915102252) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 1130511268676403222) (lf 14564368585) (lf 14564368585)) (node (lf 1153058410315186392) (lf 6494001592850987663380) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1297071879269629980) (lf 1117010363385823243) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 43435608825923) (lf 1117009263874179126) (lf 43435608825923) (lf 43435608825923)) (node (lf 123710025179297) (lf 138004279394384) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162391) (lf 909809593470238742) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155211) (lf 3342667) (lf 891813892295540772) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 8486403079600620503068) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120959836651660) (lf 1026943873228505152) (lf 120959836651660) (lf 120959836651660)) (node (lf 66527500754985) (lf 882798990016725000) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10537312403) (lf 3219847) (lf 7969903260431649685546) (lf 10537312403)) (node (lf 12953460909) (lf 1035937872303685672) (lf 12953460909) (lf 12953460909)) (node (lf 48934106488855) (lf 9150611998930776129622) (lf 48934106488855) (lf 48934106488855)) (node (lf 958563) (lf 7969714092754625363980) (lf 958563) (lf 958563))) (node (node (lf 8043618172539877081226) (lf 117656804573238) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953460897) (lf 8412670155297269645356) (lf 12953460897) (lf 12953460897)) (node (lf 122610379350219) (lf 1130534358689366042) (lf 122610379350219) (lf 122610379350219)) (node (lf 17181917404) (lf 7453367392674450538516) (lf 17181917404) (lf 17181917404))) (node (node (lf 1335331) (lf 128657893974122) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 1117018059967332406) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181459523) (lf 1044912086343319560) (lf 7181459523) (lf 7181459523)) (node (lf 3178785) (lf 891813891624452122) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 90117) (lf 3326241) (lf 7453367395972985421850) (lf 90117)) (node (lf 11208532131) (lf 1053968763756265483) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 7896071256936496496698) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772475619) (lf 747678904554258440) (lf 15772475619) (lf 15772475619))) (node (node (lf 9887652997285959254020) (lf 3342673) (lf 7453367401470543560740) (lf 9887652997285959254020)) (node (lf 129205167038635) (lf 9150539909450900865052) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 8634103152771341254720) (lf 6376005711) (lf 6376005711)) (node (lf 66527500509225) (lf 882802288551657480) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295408787) (lf 3473789) (lf 909828291610361904) (lf 14295408787)) (node (lf 3959873587) (lf 1026937269984591912) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907479) (lf 1053965472737607770) (lf 65427317907479) (lf 65427317907479)) (node (lf 811091) (lf 6494001588452941152268) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 125351036895243) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695649) (lf 1008923975818592300) (lf 141300197695649) (lf 141300197695649)) (node (lf 122610245066955) (lf 1130512368859136032) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105593) (lf 8560181044298291658772) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1335431) (lf 3309867) (lf 7305658338692754096160) (lf 1335431)) (node (lf 11611185315) (lf 774704901438930972) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852101) (lf 8486457139288823463994) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108474425541) (lf 882787994900283400) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 385055) (lf 3162463) (lf 828759099599880230) (lf 385055)) (node (lf 59926403964941) (lf 9150620974244193681436) (lf 59926403964941) (lf 59926403964941)) (node (lf 22549241934) (lf 1008926176720928840) (lf 22549241934) (lf 22549241934)) (node (lf 61030211084331) (lf 107757508788232) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 10256777031044682629126) (lf 864776894657298443) (lf 8781560002974881234992) (lf 10256777031044682629126)) (node (lf 65424633159703) (lf 126458870415400) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 137998775795720) (lf 122609976533143) (lf 122609976533143)) (node (lf 958565) (lf 909828289194442764) (lf 958565) (lf 958565))) (node (node (lf 121506572181645) (lf 1026926277485690944) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 9150638997438796218412) (lf 14161633475) (lf 14161633475)) (node (lf 15101305045) (lf 909818392046288934) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 720658409120333846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3473719) (lf 882793493264105504) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 123155771736092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127556839325892) (lf 9150639005135377612858) (lf 127556839325892) (lf 127556839325892)) (node (lf 131407277777123) (lf 101165807435784) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695903) (lf 3359083) (lf 882796791798988838) (lf 1695903)) (node (lf 1433647) (lf 119852807667752) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 8412679184486756958292) (lf 14430134419) (lf 14430134419)) (node (lf 7315742765) (lf 1044957166320730120) (lf 7315742765) (lf 7315742765))) (node (node (lf 14564139169) (lf 116553870016523) (lf 999910180299456586) (lf 14564139169)) (node (lf 1414162721943142426) (lf 7084387488397454164012) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709622509781) (lf 891789699885613068) (lf 123709622509781) (lf 123709622509781)) (node (lf 136356019618006) (lf 7453160227091591118868) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 14966595743) (lf 123159530528852) (lf 14966595743) (lf 14966595743)) (node (lf 14295834821) (lf 954873077803057206) (lf 14295834821) (lf 14295834821)) (node (lf 122610245099727) (lf 1130534360165761072) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326221) (lf 909828289865531414) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3227973) (lf 8560036937906308562980) (lf 1630343)) (node (lf 57727112224777) (lf 8043645193033766928412) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206509461699) (lf 8043744292016778559552) (lf 129206509461699) (lf 129206509461699)) (node (lf 9076870068535266394310) (lf 765703198936973320) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013723795) (lf 3506547) (lf 7453277332776530870314) (lf 12013723795)) (node (lf 1958063) (lf 963875879145439272) (lf 1958063) (lf 1958063)) (node (lf 121510330671253) (lf 9150639019429028773972) (lf 121510330671253) (lf 121510330671253)) (node (lf 131407411994831) (lf 8781316788803793485836) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 102814874558611) (lf 981879282806915083) (lf 1044942872669454404) (lf 102814874558611)) (node (lf 12886425758) (lf 8633941012189639344172) (lf 12886425758) (lf 12886425758)) (node (lf 16711885001) (lf 1130531059885998102) (lf 16711885001) (lf 16711885001)) (node (lf 2056427) (lf 8560036929110215540756) (lf 2056427) (lf 2056427))) (node (node (lf 15100813471) (lf 1035947767908483083) (lf 15100813471) (lf 15100813471)) (node (lf 56630687899719) (lf 1117010363385823286) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013431976714764448) (lf 693631310173929480) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326231) (lf 7453205266386399789082) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 8560181047596826542106) (lf 155659)) (node (lf 11476983971) (lf 774704900767809564) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 8486367067296275890234) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442787) (lf 891794094777597960) (lf 15772442787) (lf 15772442787))) (node (node (lf 9731940485) (lf 3490133) (lf 8560181053094384680996) (lf 9731940485)) (node (lf 6862972516324592599178) (lf 1008926173768138780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 9150639008433912496192) (lf 7449731147) (lf 7449731147)) (node (lf 136904835916005) (lf 972874282441244680) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1220741) (lf 3383707) (lf 1071957878195994672) (lf 1220741)) (node (lf 1466531) (lf 981902372551442472) (lf 1466531) (lf 1466531)) (node (lf 122610110882003) (lf 9150612001129799385178) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056439) (lf 747674509326467084) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280084) (lf 123157785034759) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033730115) (lf 8412697176895033917484) (lf 5033730115) (lf 5033730115)) (node (lf 9224371956933029675162) (lf 1130496975964553252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105537) (lf 8191264177221939052564) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597579) (lf 3440941) (lf 7305676353091263610912) (lf 1597579)) (node (lf 15369347237) (lf 7822194192156302082076) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 9150548933142830039098) (lf 57729259970569) (lf 57729259970569)) (node (lf 127558718603428) (lf 972859988789870600) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1187979) (lf 3342687) (lf 7969786164642314584102) (lf 1187979)) (node (lf 90673421238059478307651620) (lf 864785690750451752) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107603027) (lf 9150566955237920948296) (lf 6107603027) (lf 6107603027)) (node (lf 13355938164705535475754) (lf 108857020432392) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 14429708439) (lf 123155772399644) (lf 909834889216999492) (lf 14429708439)) (node (lf 11437512780695877238806) (lf 1053967664244621352) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8191327264458147414166) (lf 138000118136840) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 882782498147827724) (lf 8121147495) (lf 8121147495))) (node (node (lf 990878240020267148) (lf 963880280480464968) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734143692867) (lf 981886979388424246) (lf 46734143692867) (lf 46734143692867)) (node (lf 14832803997) (lf 1044926380867649574) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 828753600967917590) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3440955) (lf 8560181050895361425440) (lf 11074117765)) (node (lf 95668720124038) (lf 7379535384781250838556) (lf 95668720124038) (lf 95668720124038)) (node (lf 1663051) (lf 1008916280579260480) (lf 1663051) (lf 1663051)) (node (lf 131407277777095) (lf 87966299193352) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456909) (lf 3506539) (lf 8560181054193896308774) (lf 11879456909)) (node (lf 3154468903) (lf 128649974431784) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 1008926177526235220) (lf 1744981) (lf 1744981)) (node (lf 7449960551) (lf 6051198665889813790732) (lf 7449960551) (lf 7449960551))) (node (node (lf 118759605141654) (lf 15032713227) (lf 122058139484240) (lf 118759605141654)) (node (lf 102816351084699) (lf 1008908582655574060) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904298930391) (lf 1130525562193559572) (lf 136904298930391) (lf 136904298930391)) (node (lf 1693419988264583256) (lf 7969687075554907602964) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302679) (lf 981902375571374166) (lf 1302679) (lf 1302679)) (node (lf 125907571875973) (lf 1026930672914726966) (lf 125907571875973) (lf 125907571875973)) (node (lf 1008928926708973726) (lf 138004682702958) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260687) (lf 1044936278686892054) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740205152082650513412) (lf 3260743) (lf 7969759141945038684196) (lf 9740205152082650513412)) (node (lf 1400875) (lf 8633941003393546321948) (lf 1400875) (lf 1400875)) (node (lf 14832722117) (lf 8634040102376557953088) (lf 14832722117) (lf 14832722117)) (node (lf 9076870068535266164902) (lf 891803990382395400) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 999900283755282474) (lf 7748434236364146507923)) (node (lf 11215908654132681343016) (lf 1035933474257109032) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 990910679573102740) (lf 8634058128869695373398) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 17248936113) (lf 675616915288408076) (lf 17248936113) (lf 17248936113))) (node (node (lf 120407194820755) (lf 1026915279751708683) (lf 1044943972181082182) (lf 120407194820755)) (node (lf 1581121) (lf 1008916279237083180) (lf 1581121) (lf 1581121)) (node (lf 52232909905947) (lf 1130494776270176282) (lf 52232909905947) (lf 52232909905947)) (node (lf 893021) (lf 792714903646765076) (lf 893021) (lf 893021))) (node (node (lf 15100813469) (lf 125359359058020) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 1053962166686400566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214430691488) (lf 792710503452475400) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3277083) (lf 7453223280784909303834) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 8560199061995336056858) (lf 548883)) (node (lf 15235113123) (lf 900805692213231644) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 7896107285733515526202) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930162520133) (lf 999880487445102600) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 10537246853) (lf 3490135) (lf 8560199067492894195748) (lf 10537246853)) (node (lf 8633913991695749628042) (lf 9150566931048665137180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 8486457146985404858440) (lf 13893198023) (lf 13893198023)) (node (lf 136904835915977) (lf 111063023042568) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117108525670533) (lf 3506559) (lf 7453376415266868084784) (lf 117108525670533)) (node (lf 12416606373) (lf 1053959967663112232) (lf 12416606373) (lf 12416606373)) (node (lf 135804653084887) (lf 1053967672163516516) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 7453250294686092181516) (lf 2056419) (lf 2056419))) (node (node (lf 88521223397525) (lf 1035930175722176523) (lf 88521223397525) (lf 88521223397525)) (node (lf 97322144410151951708749891) (lf 1026943871886327852) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1810525) (lf 1130512369127571492) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 999880487445594132) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 792721500716531744) (lf 7158066364012550996100)) (node (lf 1368103) (lf 8412490002516081475612) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 8634058113476532584506) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273482311) (lf 101165404733448) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1695889) (lf 3424613) (lf 909828290939273254) (lf 1695889)) (node (lf 97318390292621) (lf 981879282806915112) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 1117015866312949832) (lf 5839151171) (lf 5839151171)) (node (lf 131407411962027) (lf 111056043720712) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12416376981) (lf 1116978477548142599) (lf 909835988728627270) (lf 12416376981)) (node (lf 2039993) (lf 837764092583657516) (lf 2039993) (lf 2039993)) (node (lf 9076798001593970114710) (lf 138001997414408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 8560181039900245147660) (lf 974935) (lf 974935))) (node (node (lf 2214846487) (lf 123158724673547) (lf 2214846487) (lf 2214846487)) (node (lf 11953868501719538221060) (lf 900825483422728246) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6376087639) (lf 1130512369530224682) (lf 6376087639) (lf 6376087639)) (node (lf 3260681) (lf 8560036930209727168534) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 8781559994178788212768) (lf 13221798021)) (node (lf 26940786663461) (lf 1008908581581832220) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175328519692063694858) (lf 9150485886046581620800) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 128108608413863) (lf 747687700647411720) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1543675923) (lf 3285391) (lf 8560199068592405823526) (lf 1543675923)) (node (lf 11879702695) (lf 954865381221548072) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 9150566961834990714964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449927759) (lf 828743704692031500) (lf 7449927759) (lf 7449927759))) (node (node (lf 50029725442067) (lf 136347495235595) (lf 1044953873154637912) (lf 50029725442067)) (node (lf 4094124061) (lf 9150422824656682041388) (lf 4094124061) (lf 4094124061)) (node (lf 123709622493385) (lf 1130496975025029142) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905775325369) (lf 7305649324896429572116) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 35736342749213) (lf 1035945571099918422) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377182341) (lf 981901273039798326) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025212121) (lf 1130525565817438282) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195157) (lf 891795194960723990) (lf 3195157) (lf 3195157)))) (node (node (node (lf 221195) (lf 3162443) (lf 792723699739787300) (lf 221195)) (node (lf 90068884478223274941366282) (lf 8043681221830785957916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14765605060) (lf 8486484164185122619456) (lf 14765605060) (lf 14765605060)) (node (lf 57731273498697) (lf 999890383049900040) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1243008891726479364) (lf 3506553) (lf 8560181056392919564330) (lf 1243008891726479364)) (node (lf 11879702701) (lf 963880277192015912) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 1117015867252473942) (lf 52232775721031) (lf 52232775721031)) (node (lf 15973810352) (lf 7305631306099873546252) (lf 15973810352) (lf 15973810352))) (node (node (lf 8043492070650799079562) (lf 1116987273641295883) (lf 999910174259544138) (lf 8043492070650799079562)) (node (lf 12953526449) (lf 9150485875051465343020) (lf 12953526449) (lf 12953526449)) (node (lf 12765570287955624935450) (lf 1130512368456482842) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2105595) (lf 101165002522644) (lf 2105595) (lf 2105595))) (node (node (lf 15100813457) (lf 126458870415371) (lf 15100813457) (lf 15100813457)) (node (lf 118210990497987) (lf 128657893703734) (lf 118210990497987) (lf 118210990497987)) (node (lf 7181492323) (lf 909804095508938760) (lf 7181492323) (lf 7181492323)) (node (lf 3440925) (lf 7453250302382673575962) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 7453223284083444187168) (lf 1204357)) (node (lf 55528357437477) (lf 123155771621404) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 8633977048683239768122) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076773038304280612) (lf 738672804676943880) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 253963) (lf 3391835) (lf 1071946878650286116) (lf 253963)) (node (lf 26941055131661) (lf 1117015863360159772) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 8412679177889687191624) (lf 16040714439) (lf 16040714439)) (node (lf 16712016073) (lf 127555697704968) (lf 16712016073) (lf 16712016073))) (node (node (lf 30238650327059) (lf 109960223064075) (lf 909823887121399856) (lf 30238650327059)) (node (lf 12349489300) (lf 1035947767908483112) (lf 12349489300) (lf 12349489300)) (node (lf 122609976631495) (lf 9150621013826612281444) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 7453277316283856453644) (lf 1859763) (lf 1859763))) (node (node (lf 121506572230805) (lf 981890281211904064) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 8486529189186280128556) (lf 15235326147) (lf 15235326147)) (node (lf 15101305051) (lf 1130534359360454692) (lf 15101305051) (lf 15101305051)) (node (lf 3285391) (lf 7453178242589612261398) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3309873) (lf 101165807829024) (lf 2483101701)) (node (lf 56628540153895) (lf 837755296490635292) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668906183) (lf 1053965470590124090) (lf 128107668906183) (lf 128107668906183)) (node (lf 61029808136231) (lf 84667764260872) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302663) (lf 3359079) (lf 1044936279760633894) (lf 1302663)) (node (lf 96768634470564) (lf 102258474139688) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916739) (lf 8634112164368642523208) (lf 14295916739) (lf 14295916739)) (node (lf 1126030764498567338) (lf 122052099571720) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 14564139159) (lf 3624206347) (lf 1044943977549987910) (lf 14564139159)) (node (lf 1414163272303001642) (lf 981879282806997036) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 66526426882121) (lf 1130484879725854732) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 8781559983183671934988) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375596055) (lf 1117002667811340360) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 123158187737142) (lf 125907571876035) (lf 125907571876035)) (node (lf 12913148743045081579550) (lf 1130534359763107882) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195149) (lf 7305703369191469744150) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3522881) (lf 7305658340891777351716) (lf 319495)) (node (lf 57727649128487) (lf 9150422815860589019164) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772278987) (lf 8412670166292385923136) (lf 15772278987) (lf 15772278987)) (node (lf 135805726941383) (lf 909817289648668680) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403094675) (lf 3359091) (lf 1044926379995037734) (lf 10403094675)) (node (lf 1433771) (lf 1053944574500093992) (lf 1433771) (lf 1433771)) (node (lf 102762974726248130400518164) (lf 1117015867118256212) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040943823) (lf 666609716033650700) (lf 16040943823) (lf 16040943823))) (node (node (lf 85231410240267290920763402) (lf 900814492534374444) (lf 7969885260326791331908) (lf 85231410240267290920763402)) (node (lf 12953542831) (lf 8043645201829859950636) (lf 12953542831) (lf 12953542831)) (node (lf 16711885013) (lf 1130512368188047382) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410315186360) (lf 828753600833699860) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 158333969637406) (lf 123159932780551) (lf 158333969637406) (lf 158333969637406)) (node (lf 47833655337027) (lf 981902372551442486) (lf 47833655337027) (lf 47833655337027)) (node (lf 141302345490593) (lf 1130531064717836382) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211543) (lf 972859988790345750) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1269899) (lf 3178833) (lf 909828290805055524) (lf 1269899)) (node (lf 102816082665643) (lf 8633977032190565351452) (lf 102816082665643) (lf 102816082665643)) (node (lf 14765555852) (lf 1035951072483262528) (lf 14765555852) (lf 14765555852)) (node (lf 57731273269289) (lf 891806189405683720) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1220755) (lf 3375485) (lf 8191264189316566958122) (lf 1220755)) (node (lf 11879686289) (lf 1053952271081603112) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470535) (lf 8634112172065223917654) (lf 52232641470535) (lf 52232641470535)) (node (lf 958515) (lf 828752500785184780) (lf 958515) (lf 958515))) (node (node (lf 1286173) (lf 15033491510) (lf 1286173) (lf 1286173)) (node (lf 17248559281) (lf 8486457131592242069548) (lf 17248559281) (lf 17248559281)) (node (lf 122610379350171) (lf 1130494776672829472) (lf 122610379350171) (lf 122610379350171)) (node (lf 210014640652382) (lf 882786896194338836) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2617548835) (lf 136354475335800) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 1117019159478976566) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504023779) (lf 1071933684510195720) (lf 15504023779) (lf 15504023779)) (node (lf 3211553) (lf 909828290133966874) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 882790194729222170) (lf 155653)) (node (lf 11476967587) (lf 1117019159478976523) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 8043645209526441345082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007363) (lf 792714901499052040) (lf 15504007363) (lf 15504007363))) (node (node (lf 1206980094170578948) (lf 3375445) (lf 7453376408669798318116) (lf 1206980094170578948)) (node (lf 102816082649251) (lf 1008923974744850460) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 9150611986836148224064) (lf 7449747535) (lf 7449747535)) (node (lf 13282128667113555558440) (lf 891809487940616200) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10537312389) (lf 3506557) (lf 101166881570864) (lf 10537312389)) (node (lf 3691405347) (lf 1035944469373550632) (lf 3691405347) (lf 3691405347)) (node (lf 65426780905495) (lf 1117015867520909402) (lf 65426780905495) (lf 65426780905495)) (node (lf 811059) (lf 828753600296828940) (lf 811059) (lf 811059))) (node (node (lf 18143888187405) (lf 126450682740747) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027619828400288) (lf 8486466138791496826924) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 122610245066907) (lf 1130514567882424352) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249018081) (lf 8781541973183208931348) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597575) (lf 3326251) (lf 7453232291282698944544) (lf 1597575)) (node (lf 125905692565667) (lf 6862963500321660567580) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 8634031091878768312378) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474425509) (lf 891795194289242120) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 647199) (lf 3244383) (lf 7305703377987562766374) (lf 647199)) (node (lf 26941055082509) (lf 9150638988642703196188) (lf 26941055082509) (lf 26941055082509)) (node (lf 184723389923400) (lf 8412697192288196706376) (lf 184723389923400) (lf 184723389923400)) (node (lf 59930565173291) (lf 972885277557686280) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 10256777044239291965446) (lf 954848891969896476) (lf 972874282441506864) (lf 10256777044239291965446)) (node (lf 1396146124410372118) (lf 128657893703720) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 135804653068439) (lf 137999044263944) (lf 135804653068439) (lf 135804653068439)) (node (lf 958549) (lf 101164465651724) (lf 958549) (lf 958549))) (node (node (lf 720662262378037388) (lf 1035933474257109003) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 864793387331960886) (lf 15235375299) (lf 15235375299)) (node (lf 1843421) (lf 1130514568285077542) (lf 1843421) (lf 1843421)) (node (lf 3449251) (lf 828752501456273430) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 7453376406470775062560) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1026906483658768412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044953874296258756) (lf 7822320312737077985344) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108608643271) (lf 882793492458504200) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695919) (lf 3391851) (lf 7453376409769309945894) (lf 1695919)) (node (lf 3288719403) (lf 15032827944) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 8486466160781729382484) (lf 14698569923) (lf 14698569923)) (node (lf 7315693613) (lf 5534689831825006821388) (lf 7315693613) (lf 7315693613))) (node (node (lf 101165808402580) (lf 117656804573224) (lf 1044946176573243466) (lf 101165808402580)) (node (lf 12550824107) (lf 7379535393577343860780) (lf 12550824107) (lf 12550824107)) (node (lf 136903762043093) (lf 1130514566540247052) (lf 136903762043093) (lf 136903762043093)) (node (lf 2039929) (lf 675621313334919188) (lf 2039929) (lf 2039929))) (node (node (lf 10671579287) (lf 1026937269984591883) (lf 10671579287) (lf 10671579287)) (node (lf 15369576645) (lf 963880277192015926) (lf 15369576645) (lf 15369576645)) (node (lf 122610245099679) (lf 138001998348358) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162383) (lf 101165136740374) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188972292462395396) (lf 3162439) (lf 828755800930730020) (lf 1188972292462395396)) (node (lf 57727649128457) (lf 1008911880116764700) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314800843) (lf 1008923977160769600) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266394278) (lf 792724797103849480) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 3539315) (lf 7969786166841337839658) (lf 14161207443)) (node (lf 1450033) (lf 981890277923356712) (lf 1450033) (lf 1450033)) (node (lf 990910679573217476) (lf 1008926177660452950) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1076488969238724782) (lf 828744804203675660) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 120407060603027) (lf 123156845395975) (lf 8560199086184591867974) (lf 120407060603027)) (node (lf 105565599940766) (lf 9150449846254446313516) (lf 105565599940766) (lf 105565599940766)) (node (lf 9150593986187843240136) (lf 1130534358420930582) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2056411) (lf 7453250299084138692628) (lf 2056411) (lf 2056411))) (node (node (lf 123708011454623) (lf 1117012562409111563) (lf 123708011454623) (lf 123708011454623)) (node (lf 47834057990211) (lf 123159932780598) (lf 47834057990211) (lf 47834057990211)) (node (lf 9445746397716005191840) (lf 720652908340805640) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162395) (lf 7969714100451206758426) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 909811792493494298) (lf 286731)) (node (lf 12013854883) (lf 85765531172892) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 8633941019886220738618) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 909808493555515400) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 3539285) (lf 8781541981979301953572) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 8412697168098940895260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 8043735289215570313288) (lf 6375989319) (lf 6375989319)) (node (lf 128108608659657) (lf 1044931877552914440) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14295408773) (lf 3408255) (lf 7305793455477668479024) (lf 14295408773)) (node (lf 1466515) (lf 123159664312360) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 9150621008329054142554) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 7969741114352389636108) (lf 2023651) (lf 2023651))) (node (node (lf 85837127663781805736280076) (lf 123157785034763) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5033746499) (lf 8486484153190006341676) (lf 5033746499) (lf 5033746499)) (node (lf 9224371956933029609626) (lf 1130500274499485732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248821441) (lf 8560199058696801173524) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3457325) (lf 7453250305681208459296) (lf 1335443)) (node (lf 125905692565637) (lf 7895981168451274506268) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 1008926175781404730) (lf 57730333810761) (lf 57730333810761)) (node (lf 125909249589412) (lf 1044917583901540360) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1187975) (lf 3514795) (lf 8560081975002093977638) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 900814488306286632) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5704933443) (lf 1026943873765376072) (lf 5704933443) (lf 5704933443)) (node (lf 13355938164705535279146) (lf 972886377069330440) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 118208171532435) (lf 123155771523083) (lf 107764488208452) (lf 118208171532435)) (node (lf 1396180759362191382) (lf 1117018059967332392) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 9076798002144061571222) (lf 138000520839176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 7453376395475658784780) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889489035404) (lf 963880280748900424) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042021443) (lf 123157785034806) (lf 55531042021443) (lf 55531042021443)) (node (lf 1810589) (lf 1130500274902138922) (lf 1810589) (lf 1810589)) (node (lf 3178761) (lf 7305658333195195957270) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 909815091028377632) (lf 13221601413)) (node (lf 1035923583015338118) (lf 7822257242551085383708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829174300739) (lf 8412616123096857378880) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407277777063) (lf 999887084514967560) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879587985) (lf 3539307) (lf 909818389563260966) (lf 11879587985)) (node (lf 7449468971) (lf 136347495350312) (lf 7449468971) (lf 7449468971)) (node (lf 51132995625029) (lf 8412697198885266473044) (lf 51132995625029) (lf 51132995625029)) (node (lf 61030076833871) (lf 6124985642184786214924) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 118759605141652) (lf 125351036780551) (lf 127555697705040) (lf 118759605141652)) (node (lf 1126002723126591642) (lf 8412553061706957799468) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272279) (lf 1130488178931875862) (lf 15101272279) (lf 15101272279)) (node (lf 1693419988130267224) (lf 7453205263087864905748) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14966579351) (lf 123159664713814) (lf 14966579351) (lf 14966579351)) (node (lf 15369674949) (lf 1035937872303685686) (lf 15369674949) (lf 15369674949)) (node (lf 1008928926708908190) (lf 138001997496390) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293455) (lf 7305793441184017317910) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1188989886728839174) (lf 3293511) (lf 828759099465662500) (lf 1188989886728839174)) (node (lf 32438613270563) (lf 9150449837458353291292) (lf 32438613270563) (lf 32438613270563)) (node (lf 13624713357) (lf 9150548936441364922432) (lf 13624713357) (lf 13624713357)) (node (lf 9076870067985174806694) (lf 909818389160312840) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220629) (lf 3424633) (lf 1044936280029069354) (lf 1220629)) (node (lf 1369121227842879528) (lf 1053947873035026472) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1761367) (lf 1026943874704900182) (lf 1761367) (lf 1761367)) (node (lf 17248886961) (lf 7305604284502109274124) (lf 17248886961) (lf 17248886961))) (node (node (lf 120409073901723) (lf 1026915282369413164) (lf 8191327255104513048646) (lf 120409073901723)) (node (lf 175926223011888) (lf 8412616112101741101100) (lf 175926223011888) (lf 175926223011888)) (node (lf 52232909840411) (lf 1130496975293464602) (lf 52232909840411) (lf 52232909840411)) (node (lf 892989) (lf 8560081965106489327636) (lf 892989) (lf 892989))) (node (node (lf 106113677893777) (lf 125359358771211) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 1117012562409111606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 101164465094664) (lf 1859683) (lf 1859683)) (node (lf 3326235) (lf 828753601236353050) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548899) (lf 3424553) (lf 8781559990880253329434) (lf 548899)) (node (lf 8338730055520019054755) (lf 954848888546983964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 8043681238323460374586) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930430971973) (lf 1044916484389896200) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 11610988677) (lf 3178841) (lf 8781559996377811468324) (lf 11610988677)) (node (lf 1417261) (lf 1026943870812586012) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 8634031099575349706824) (lf 14966972619) (lf 14966972619)) (node (lf 16712016101) (lf 12348686344) (lf 16712016101) (lf 16712016101))) (node (node (lf 14295474325) (lf 3539327) (lf 891809488611885104) (lf 14295474325)) (node (lf 12013838485) (lf 1117010363385823272) (lf 12013838485) (lf 12013838485)) (node (lf 122610110881943) (lf 1117018066946818148) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 7969759128750899150860) (lf 2056403) (lf 2056403))) (node (node (lf 88521223397517) (lf 1116994970222805003) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 1035951071141085228) (lf 13356277955) (lf 13356277955)) (node (lf 6241869909) (lf 1130514568150859812) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 1044916484390387732) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3211569) (lf 8560081971703559094304) (lf 1089541)) (node (lf 30239321546787) (lf 8486276978811053899804) (lf 30239321546787) (lf 30239321546787)) (node (lf 99135754527523827993837576) (lf 9150566947541339553850) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 61029942616135) (lf 882790193923571720) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302667) (lf 3457381) (lf 101166210482214) (lf 1302667)) (node (lf 95119232770189) (lf 123156845396008) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 8486529204579442917448) (lf 5839151123) (lf 5839151123)) (node (lf 131407411765419) (lf 999910174259494920) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14563860629) (lf 1116978478555529244) (lf 108863999836230) (lf 14563860629)) (node (lf 16711688377) (lf 864785690750533676) (lf 16711688377) (lf 16711688377)) (node (lf 1777753) (lf 138002265882632) (lf 1777753) (lf 1777753)) (node (lf 974903) (lf 909804095912099852) (lf 974903) (lf 974903))) (node (node (lf 6375612447) (lf 123158725222472) (lf 6375612447) (lf 6375612447)) (node (lf 11953940559313576148996) (lf 954868679756480566) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6376087631) (lf 1130514568553513002) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 828755799991205910) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1044923081460154400) (lf 1105927)) (node (lf 22542605918217) (lf 8412553052910864777244) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 7896161332227578953792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143526599) (lf 792723697592205320) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 3309935) (lf 8781559997477323096102) (lf 1812111379)) (node (lf 1450159) (lf 981886979388424232) (lf 1450159) (lf 1450159)) (node (lf 102762974726248130400632852) (lf 1026943874570682452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449927727) (lf 7231790286609372577804) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738724379) (lf 94561624227851) (lf 1044957171689521246) (lf 50031738724379)) (node (lf 4362575917) (lf 7379562415175108132908) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930389) (lf 1130500273559961622) (lf 136904298930389) (lf 136904298930389)) (node (lf 141303956185305) (lf 7453223277486374420500) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1297071879269629980) (lf 1035945568885194763) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 8412670170696942895236) (lf 123159530078262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025212065) (lf 1130534361910591562) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227925) (lf 7969885235038023893014) (lf 3227925) (lf 3227925)))) (node (node (node (lf 352267) (lf 3195211) (lf 7969786163542802956324) (lf 352267)) (node (lf 90068884532267570048622602) (lf 1008916278163341340) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13557596300) (lf 8634058116775067467840) (lf 13557596300) (lf 13557596300)) (node (lf 57731273498665) (lf 1044926379994693640) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10182981046450943836164) (lf 3539321) (lf 8781541985277836836906) (lf 10182981046450943836164)) (node (lf 12953460911) (lf 123158724673576) (lf 12953460911) (lf 12953460911)) (node (lf 52232775720983) (lf 8486529212276024311894) (lf 52232775720983) (lf 52232775720983)) (node (lf 17181819056) (lf 7453205258689818394636) (lf 17181819056) (lf 17181819056))) (node (node (lf 8043618172539944263818) (lf 102258474139659) (lf 1044946171204337738) (lf 8043618172539944263818)) (node (lf 12953526433) (lf 8043735273822407524396) (lf 12953526433) (lf 12953526433)) (node (lf 12765561280206010400794) (lf 909811794976522266) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2056413) (lf 972878684514615316) (lf 2056413) (lf 2056413))) (node (node (lf 15101075617) (lf 128657893703687) (lf 15101075617) (lf 15101075617)) (node (lf 127007083520195) (lf 136354475212854) (lf 127007083520195) (lf 127007083520195)) (node (lf 6913024067) (lf 76971182751752) (lf 6913024067) (lf 6913024067)) (node (lf 3490077) (lf 7305703371390492999706) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 738678305187987488) (lf 1335429)) (node (lf 10773096719422698307588) (lf 1026906483658653724) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57730333745223) (lf 9150485882748046737466) (lf 57730333745223) (lf 57730333745223)) (node (lf 107598678058756990325784612) (lf 747680004065902600) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 385035) (lf 3440987) (lf 828755801064947750) (lf 385035)) (node (lf 59926672416811) (lf 8486529180390187106332) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040845519) (lf 8486466154184659615816) (lf 16040845519) (lf 16040845519)) (node (lf 1117020816129425608) (lf 130854232637448) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 47830836371475) (lf 117656804573195) (lf 7969903263730184568880) (lf 47830836371475)) (node (lf 11946721428) (lf 1053962166686400552) (lf 11946721428) (lf 11946721428)) (node (lf 122609976631447) (lf 9150639028225121796196) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 792710505600253964) (lf 1728691) (lf 1728691))) (node (node (lf 121506572230797) (lf 123158188318784) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 8634103141776224976940) (lf 13624729795) (lf 13624729795)) (node (lf 14832853205) (lf 101166210785318) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 693636811356061718) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 972878685319921696) (lf 4630585349)) (node (lf 30239724199971) (lf 864776894657511452) (lf 30239724199971) (lf 30239724199971)) (node (lf 128107668906181) (lf 1117015865373425722) (lf 128107668906181) (lf 128107668906181)) (node (lf 108203214782563847118798886) (lf 738678302235164680) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433735) (lf 3408231) (lf 1071957877524906022) (lf 1433735)) (node (lf 96768634470540) (lf 109955995058216) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 9150620998433449492552) (lf 14295916691) (lf 14295916691)) (node (lf 1126029114627145898) (lf 127550328799240) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 12416458901) (lf 102258474024971) (lf 1071965575314260038) (lf 12416458901)) (node (lf 1414163272303001626) (lf 123156845477932) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 66526426865737) (lf 1130496974353940492) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130791) (lf 999876089399083020) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829787) (lf 963886877550231636) (lf 10805829787) (lf 10805829787)) (node (lf 14295802051) (lf 1026926274868150326) (lf 14295802051) (lf 14295802051)) (node (lf 123710025195735) (lf 1130512369932877872) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244301) (lf 7453277321781414592534) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3547567) (lf 7453232293481722200100) (lf 581639)) (node (lf 57727112241161) (lf 7379562406379015110684) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698504387) (lf 8486457142587358347328) (lf 14698504387) (lf 14698504387)) (node (lf 135805726941351) (lf 90165322481672) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013707411) (lf 3391859) (lf 8560262118987189125158) (lf 12013707411)) (node (lf 16040452267) (lf 1116994970222805032) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 8634103163766457532500) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040943791) (lf 7969660049559096819724) (lf 16040943791) (lf 16040943791))) (node (node (lf 85232590831888008332066826) (lf 900814488306286603) (lf 8191246189211708604484) (lf 85232590831888008332066826)) (node (lf 12953542815) (lf 1008911881190506540) (lf 12953542815) (lf 12953542815)) (node (lf 136904298930377) (lf 1130514567211335702) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153058410315055288) (lf 7305658332095684329492) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10805829789) (lf 123159933149274) (lf 10805829789) (lf 10805829789)) (node (lf 56629748359235) (lf 123159664312374) (lf 56629748359235) (lf 56629748359235)) (node (lf 123709890961569) (lf 1130534363252768862) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227927) (lf 999881586957221910) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1400971) (lf 3211601) (lf 101166076264484) (lf 1400971)) (node (lf 129204361732267) (lf 9150485866255372320796) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 1053965470992777280) (lf 1695823) (lf 1695823)) (node (lf 66527500738633) (lf 909820588183601160) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295408787) (lf 3391869) (lf 8781559999676346351658) (lf 14295408787)) (node (lf 12953460881) (lf 1117002666804314152) (lf 12953460881) (lf 12953460881)) (node (lf 52232641470487) (lf 9150621006130030886998) (lf 52232641470487) (lf 52232641470487)) (node (lf 974947) (lf 7453223273088327909388) (lf 974947) (lf 974947))) (node (node (lf 18143888236565) (lf 15032827915) (lf 18143888236565) (lf 18143888236565)) (node (lf 17248559265) (lf 8634031084182186917932) (lf 17248559265) (lf 17248559265)) (node (lf 121510733439179) (lf 1130496975696117792) (lf 121510733439179) (lf 121510733439179)) (node (lf 25636552814) (lf 7453376399873705295892) (lf 25636552814) (lf 25636552814))) (node (node (lf 2885984291) (lf 136354475212811) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 1117021358502264886) (lf 127007486173379) (lf 127007486173379)) (node (lf 15772459235) (lf 675621309442588680) (lf 15772459235) (lf 15772459235)) (node (lf 3244321) (lf 101165405175834) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 7453376403172240179226) (lf 286725)) (node (lf 12013838499) (lf 1117019160754192486) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 1008911882130030650) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007331) (lf 101165002031112) (lf 15504007331) (lf 15504007331))) (node (node (lf 1206988890263601156) (lf 3391829) (lf 891802891542118436) (lf 1206988890263601156)) (node (lf 129205167055019) (lf 8412679153700431380508) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302214727) (lf 8634112159970596012096) (lf 5302214727) (lf 5302214727)) (node (lf 13282196222757367775272) (lf 909823886718533640) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1286293) (lf 3539325) (lf 972878686393663536) (lf 1286293)) (node (lf 3691405331) (lf 1053958868151468072) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151174) (lf 8486529214475047567450) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 7305658327697637818380) (lf 679987) (lf 679987))) (node (node (lf 51129505521685) (lf 900822184887795723) (lf 51129505521685) (lf 51129505521685)) (node (lf 1597507) (lf 9150548925446248644652) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 1130525562998865952) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018049) (lf 909808493958610964) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1204363) (lf 3375405) (lf 747685504442744864) (lf 1204363)) (node (lf 15369281699) (lf 7084324429206577840156) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 9150539925943575281722) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474179749) (lf 909809593067159560) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647215) (lf 3277151) (lf 7453277330577507614758) (lf 647215)) (node (lf 59926672416781) (lf 94561624227880) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 8486484168583169130568) (lf 1728595) (lf 1728595)) (node (lf 61030076604459) (lf 1044942872669356040) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517546408279781031942) (lf 963856091224653852) (lf 1044931877553176624) (lf 84023517546408279781031942)) (node (lf 1396180759362289702) (lf 136354475212840) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 135804116066455) (lf 137999715434504) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 972878683977744396) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489084564) (lf 1116998268757737483) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8338874188302428700867) (lf 900822184887795766) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304989) (lf 137999850012710) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 7453223278585886048278) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 891800692518862880) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 1116978477548355612) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127557845983430) (lf 7896107289032050409536) (lf 127557845983430) (lf 127557845983430)) (node (lf 128108608643239) (lf 891800691847462920) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7600842271574581133446) (lf 3441003) (lf 891803991053746214) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 125351036895272) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 8634040113371674230868) (lf 14698569875) (lf 14698569875)) (node (lf 1639370194860933164) (lf 5682263784414951669772) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 118757994446996) (lf 119852807553035) (lf 1071967774337515594) (lf 118757994446996)) (node (lf 12550824091) (lf 7822257251347178405932) (lf 12550824091) (lf 12550824091)) (node (lf 14564384981) (lf 1130525561656688652) (lf 14564384981) (lf 14564384981)) (node (lf 13872496543863466164312) (lf 7453178241490100633620) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302683) (lf 1035944469373550603) (lf 1302683) (lf 1302683)) (node (lf 13490495621) (lf 981894675969933366) (lf 13490495621) (lf 13490495621)) (node (lf 1008928926708973774) (lf 138002266783818) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211535) (lf 972878684648833046) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188989884648439812) (lf 3211591) (lf 7305676355290286866468) (lf 1188989884648439812)) (node (lf 10920940892388331929636) (lf 8412580074508629049372) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 129207314768067) (lf 8412679173491640680512) (lf 129207314768067) (lf 129207314768067)) (node (lf 8781695141208057757862) (lf 101166210138120) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013756563) (lf 3252619) (lf 909828291207708714) (lf 12013756563)) (node (lf 35737416622121) (lf 123158187737128) (lf 35737416622121) (lf 35737416622121)) (node (lf 990910679573217428) (lf 8412697199984778100822) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17248936169) (lf 7305586270103599759372) (lf 17248936169) (lf 17248936169))) (node (node (lf 120409073885339) (lf 123156846141484) (lf 8781560015069509140550) (lf 120409073885339)) (node (lf 12886327454) (lf 7822320301741961707564) (lf 12886327454) (lf 12886327454)) (node (lf 1794139) (lf 1130491477735243802) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 7305703368091958116372) (lf 2056379) (lf 2056379))) (node (node (lf 10805813393) (lf 1117012563684425818) (lf 10805813393) (lf 10805813393)) (node (lf 56630687883331) (lf 1026940568519524406) (lf 56630687883331) (lf 56630687883331)) (node (lf 1153045214564941984) (lf 738667307118723080) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195163) (lf 828752501724708890) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 7969903251635556663322) (lf 548875)) (node (lf 15235080355) (lf 837755296490520604) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 9150449853951027707962) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930430972003) (lf 81369229328392) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 10537279629) (lf 3359063) (lf 909817290051633188) (lf 10537279629)) (node (lf 8633913991695816810634) (lf 8486484144393913319452) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 1008922878185996360) (lf 7449731143) (lf 7449731143)) (node (lf 16712016103) (lf 107764488110088) (lf 16712016103) (lf 16712016103))) (node (node (lf 1745045) (lf 3441023) (lf 7453367408067613327408) (lf 1745045)) (node (lf 12550824099) (lf 1026938369496236072) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 9150639022727563657306) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 8560036924712169029644) (lf 2023635) (lf 2023635))) (node (node (lf 85837127663780156267462668) (lf 123157785698362) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5570617411) (lf 8634058105779951190060) (lf 5570617411) (lf 5570617411)) (node (lf 9224362949183415074970) (lf 138001058660388) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162371) (lf 8781559987581718446100) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3506477) (lf 7305703374689027883040) (lf 1597587)) (node (lf 15369281669) (lf 8043555121041219354652) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852041) (lf 8412697184591615311930) (lf 48933703852041) (lf 48933703852041)) (node (lf 127558718357668) (lf 720660604922314760) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1302673) (lf 3375461) (lf 882806693175001126) (lf 1302673)) (node (lf 90673421238059478307602444) (lf 954857684640038952) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5704933395) (lf 1035951073020133448) (lf 5704933395) (lf 5704933395)) (node (lf 13355929156955920744490) (lf 999907975236206600) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 963857191810515078) (lf 1026906486276390940) (lf 972885284000301124) (lf 963857191810515078)) (node (lf 1581241) (lf 1117019159478976552) (lf 1581241) (lf 1581241)) (node (lf 9076770979996205891734) (lf 12348989448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 891789697402585100) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302559) (lf 981894678989979720) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1026922976333217846) (lf 55531042054213) (lf 55531042054213)) (node (lf 1826911) (lf 138001058709546) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 7453232285785140805654) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 8191264183819008819232) (lf 11074183301)) (node (lf 126455045701766) (lf 7896044218846057807900) (lf 126455045701766) (lf 126455045701766)) (node (lf 12175256455500754599946) (lf 8486403099391829803072) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805324288199) (lf 1044923081459761160) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 96767761850508) (lf 3195245) (lf 7969903258232626429990) (lf 96767761850508)) (node (lf 7449468967) (lf 864793387331960872) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076869) (lf 8486484175180238897236) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449960527) (lf 6272559594774731063308) (lf 7449960527) (lf 7449960527))) (node (node (lf 1269787) (lf 125351036780555) (lf 130854232637520) (lf 1269787)) (node (lf 4362575931) (lf 8486340038001930223660) (lf 4362575931) (lf 4362575931)) (node (lf 14564384969) (lf 1130493676490096662) (lf 14564384969) (lf 14564384969)) (node (lf 141303956300009) (lf 720657309608706068) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1826975) (lf 123159664312331) (lf 1826975) (lf 1826975)) (node (lf 14295801989) (lf 1053952271081603126) (lf 14295801989) (lf 14295801989)) (node (lf 1008928926440472734) (lf 1130525565549002822) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326223) (lf 882787995705966614) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138699) (lf 3342663) (lf 7305703376888051138596) (lf 1138699)) (node (lf 58827831877675) (lf 7822320292945868685340) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832722061) (lf 1008926176184057920) (lf 14832722061) (lf 14832722061)) (node (lf 1908841) (lf 91264834125832) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509587) (lf 3449251) (lf 7453376411968333201450) (lf 46731190509587)) (node (lf 1369129474381430828) (lf 1116998268757737512) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 48934106587207) (lf 1035951073959657558) (lf 48934106587207) (lf 48934106587207)) (node (lf 17181819112) (lf 7453178237092054122508) (lf 17181819112) (lf 17181819112))) (node (node (lf 120409073868947) (lf 1035922479140667403) (lf 8560262136579375169606) (lf 120409073868947)) (node (lf 175926223011872) (lf 8486403088396713525292) (lf 175926223011872) (lf 175926223011872)) (node (lf 12765570287955625001034) (lf 1130500273828397082) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 761917) (lf 891813891221798932) (lf 761917) (lf 761917))) (node (node (lf 123708011454621) (lf 125359359090788) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768226848774) (lf 125359358771254) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913040483) (lf 882782497342062600) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 7305658335394219212826) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 828752502127362080) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 963856087935942684) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 1008916280176607290) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731139018789) (lf 1071938082556772360) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11611119757) (lf 3277145) (lf 972867685371740196) (lf 11611119757)) (node (lf 26941055131685) (lf 1035951070067343388) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 9150539933640156676168) (lf 16040714443) (lf 16040714443)) (node (lf 15638241481) (lf 118759604551688) (lf 15638241481) (lf 15638241481))) (node (node (lf 14295408773) (lf 85770966892555) (lf 7969885249331675054128) (lf 14295408773)) (node (lf 12416491669) (lf 123159932780584) (lf 12416491669) (lf 12416491669)) (node (lf 135804250415303) (lf 1117019166458445926) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056371) (lf 8560054939110678544396) (lf 2056371) (lf 2056371))) (node (node (lf 121506840682651) (lf 900825487650652224) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624713411) (lf 1053965469650599980) (lf 13624713411) (lf 13624713411)) (node (lf 6241869853) (lf 1130525563267301412) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 1071938082557263892) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3244337) (lf 891813892027105312) (lf 872488965)) (node (lf 30239724216359) (lf 8633850931400998748188) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 1026943872825851962) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029942616103) (lf 891797393312530440) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433739) (lf 3506533) (lf 972878685722574886) (lf 1433739)) (node (lf 97318390243469) (lf 1026915279751708712) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 8634103157169387765832) (lf 14430150867) (lf 14430150867)) (node (lf 1126030764498763978) (lf 1071967769371164680) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 12416458903) (lf 1116978477548142603) (lf 972886383511928902) (lf 12416458903)) (node (lf 1531963) (lf 900814488306368556) (lf 1531963) (lf 1531963)) (node (lf 48934106603593) (lf 16844980232) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986798679) (lf 7969903243938975268876) (lf 7986798679) (lf 7986798679))) (node (node (lf 2080595991) (lf 1035937874518523976) (lf 2080595991) (lf 2080595991)) (node (lf 13490495683) (lf 963875879145439286) (lf 13490495683) (lf 13490495683)) (node (lf 6376087583) (lf 1130525563669954602) (lf 6376087583) (lf 6376087583)) (node (lf 3326217) (lf 7453250300183650320406) (lf 3326217) (lf 3326217)))) (node (node (node (lf 73735) (lf 3408193) (lf 6494001601647080685604) (lf 73735)) (node (lf 57727112241189) (lf 8486340029205837201436) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893198019) (lf 8043735284817523802176) (lf 13893198019) (lf 13893198019)) (node (lf 131407143526567) (lf 101166075904008) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812127763) (lf 3342703) (lf 972868784883367974) (lf 1812127763)) (node (lf 16040468655) (lf 123157785034792) (lf 16040468655) (lf 16040468655)) (node (lf 102762974708232082422267924) (lf 1035951073825439828) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13503516619794991923246) (lf 7305577262904345001996) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 50031738740763) (lf 837764092583575563) (lf 1071978769453793374) (lf 50031738740763)) (node (lf 4362575901) (lf 7822284272944942678060) (lf 4362575901) (lf 4362575901)) (node (lf 15101272277) (lf 138001058545686) (lf 15101272277) (lf 15101272277)) (node (lf 136904835801273) (lf 738671708118220820) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 158331889238044) (lf 1117010364392734806) (lf 158331889238044) (lf 158331889238044)) (node (lf 1630279) (lf 1026937269984591926) (lf 1630279) (lf 1630279)) (node (lf 141302345490649) (lf 138003608223824) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277077) (lf 8560181045397803286550) (lf 3277077) (lf 3277077)))) (node (node (node (lf 614411) (lf 3244363) (lf 8560081973902582349860) (lf 614411)) (node (lf 90068884532266470469812234) (lf 8412616103305648078876) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14765605004) (lf 9150566950839874437184) (lf 14765605004) (lf 14765605004)) (node (lf 66527500755017) (lf 101166478606344) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1243039678052057092) (lf 3187075) (lf 909820588586516522) (lf 1243039678052057092)) (node (lf 106114751766673) (lf 1026930672914726952) (lf 106114751766673) (lf 106114751766673)) (node (lf 65426915254343) (lf 8634103164865969160278) (lf 65426915254343) (lf 65426915254343)) (node (lf 17181769904) (lf 720652911562194956) (lf 17181769904) (lf 17181769904))) (node (node (lf 8043618171440365453450) (lf 109960223064118) (lf 1044953867785797712) (lf 8043618171440365453450)) (node (lf 17248559289) (lf 1008922876306948140) (lf 17248559289) (lf 17248559289)) (node (lf 12765570287405265141786) (lf 1130514567479771162) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105565) (lf 7305793440084505690132) (lf 2105565) (lf 2105565))) (node (node (lf 8265006124671624773776) (lf 128657893703691) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 118211393167559) (lf 1035953265466703926) (lf 118211393167559) (lf 118211393167559)) (node (lf 6913024035) (lf 999876089398525960) (lf 6913024035) (lf 6913024035)) (node (lf 3522845) (lf 7453277323980437848090) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 6494001599448057430048) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1035913683047612444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 7896161328929044070458) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076771388835266596) (lf 792716001010696200) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 647179) (lf 3490139) (lf 7305676356389798494246) (lf 647179)) (node (lf 24741897609229) (lf 8634103132980131954716) (lf 24741897609229) (lf 24741897609229)) (node (lf 184723389923400) (lf 8634040106774604464200) (lf 184723389923400) (lf 184723389923400)) (node (lf 1925227) (lf 891820483057057800) (lf 1925227) (lf 1925227))) (node (node (lf 47832447049751) (lf 15033491467) (lf 8191264192615101841456) (lf 47832447049751)) (node (lf 12349374612) (lf 1117012562409111592) (lf 12349374612) (lf 12349374612)) (node (lf 118211661586583) (lf 9150639029324633423974) (lf 118211661586583) (lf 118211661586583)) (node (lf 1126035161941164210) (lf 7969786150348663422988) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 88521223348365) (lf 123158187737099) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 9150611975841031946284) (lf 14161600707) (lf 14161600707)) (node (lf 1810651) (lf 138001058676774) (lf 1810651) (lf 1810651)) (node (lf 3318163) (lf 7305631311597431685142) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1044936279357980704) (lf 1409392645)) (node (lf 56628540137507) (lf 900805692213346332) (lf 56628540137507) (lf 56628540137507)) (node (lf 1044953874296258756) (lf 9150611983537613340730) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108203214755541699262988326) (lf 747685501624123400) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695879) (lf 3457383) (lf 7305793449980110340134) (lf 1695879)) (node (lf 95119165653132) (lf 116553870131240) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698602707) (lf 9150639012831959007304) (lf 14698602707) (lf 14698602707)) (node (lf 9224444022773874507946) (lf 999917870841004040) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14563942549) (lf 109960223064104) (lf 111063023091786) (lf 14563942549)) (node (lf 1414163272302936090) (lf 1026915279751790636) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1549287205854937160) (lf 1130500272888872972) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16712130775) (lf 1044912086343876620) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805829783) (lf 123159530078215) (lf 10805829783) (lf 10805829783)) (node (lf 15369543875) (lf 1035933474257109046) (lf 15369543875) (lf 15369543875)) (node (lf 123710025195727) (lf 1130514568956166192) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260685) (lf 792716003158392854) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1237127) (lf 3457347) (lf 747687703466000420) (lf 1237127)) (node (lf 26940786647049) (lf 7822284264148849655836) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772246211) (lf 8634031095177303195712) (lf 15772246211) (lf 15772246211)) (node (lf 131407143297191) (lf 972867685371379720) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3424627) (lf 828759099868315690) (lf 14161191059)) (node (lf 1433767) (lf 900825483422728232) (lf 1433767) (lf 1433767)) (node (lf 121510599237829) (lf 9150611997831264501844) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040911055) (lf 8191020978444014092300) (lf 16040911055) (lf 16040911055))) (node (node (lf 85232590957989897410068490) (lf 900814492802809900) (lf 8560181070686570725444) (lf 85232590957989897410068490)) (node (lf 105565599940766) (lf 8412580083304722071596) (lf 105565599940766) (lf 105565599940766)) (node (lf 15101272265) (lf 137998776270870) (lf 15101272265) (lf 15101272265)) (node (lf 1121531562716496056) (lf 7453232284685629177876) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 123705863954589) (lf 123159932780555) (lf 123705863954589) (lf 123705863954589)) (node (lf 47834058006599) (lf 1026938369496236086) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345441441) (lf 666609712007053320) (lf 141302345441441) (lf 141302345441441)) (node (lf 3277079) (lf 1044917583902015510) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1663115) (lf 3244369) (lf 1044936279626416164) (lf 1663115)) (node (lf 102815948431523) (lf 1008922875233206300) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 1117015865776078912) (lf 5436465227) (lf 5436465227)) (node (lf 66527500738601) (lf 93463857414152) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10537312403) (lf 3416479) (lf 882806693846089776) (lf 10537312403)) (node (lf 864788446912544912) (lf 981901273039798312) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 47834326425623) (lf 1026943874973335642) (lf 47834326425623) (lf 47834326425623)) (node (lf 974931) (lf 738667310071709708) (lf 974931) (lf 974931))) (node (node (lf 18143888236557) (lf 15033524278) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 9150539918246993887276) (lf 106115288670369) (lf 106115288670369)) (node (lf 121510733439131) (lf 1130500274231050272) (lf 121510733439131) (lf 121510733439131)) (node (lf 25636552798) (lf 891794095449096212) (lf 25636552798) (lf 25636552798))) (node (node (lf 2886000675) (lf 1035953265466703883) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 7379562422871689527354) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789635) (lf 693635708220506120) (lf 15369789635) (lf 15369789635)) (node (lf 3277089) (lf 972878684917268506) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p40119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x205e46c8816a62f14cc09c85288f4f1e9c445525185a6494298ac7290e914c4e1978318a623243444dc8ff11354c3e95c881ea4871b243784847a602211c4859242a61b0b8c37a48ed91de23b23e6c7cd01514c26076831a910f23fc4435275a4ea4c22985c10706354c2638b831b24fe35c291ac36d246a211a925c07b0ec61d9c9255307838e0da2925c291051e00b4060924aa60b19c48ce5303a5620e12980c30306794ac606492b08fa71f4c47c87aea5ff12ac8d052fd893a173293fc0db24fd375605780b51ba94bee3b38368a5f3016c3e5880f01521b4c12452f784e602a4947881c903723dc40d52758ece49d26d9c7650ec636d48f18db28f23016c16480a90f8a1e44419876706c24bd61b582f0a5e7239c40652f18ffa4bbe47387b0a5db1d943b18d3523c634ca971c05b04b24b8a975c17b03a9049e02c80a9256e049a974c90b108d4b9e0618368a5cb1d943b191e31b994aee40e92bb05d94b8e01c8064a5c31d9c0e083688f7723e43dd52dfa4b60bb28d0c7090ee2468446d52dd92121dfa96dc721247e24263b891a112114b6645787ab8f5624243bf526d8c361c2493688aea5af012c04c480b80ea016c0ff92c304e6202c96ac8f910394b4e0f78384a5a3016c96152cf836205fc0548085256b1f1447b87b8901321bc3d1c0a90f461f3a3cfc80910221e443cf87ad10da4ad2966c7c901511e5e05487c50f921e443cb87ad10d24ad695a8068a59702a41f687c92593239c43452c7902222a443652c583f20a4a961c1ff04894b063b287630916123c6df91e31b794afe032800502414af63b986f4a57723e441a479b8f3602a295cc8e70fb94ade3ee88e70f911e6e3cd87ca90771e7c41d52b580120fb2959c07300ea35b2958c079033e3752957c8f70fb14ab602c9284a557016401d92a980ca496605492590f594a9e16f92a580c2092a6c8c8d30fd5349e6c88d27082a364a951c76706e60d823cdc79b0fbe0482950c36b06c149de93b8808a53f06dc090529d91ee202294dc8f90fcd4a66102829290cb23dc432529781521f1494ac791252721ec24f529181521f9c947c8f90f8d4a361bc8364a51749643fc417580f605d2944c36905aa0e12943c0af05fd4a1605492838f8a1e44940c7f903ad49fe0e3924aa4fb1f7c469880ea4f7048403292798fb249de47b87aca4eb0cbc1b0527381e61fec938c8f90fa5372e937832f1b9549be3b38360a4db242c46d52658ece1d8c03e9264a38f01fc8e3526b8f3e2042934c90d118b23fc4625267902202a43cf87cca4cb0b6c14752638f7a49863cb87d501e5497e0ff8242a4bb0bac92dc0a91066496647b87c49bab012404c4dd18eca1d8c24684891ba2478c6ea52578ece02ec05e8368a4ab02bc0588368a4a7018416f92518406092a927c06105be080c126524d8e521df48c78746a4971d9c3b2817980f605e28c9c4990ba10d8e394919286c30d8c0608360a4931d9c3b182e30dca030c1b25247878621162d484e48f531ea44225245841a083c38f51fb8b5a47ea3d3c7a711e5490e42a836ea4831cac33b8746a47f1ca43bf523d83ce06b2904d209108d1e9647687a5247721641b6523985ca0db239bc73707c6141a914c1cf24520d92903c783240d48de8e58032a46b1eac42a5233840a012c11852318e6a1dfa917c107244948b61b783292457215441ec90b107948a606285cea44f03b4912c30924470ccc18d52218d361bba90fc4b70a8e48762d5921b8212139a90cc7a510b148561979214a42f0c2490ac10f06351d2e390874aa427167c3bc52118e7e1544907c78706621d7246fc8df0e1122264778888a41b013c118520b913e22b4427489992162262904c90b11d1481e3478758a40b033417f52038d361d62900c7a510820ca28ffc885111f242c44751fd85fa0bd406351fb83da023c0d451f98e26469a8fbc2db051547d616c828ca3e716a41e68472a3e3167c2308472a3df1cd419351ed8e4a14dc25484d2a3d7081c102834ca3d30d348f3c07d040a0b6c14651e58a46146c07551e380fe124c1ce8468883b107475c84191d5947863c28760883b10b475e841d1d550d363b3834ca3bf02bc05985cc885b10b420b8eb08003002400280010902105c27c83eb0246477643591db91a61f7a8ecc0630926475e20291d58c8a193c38f51d386120c628e8c1c30b99473e05c80bf006547363b888b311de24028e5c20704121c7a295c7410a56018c2498404a393018c2498402a38f125423451c58e7e171a8e1c49d018d132606f84c8a383169423b51bf8e1a1c6429651bd838617228ddc7870ec146e639e875ea36f11fc25148a391ee228a8dac5a508f546ce05680bb03ed46c606081f6a35f127c43288f710f5172e07d8223006514c6298870f0a55171e2e580c30b8d46b626084c30e3a46a418c51ab8ee20db447e88ff10ad46a611782270065469e2d68778a34b15bc8d1c7711132468648588faa33f082c145519d8e421d2430d919b91d622c647f88b0a3331c548cbc5a50ef1465639087290cd219b433786c923271d248c8c77d231f23a48c6c90b1211462e0748172a3131c6438786690cc60b8412551878e421cbc3a55185897612f40195183860646061a7833aa2ff12c42b7517d98ca14ec625517b97ba14ec5e451798476099a3a3c7210e8d) (ReplayFast.packedGroup 6 0x36dc280856d1aca36d43ef846911a60e1c1cb886b07d610546d84d7d8f8a23dc3fc8773035e1d9c9518d811af74a840ea4d7182aa05446b3c1cf1aa2372c0e583d7048e4c7c3b2870b0ec61c542998d2719d70b346a98db70a021b446754d2783961dcc12392a31ac2071c98f92b3035e015c05487c911ce1f746ab8d650a023722138c1c7048e4c7c959827104ea07f46cd8d970d4e349a6b2c0570245358e35384549ac335442478dca9aa335442468481039e375a6a8c773038e35449518d709aa3030c3b180c10dca18c412392c5035e35846ec81cb039e106c6b18d511bb535860e787731ac24a8c6e44d618842030c3b180c10dca18c40d781cb1ac2354606b8d509ac31dcc6acd2a31aad3556977887e9aa3015c280812323ba0fba6a7c7631b291e5e02b87969a9b0efc316480da3c6374a3b9c7730dea091c3b9880c9a7f1f14054480da58a1bda123c1cb048d1e4621884a48d9b0a541764247848e071c6a681cf1ac202d406187650ec61d9c06086cd1aa60a4c01884691aba15b46a882051a9e09543ba877325c2179c58b46cd848e073c6b093531aa21b340e38d4d00e606bc06180c100ae1d8c16587911aca1b94318880d1073499c122480d84b209746aa86e91ac51e461238d510596073c6b09353038e353403981af00ae1e446ae856d0d4e02a43e388f910ea114a3c8c1c71a9a01cc0d780c3016a015c3b2876323c611a46ad8387072e18ec6ac841525951b3606080b50ec61d9c0fc81ff0526354a123c0c1048e073c69f86cd10724b846bd926f0f220b1c1658d7f1afa0be49324791838e359c03981af0186030405a80570ec61d9c6c083731afe1e446c486e50c620bc441b88e7101a091496192be8f2335fc24887909af709646c092a31afd35be08a84e891bb23fc46e87089a7f4b846c34839848e03049708d7a848f1b3412388392546367a41cc1cf0d9a091c06180c10ee61d8c95e86e50dee36a40e881190eea1c2c3b987150c961a446d385e71b4214cc280841b1931091e0e781c7035e030c05a80570eca1d8c1238d3f1b1636643fe87ff11ce234c3ca87b10fba20343e588391b1a019412c8237046a35bc6e0807301ae02a400b8489070e4d3a6c6c1af00ae000c00281231b1a096411b8dc101521404241848925ca36fa6c6c4ed0186030405d805700da10346c78d8d1b820b2c96185010c6210246de4d99835e076a6c7c2c705e1362e0d78d8a9a7f073c0d792a31b9234fc6c78d8b9a8235a63d888e70ffa076a69fc1c71ae201cc0d78057267e4d046d79283059602a42418489091a4b946e34247838e06bc1248d3f1ade35c41b982469a7f06bc124805700e6035c99b932b0fb21f7c0bd817f11ee234c12387ad0f96203c6a08dc306e634fa6a0c05704aa00ec0324d3f9a824b5c6c74d3da5de20da366c76725410a3e92c806c848f49d40d78249051e015c03993370fb21f7c47b88d30f5a1f2c40782471a7e370c01b825500c9092612c82c724f5091e02b81af266e1f7c469880f0fb223dc3d687b9051e030c06087630d9a092493d8065059e001c01d8d69048e18c43724249815e030402b825504ba0bfc14a8d3d04920b3c6b486e91b724cfc6cc4d3d80e6030405a87630ece07e400382931a7a05fc041424980e606bc40780c301821d8c12486310dca4be46b4cdbb267e366a366c057035e4cdc3ef88d3104201cc06180af018207fc16582ff052a09cc0e79298851f06bc05780c100ae35a403993370fb21f7c47b88d30f5a1f2c407882126b6096412a825d1b860a3c17f9325052a362c6cc81ff05961ba413980a904921b346cd4dc3835e030c06087631b1a07fc16580a904924b0431886e51b854d6e0d780c30182015c3b1927b00ca0b1c16582cf000e00ec6c68247051e18c43728dba9ad3071c0d780c11ad249ec16382cb1ade0a3c6b64d69838e030412c82551ad14d6646987ff03ad35a66b48d6e9bbb030c0608763090e122c6e78ddd1b2b197c3724d9380ae00f421580669a4f030c05a80570eca1d8c6ca91e308d2364c1c383970a02349c1f552c5818603043b1864d0dc94afe9628d7ca4f7015c95f88a91022090c008800724f54afe02b87b50fc24afa6e8c4911ba14d5e0bd81d6a51702a494581daa6ab0a5417f53538eca1d8c244848d1aba478c6ad5299859607fc03a87630f96203c05482490c621b343728dd11bb94a3e95c87e89b5b005c054928f0f25208e45488229b1b1d8c3b38d8d1b5a01f494c535185ae1b9299fc205267d4d3e2348dbe90c7239c431486f90a621ba147c0790ec61d9c159828ea56b4ad4054534d8f8e02a29a5c2d70ddd4d2601c805702fa019c9a3c7d301e54c7e03e931ea68b032c17f5343877646a29a0c17b02fe4b5c6a0533f8ec61d9c03e82b105214cf697881d4a677015c041806726734bbc3de533781ae0482928c06124a14cd603a8270a62b4864133881711e148663909314902b486440a5333869e0db298fc7630ece4c7a998c535028d4cbe0dd923f067a4cb6486884991fe2122995c0570366075409092b90ff94ca646988208f87220c42987c2a64f208c45487c09ad335a4992c0cb056e0bfa96bc07901960adc96b532391da21623d1c7a311054c8610b831ca63f082c16c8292a63b22a43ce424b85a6092a98dc74926331dc447588ff11f9)) (q (ReplayFast.packedGroup 6 0x23bc45948ad91fe2392414c8ff10511fc647f87f08f2b239c3ca480791ce201a3eac8e70fa921ce47b8d3e8f1f23dc3c7485d91ee21ca42dc85d10b5214642e885090632174418481990ba20623fbc85d0fed227e456889e912722b4449488b915a222a438c8ad10e11fd645687f4872723641c948c991b2232245fc8d9117d22d646c88b48f43242c3d048c39216230a45dc90b1175214e42988d69157214c455488390a6220a454c8a911a9230645488c0914f234c453489791a6225a3ffc8d30ffd1b1e47c86c68f2723e43c9486191f22182402c8f910091dc6483877091f724143b848e591fa1dc2471c8fb0ee12386481877091b724043b8470991ca1c22467c8e30e11217e47087088f43236c38446c7919e1b1a1c9c85f0725005e3d080168f3b1e7400b47998f32005a3cac795002d1e4e3c980168f1f1e3c00b4dc180ae37026ecc0570362096401c817d1b81356e02d8d5a9baf035c02c929e9b7306c46dc424b80c2092a6eac07d23e9374e03e91f69ba31e0c90146b98ec61ae2127c061049d0936030824c84a30184128429380fa0a4a145c07d05150a3603e828c9b9f01f48cf429180fa0a422c5c7650b151af63b186bc8b1b1d942c6458f8eca163a2c4c7650b1110160318404825f017c097409980f2026235dc7630d751afe3b186be8d6f1d8c35b4dcd80f6462a0b9c07b02e505c603d817082ef01ec0bb45918eca1642203c063080d102603184088807018c2014dc982a64bb26e3c73d240d37161ce91c89a73054c69c4d3782a634da69ac1531a6934ce0a98d329a5b054c6964d2b82a634aa694c1531a51348e0a98d229a43054c6904d2582a634926e1c1b102fa1f149714dc1a67a01926dec3171df936c601c80d51b611ec640f88e70f624b8a6ddce0d030637ca6dcc07301aa05f40ad481d885e20726dbc609006536d618b90689b6700e46d8d34725c520b646c882c8fcf0c5c7f5401182fa075403a87ff0ff6234c47c88210fce00426d7c78d232d36a60db87c58f62239c3fe81d6815302a424187c511ee369e43d84a29b1701cc6c54da1862e41726cdc17d1b330c5c7af4d9782f603ca6cac3171ed1363e09e8f5e9b1b444c205c0630815362e0af87eb04f136262e685cf097e163a3f5d3290fd5361e88182591d2536169518d3090f3214c43c4d8385fe0a5497b47e591ee1f92408c017263a20426c0c0d302411f6694a87d89a63054c6984d7f88fe127a6bec1bf018d35c610182309acf0fec29740a9890602a23e5c7cb0151358e2af85ea9ac34ad40434d5f81e61f5e46987d69a9f21943d6480980ae01dc40487ce8f8f02a46a787c69abb01e403f847686c71c841b14d5b8596497a6acc86710eb23e443a4d5780fa0b44063406980ae02a43e288f70f5a01a400388389aa70bec0634d5184aa46726a7c8f910ea113a6a4c0571a91352e16a836890d302a495b81228f9302a43e287c911ee239c3d688691a93019c00483ea9a8f1d943b1846980fe11a26a2c08108ed349e03082d3018d1dce389870b0ec61dca675c427093d20766b4806c8ee70b5c37286e90cd1004613c801102b5054e3b9815305aa4af2406c037010d1f7e977881e8f9f11fc02b838d0f9d1f7602b87cf88360fb20acc1590151054e0a992fa8ee7054c3b382e306d1091e3b3807d0ec60b7414980310eca125c23441598f924bbc0344153a4ea073c123931f02a6349c6e582cd0ee64a8c6d741539a4e091c3b98159101a4a8c0e58dcb038e091c98f92b3035e015c05487c711f221d40a987650ec61f3c3ef91e30fba004c06b8d631ab91f763ef87cf0ec61d948f181c7048e4c7c95981af00ae02a43e488e70fba1f1c47c88750f8a23dc3d681531aae3594276881d1ac6371a40ec0c30176015c1c380090806103403347df82b237123e7c247263e36ba138c7cf0151054e0e081cf02b2071c123931f256606bc02b87670fbe20346938dcb059a02a43e288f70ff2054c1388d7b1b0d09c60a98247263e05643ef81c70396349c6e582cd101a4acc0d787650ec615b413891e31b0a4ab46ae427182b2071c123931f256606bc6c192ad1ab5054e0e38247263e4acc0ac880d035e015c3ef8d271b960b3405487c711f220743b2876302f605540a98ceb1b9d054e0aa817b038e091c98f92b30ee6056440681af00ae1f7c0e58d271b960b3405487c911ce1f7443487c711f220743b287630ada054c8f18d851aba05f40bf8d491a8a4b5c6ea829504e1054e0a981af1ab616cc6b24d278ee6091c9518159018603046a78dc4901b030c06087650ec6349c6e88dcf1bba2032693cd4f1b9e120c6e64ceb9b0e478c0be817f1ba6352c6a386a71baa0a5413a47df9b6615b46db4159a4ea1d940e081590ec61d9c3ef8c33039635441eb87130e16372c3658c311ace198c34880d7182a106c6af47df839e072c6b08d51038e091c98f92b3035e015c6e58ceb01520b343ef80d71aa533ae67581c11af933ae0e58d611aa2054c0e787df1a4d05666b881cb1ac235440e38247263e4acc0d7805702b2356405481cf07ae1d9438587630e2a14cc6758dca9ab3072c3b981c7048e4c7c95981af0f8e23e43f3815d01ae35620accd71039635846a881c7048e4c7c95981af00ae05646be80a9039e1f7e123931f035e030c05a80570eca1d8c6e582cd1aa6) (q (ReplayFast.packedGroup 6 0x120c24084851d6a3aa475b81cf00c60eaa100c1b103fe0b141008e0d02fa03548419254840306c40e881ff058a38340be80d50fd6080419b8e5b00964a549415273a4e6075a947c123251e057294ac1b110421ffc6bd528384e6366614a8d98a4c720ec97a90ce9b33366404c479d80221e740214d87872a102a3cec2591c92361c12c81371c4e3acc0db82590f3a3adc1718375240707041af8d6586120d323cec05b058a01d424285b0808700440ff82c500861e746b28ef5053609cc8fbc8230f8220328cfc065006e3c8a867c1ff10363d3613c8f37866e0d7a6b2c79d008600440ff82c51aca04f4791829b006e47da6b2c79d008600446b281ff00b60b1403a81370286366c14d8ed91dd23cdc06a803925c606dc3d68873255e4a743c7847d02464b441c384ed09f218c42058f2c9b3707fc1628273103e4bbc6cd4d6583fe0b147918f7105364b8c3ef82728f3b1e740218f4d2072376c6b25083866e1fae0ad87eb04f13ebe19b815a9e9b1e740218ddb2036012c00881ff058a3d3406a92e300721eb43d7881b24e209cc13c829501e60cdc0bd925501311e76021879d00213e3e977806a9ef3126c6d1c39508091e760ff82c51b461e74958813f052a09cc40f92ef00da45046d8c42f227d1e766d1879d009603246d84ea1885e3bf26d8c1ff058a3dc406a92e300721eb43d7881b24e209cc14a8d970131368e3ce804b06ea04f409b8143019207040ff805b058a01d46cd87ad0f5e206c938827304f20a5419b809906be05ec1718da301aa00e40794da39e863e3c0db8873090a3e1a6cdd2e300da3e242178f868f3b376c83d8ddb019207fc02d82c500ea04f409b87b10f3a3d547d3817b052a03549718039036e02643d6878f10e6007c02692af253a11f4841812325a20e24276863108164212403d2e300ca00f47bc47b18f3a0a5c6d88f548f3b07fc162920304e61ec47aa43e9862e396a021c01103fe201c0218da31de9010e0ff805b058a01d46f9829b101609cc318881f10464ae43e08d9b0262389c0db80d702461f3427683e908fa3aa42058387072a1e740218ea09b3737cc6dd8d9b1c19368e14d826c9b3700fc0414807900e3922100c1ff058a0a5c10082729b3316b40d348078022201c74948d9872a10e41ea48078192070402d82c500ea09d414a82971cb6012c04c81a1026e07ac71381b71d6634d42d8847d0906362475a45b190e6369a100c1ff103e201c10044f1a39a187a1d5c2e3018d09d60ff826d858a4aec1394201808a0872008c8d9204a13c473690b31b460b140088f0924c60a6c0bf80370266020c7d787b904ea050486740119cda099486990b304be4174162804b04020ba46cc8057036201d40be80d5007200440ea826d0ffa1fe43c792ef0faa0e1c03380f5081a0eac26590c10673189c1ea4201a16641746cc905d1b3642cc02b81b11b4601d406a919f219e04ec7d788df25064abc3f2881b10e6375c46a8db902ba09cc39d83df0b6212c419c82010a0e224c46752838072035493dc7d101e5467e8cf88de9b37366c8594275a55e09d46eb5267866e0dac1af52639e120a6c0bf8f5f01aa00fc903d263010513c646c90251cda13c48594dc1a5de01b26d0c1b102fa00e46e044f1a3ea36847af427581ae4abc40d88d504ea09cc39d84f106720804384c3270f521c226d0d207052e3682932c40d085e10c420d90cf21a64314270862724bf0e541ea5207858a3684901c1fd007647de13987df00c947d60d8817d007201946e087ad06d61f946dc833706c1477604193590f7d476602081fd1b1f020c993827291b3363c784829b1cda00dc8598137027a050c7d78f5f219e06dc06b8183010623643de87d52572475e07a8537024547263b8885b06dd467e21790cca31716940fb439b87360e6438f50d1837221ca6c7ce6d1b1e097c82e90b306ea0d84189834c9b1f363c8594efd890a12826eec2e306cd363e7368d8f06ea03240e08da501aa00e409b814300ca3ebc86787ad036e3774957817b024607dc27a85a521a2176c3bc4ddd8072035469f4ddb858a00ec14b81fd04e6207c403821c9b031e0c3b04d65862e406a6b0d25925c534fe9a38064921710ec2044907862e3d92482c17b0131240e96383ec920304f485940118362004247fc1b92559207602b881c91fb01c46b0483980b620e247cc06323ad2026243880891ef06dc997479f80ba1e7a477c1b3255514ae295852c91cf0e748ec45cb8216172a472c4830949237e06a934891b301c499d441d8cde107246bc1b31b0123560d98d64849306cc12447dd89021f72406c0711019202e165880a885b10bc216406580ae0192035c05700d5019e02b806680db015c036461d8e46187230fc7230c3d056e039815a8487016c121408780e2021a13bc07504ed09ce03a827282bb01cc0ae415f80e6057a1f6c05d07d9020e038808288a301dc22843eb80ba0faa1f8c05d07e10fbe02e83ee848b016c122412380b2048a092c0590249048602c8120889f01dc227445380ee114a042c07101090226038808889af1c9426b44db8e4a136a26cc72509b1135639284d484f301d413c445580ee11523a4c7210e911d36390874c89a71c94269427580ea09d2310c7230c41186639186188c371c8c30d48d391de237a448c8ef1121210647788409167) (ReplayFast.packedGroup 6 0x1e3c1b08da506f61de42d4859f08e22bfc1d690c09b6300446d4c3790382368616a83669b3749843f44d9786ba031a6cad2d7264a0dec8d34d8f839e0f62482c6030d79217e1c483ea80871b6c063401180860044881481d90a6204a403c0d9025d1fee0eb80850f761fea008c0430022439a3d8c39b07a91e7616386370dad0e4e1c9885e87b30b8c8e140a98bfa1af2008c0431ff600440ff82c701520a6c13988230f821e740bf80888153010c0548ffa8487355424f40a980863c8c3ce801100863a4c0d88243015209641638fc303960f64058913f103a1ec21ecc25903fe44fc024826d052a02640bd83d90f6304d48a043d9885e1f1403640a98486012412c8ddb03620b1c83d80a9016202bc89f8d97228a20748a083d900ca01b401e841b225644cc31384e111b10f6616387b08153090c02483d9228209640d88075058e016c89f8275052a02640bd8da9015201940369143007a103420d912b22660e5428883e58932100a1ecc2590486012413a8295013205ec6d48db100d9090e6e18f708403451c242913e8087010c10090a71fee438c78d82cb100e40c40bf8d7520e23a1c6ca82cb03fe05fc3f38295006e35d483881b100e6016c6df80d504860974890927b255e1e3c439838708fa0f947de813b223a3584033840d07b210a4889910f0806149c02986270a3e4a621f2c47d070e235427683e52226100c2068905223536360e785d09aeb0a7c8ec48079fee3c6c7438807027a3da2403c18301aa00dc09b81431f7a44740db88070f7a021269fd0fb01e5201e97787d52572475c03347e7806e363a121c18301aa00dc69f42018086004416382010486201c3f38f13006e05fc12c80651ac31ebc3dd80848fcf0b1c0ff8d61006e1f9a6b0c2591b863b646ed8dbc900f201c73e48df82663b62403c8df100e37cc713803f0266383246fc1ff058e035c0d88df3053605fc13987eb066e4a52403c1ff058e37cc3f3c17f0536363a100c011058e010c10082439fe63bbc0ff829b04e6207c9778e3904b200dc03242018022010c3ce8f13205a39f412c8201026e3eda100c03700ca1ebc93880d7040204f47b24201830603ca008cff100224282021cd350086429c7fb90e31d0e090c818911b036201e43f38fbd039604cc7b4820104aa097483891210096201c46f4201807206c403982cb1b4201941b587ad040202c486747e780e60b2c0ff805b01ae1f9c12a825d20e244840258807120a00e46ca490b8872100a482c0670f5a4abc439878f024611f42408485070e13b488991230c96102a403c40d084e106c217910f2226447431387570d3a2364322864f09ba0c4c38f47e781ae01cc3f3803b0072365483847e7859607fc02d80650f5a4abc94e88730f1e048c968847d09020e1c27687e684873fdc03990e3026e04f47de8f69036e00e412147998246476c3cc47e78c623632121c0c90596016c03c911b0486019c3d688731d6e120403191128487446c217814322390806165805b00ca1eb48678873017a3ada021c04321423fcc73e82c700e609641008f6502663edc0db80d7027a40b46da805b03f6350401d88ef0f5a1ebc3c9847d255e4a741c38123048a13b41f38631081643ba100d0f71fe601cc163805b00f2090c81681b11bb24b8c1b587ad0fca21cc6dc8201066e02c41f4c0af06c9090e7f98073058e016c03c80c9040204dc7db81b71ac10806482848100c643ba0ecd2e911c5010e84181ff07d202c405780c90086094c12c8e5b1c7239240ec83171c1907660d882c502fa03543f58187866e0da2021c3e90192420c02182011aea38e43f380af016207fc16292e30f5a1ecc94e881b219e1ffc12192d104e609e41b5873905320a74181833d10964ba442088e30652061c0d981d884030fa40648043015e02c484182c50402376c40381411e8e1ec4036842f062e4242403cf8b036202bc05882c51b36365c7c6880702323e2440ec81d085e0dac485806c900f06c4064805b058a01d40a38f4301ae02a44034f8b815e02c41628dd925c60dac485d0cf0f59201e059805b058a01d47c588070f5a4abc94e887311aa4b4424084ed0c62242c7be4807816601b4403840d08363df41ca851108053d1e6ed8317211d366643982710f5a21bc88f4d97815e02c4162843100da1ec63d692630f69010e0218fe287d3420c0ff805b058a1ec412982591cb638e4759804b0f3a06c41f447b1a10607fc6cb87b11c7240349418f47009204cc0a08f9b201e06cc217826d00da0a543d980990ffe4d5a3d8cd97210608046cc804900961ec26cccd9904ea0a540838098a53f10bc0364d9983a207fc6cc826c9f133e2409d8f429b37370c7c34d97a106010c71c8fe31bb604f409b81431fd63d1c7cd8d9b009600e497180d3052a1ebc04c92711b2d4a668e582308fcf3d1c6ed87e6a50707fc162803925c6376c3d687af1fd64a7440d92710096090c968827304f21ce414a82990606026419e817b109603cc42080d30651447e035800907d51ec66ed87b102fa3d527c6cdc31f1943f609190fba55e1f42841c0111fe13ade2418eb7039e447a75bc47d090a031c1719122920b120c48281cf21f5241623e8485018e0b8c87e43e980f201d41d587cd10e6208c3fc827303ae0a54482420180221e7410083e903fe0a5c13643ab88fa)))) (q (q (ReplayFast.packedGroup 6 0x234a73ec4bf0b3616f42c44e3981b606f40c981709b6f08c4185831a9b6305c40ba80e90b1109b614b81fd04d9204640882449b53073c2e74d618c1636da483c02f01ba037c20586558caa196c38f48df8ace17423f5c07903551f9e1d0839f0e3d0e0696a827886f716942394277a4ee091210ec4f5024508061c08778802309dc008820106f6087487343d985aa03341bc82fe875712ac2b7421d843a0954834890707561f9c7db43ab843a0954834837305aa4c947898ff3030606dc1ec83ab20590f6616a9202843b3fcc1ec8f65043a3c4c01b80650f5e1eec042817f027a40b210ecf6502663edc06b81b706e60b540659325009241a40fd803b1a821eb43d787b30fca20143ff821d02b60cdc1af81c103ae40b210ec17b04391f9e1b982d503960d9a1ecc03900ca1ebc9388ff301aa03cc1b982d502fa40b40e08366875700dc3fd421d81320a5410e437b9cfa080613b805b002201d40ff82cb07560b54100837b1dde00dc1ec825504ba3fac8098ffb06e61f9c7f1900d1c72019c3d6881b04f20cdc72d86e91f3640540d98dc28fcf3bbc01b80cd05fe0a5471c82730fbe019a1ecc03700ca1eb47fd81ff0596206c139829505aa0dcc94390ce86f708047fd82d505960dcc9928feb1a820dec3d681af219d0dee16a82cb00ea016c6a087ad10e6433c3f581cf2021080616a8153059607fc10081af036206e40db83d904aa09741bd88df228a40e48a18f23019a0de417f82950dda1f9c3bc817b0baa07da46fc201035e1f0616a83e986e60d9a1bdc37b1b5240e21ecc201036206bc16a82cb03fe0f641f48ef5006e01943d6881b030e09e21f4c3d907d208040d782d505960de46b043d9840236a40658079037206c405281af05aa0b2c6d8904f00be3d0c1ec849920a64134822863b08361e7c96843e9840206dc0d881af05aa0b2c1b990cf0f5a3504032803700720dec46f8ee886f70dcc16a93251f4e04dc80d4201859607fc03a805b06f60fa412a825d0f823c8c83d9145006e080405980cd207244fc0bf8e270fce44ac14a80530c4e08c401892cf1afb121424091472266192c6bdc4390809080616a807504021f343e588230ffe09cc14a82ff06d60de481c817f03a9080637482008f831f040578d7d1af600dc7944d7d86e60b5403a8d7c9e531f046bd8f2902fe1fea794c0cd20a2413424286e920a51f061b982d500ea0bfc14a827325aa208c9a687c1101a35ee79c86e91e6a121479d43e986f635ec1f44da3890621ca1f4c3e9233e1ebc3dd8f232072360e01b8da29af70dec1f482d505960de40e08d61a19e1eb48cf43e983fe0b2c6c18273052a09e419b82d506e60fa417f437b85aa36a41bd87b30ffe35ec12a8d6106d60dcc83d903925d64b5a6bdc2cb06f61eb40ff881b04e60a5413c83370f661ffc79490391af647d47b84d7b8196012404c817b1af53d0e02f81cb018d3ca61bd87ad059607fc40d8273052a032c16a8f1b86e60bfa1bdc2d502a6350478d8d6106f60dcc83d91a725ad3c6e6a082d502a60194036800500723c6c6ca907a9e37103406582d5059607fc03a805b06e64c9417f8f55052a04cc139880b1f4e207c96a863125724d34091847d07c213b420490849ac3032c16581ff00ea016c12e932505fe424c14a86e904e6423c6b090949c734034206842f0836109c807900720060e54029862707aa137c23b4e27806e109c6ed4df3910612926ddc5ad1b731bb43bc4da382fe02126c1c2cb00ea016c40f92d525de4bcc9a6806500da4b4423e803d006e10341f086311e52368c7964d758dd61de2410d22b06d90eae13b8011075638e23f5c48320190eae16581ff075602bc06580cd1be639240bf81b11042389c74981331cb6383419b80d50fd520860d882d5059607fc06b87eb066e0d941b98e9287570b2c0ff83ab1c4e20847494d61a5aa12149a648218266396c706833704f220846c88db9026e39221d5ce9301ae06dc16a82cb03fe0dcc1d58df31aea39240bf8d609aeb35d409e8dba9ac31fac19b92951ac10eae1b981b705aa0b2c0ff807500b60eac6c14d619ac20bfa1d5c07907563aca75bd2af25013a1e2fe86289cb7072c16a837306bd36c60d881b71f41369616581ff00ea016c6bec7cd10463d326bac1c106f20b5416581ff036e035c79b87ea9ac30a54139490180be35f213bc0111fe2428473682771e1224046ba82cd21aa00dc6b08e5a9aeb00447f890a11cda09dc7848db1204a3a1c0d8890105aa00dc6ba905d1d6e02bc8668da51bb735840334da5806e36947af80d51bb636fa75bc0111fe239b413b8f091b62409474381b112020b5401b82ff052a4772743c3732165396e03386e921a610c48664ddb8fca3cdc0ad4dd9859a4b326dfc7b901093696027842724ca4302480c17f030640944808f5e84ef39b47f880731b4a428400880cb04ee36c481281b105aa36fc6ca905c9b7f0b5402b81fd04c642cc869837305fe0a5437490d5219a0b3424292f684ef004473680571fe201cc6d290a11b6240940d882771b7e00d401d803d007241748608f5f25ae068c3bc90cd24ca1bac03690d50f5a0b346e1c48510e536fe0d88dbd8f8a01926dac5a90ef109de065805700e605ec0be92d71ebe417402481fd0076026403282950f5a1ebc40d880504ee087c19b815502a2) (q (ReplayFast.packedGroup 6 0x4b1e0ff8083264e4cd2962c65f0499056e0db80d702b54b0e16a82fea583090c03352bf88fe21a295ec07d05b6031a95dc6b923c51f4e21484d10fa6019a95bc34706c14aae06980d71d8d1f4e3e980f4a1f70dd487d526d8f261eba434c05910d11f7e3ef9334a48f0a6c8f0c1ff266944760298032a1f70c241b0507181220af2829c1c501c204ba806c5111fc7126420449b9892626e2526c1c70692413a502c3491ba5280e2da86cf0ef527fe829918693e716b404b81ac93c715848f049d5949a0d5c60049c78bde186a4d2c5ef24d9264e2b085a70bc926162cd889c92df0ccc9854951865e07d43c686f89263169c0f591409243168c3bc48898b463e9a37dc5a309c915563c1875a868312fc2c5418d81b605c20c4c07100e6254450290fb126215541a088cd0fee06341ab835906a626944b789930f0e0cc4184831b01da06240e886f985f20e120c6c341031a232a1a0c3410eda1bea1a0c341031b4adc2aa87f500e243ec4988073031a074444f89f3201a45021a0c5550682271c39286f90df623ea37cc341138e1be44f9482f8e22488a37cc76d109e155487d893112a2281403980710df222843fb818f01da48944c9930113091be64a88a050f0a01cc03b900d25550d064a88a050ab60d042d492bb223a27fa1a0c5550df623ec417884f00ee01d437c834120e11bee87d893112a228141ab835906a624844d2896f1326280c19883091fc60c6411589fe8aab43ec4988951140a16642cb89c713e6278c2aa84b9248e22221a0c92100e601c403a87230e4a1bec4ff89c7068217f44c9830913aa085c11582ad12dd27564a88a05063a18ac316869909c22752490d0fb12622544502892100de0d5c1ac8353134a25bc4c9833106120a0c18d831906ba0d34027822301b600cc0b9860908ce1af287dd2b711122544502869b13e6169c4a88a050f0a4adc87d8758a57722244a88a0507921a6427287190c514476360911d14054ade4a88a050ac227ca95ac4b9248d4ace16d8366a54712e42725281869e0cfa444c951140a1e0c44449b9873a1012444d28113aa22244e384e50e2a1de2444c889137143ee385877893ab4a8c4e383cd13fe275427183a912a2281487d87790ec61c2c50187590d8217c47f1866f0c3222cc46352a3937227cc9408951140a1e14444d2a300e601dc4448fa0a55b1e0c93149d593aa27ca8fac7830ef127564dc91f5138e4a044a88a0500e601dc3c289d525573e84951c9e30eca1de294ac71b0c594a0e44588faa4f707442f249d592a228143c291f5138e4a0444489e30eca2544502889d8f0a1de2444c951140a49ec2ca889d111225444ea8a04a50316944f949d5a3da275439f83330eb949ee1d483af13fe1a54314870d0eb147d62d4926513c6139c25b91f513aa227c39985b312261dfa932c59d0972139a869c4611cf9254693288eb2432434c4a889fea4cb434c4ff88c524ca280c93bc6c11fc544763b1911ca4cb27cc3c4889b201a498e3b18778a3eb01cc03b84a7097212dc4f189d523bb16cc2bb511f8d921df2869c9f30f12434c88f88eb113627cc806877900e601dc3b291f513c60f348ee5261897213a2901c22b063947d603980770e2a1d9427489e323bb3e844e351d98d2e18a28ebc3090639470e04b847aa33f0cbc18f51478b3e025c0b381aaa257167c39485fd08c2162489586b6a28b0f34274511fa23e27ca8a0c7890bd544ae36485af0ef5448e47088c90d5d448625b84e6a23f434c2d290510a6a447c4dc853d138e0f34275511fa0a214d41e284490cde48624a8c67f12a143562d7923ea1a7434c86a89e30eca164c88ed0fb0ef1443e1e6862ca1f71e244f950d5a1a6165c2ca90d4a1a703b40398071221e1db4869818f21f5434e3f792e9221e1db4039807521a6278c03b88990aea1c1c1a089930ece27cc80690c0a21f27cc887810712620d5c1a989a51326444e3c68767232d443e86989e301da1c84039807700e2238c47d88990fea3e840c790d4a1f7041c49850e785060d32871c5af0b1543564988115138d434e4f990cf8b361d94860c7890ef1429e486877ea14317f435b50958b3e11842c450938b4242460b3858aa11f180401950859116420e479874aa0e31abc50150698e521d2c82ec72920a71eac47450518e521d2a827c2db06c941163c58778a073044c27450318c0217fc01950259186238a80dc4b90b11405638785889aa70bcc6a94fa18b2a3e82809d32306dd404608a831ca01b01cc03b85930b36168c806500f865e0e12806c9e31f42271a801c2830d713fee2c987789fef05040d34ff38bfa18aa7f8d3190e8d3fae102828c9fc701dc03a8fbc9f8723b43a54fbd8be21aba7d3c78d0ef10d0e18183429f4312ac2ba4f9b85b60d249834f8d80b621b4964926b1f174b3400682449f1301dc24588729ee301e406480c69ed3167c2c74f65872a10dc2014f5f88d20e5c8da4f5587da353e6a7806a9e9b4abc3dc4f47807a0994215806a9e77180c35b4f398b4e06b279ac03d082a0fb4796cd4f00cd3ca679d863b1e593c8e2e184bf0b113bd60e280e102e13bbe2c28dcc9dd3157c2f4c5e90eee178a2fac0e7061205c214cc259059607fc02b807500724b8c06987ad0f5e1e3c94e881b24e2356c968827304f21ce419085f505320cf407b884b095a) (ReplayFast.packedGroup 6 0x2fc02f85471d7e051c93291d0a8a311c43bc544f83f609546a0944d8f5e2014110544b923221ca8a2c5a92289512634487412825511e394877aa88b118435b544389da173aa20c5870b9950fe37f877ea877151c2e747c7871a1f1aa16c5ab1add509e1c6844ea82b06dc9a453bb817600848d38172a3ff16743bc4de39bc637940c18e2e9bc706140be8de2a2db01c403b8ded08da3a4a7e4c2cf058e3a743748e809eab45c47484ec3a4da019a716c0631d22106474d4dd1802a001c7aa49b780c6017c71684191c4926ae0318e4f0832391a4bcc94913e2274ca0a423f847e246e05e80bb06cd08fe19894290ab61e1ca148979047e1d6c39e8dd11d86246ca13806122da42e248dc563136d1e3e01e8067076a21843d7423f8d2a08fa39bc6c5277508fea14823f01da158ca148535136227044f58551075e1a3c4e689f109521cdc8ff84d6847f50a42b1823f12f2009400c89b11c121a541ea423f8d1e50a4a1680392876017c2a8856312f2018c02a943d22723f2420d80d31236019c4d589b70f5a0f9c3c7823f12ed50f605f80bb0b9d50eea148551017e02ec03085cf217150b6a1480bf01761544a164e0980c6382420d84271eed38260318e0b081e38228b8c41b084e44a28b6c63922a93b0e0318ec322e210c47574ec3883610647614ebf80c63afc20d916ca87335043d6824110e550be25484d2a8532524a1c83310f0e1d7439e9429285d50e602f83330296052408391b2a85f0184a1790b89e6b0e2479a543780c60184735905ba0b6097c852543580c6018420b842f1cd5417e0308e6f20be097c8545433936214dc4e64e8b84a6095474554319a7a0bb2a14c97b047627c26e8c0bf01761cfc2e749d392f627c411d894892f30ccca14942f1d3250a4a17805f00c614c4030915122723f2485c841f09f226ac6e8873d13a625e411d8944a85f02fc05d806300be173c2e6873f097e14baa16c5cf1d3150ae3b29212a8531544a1480bb017e173c3ab914aa8530ccc05d80bd06ce02ec05f85510b9e509c2b193c30e7a26c44f883e31399509e0319138a84b48c4a11c36d2843216c48a4e8d84a63a32a0fce3f04b6390280fc25d04ca407aa0ec2b105fd3db67b68e0504ba3d62a0dc0612836507482f825d1cb95076030825704c639baa0dc0611d7a436c12a9098a0db096412a906ca83308aca0bd2950631505603180610cf60f8c865541380c60184a08c5fb0cd1503e0318e9104aa41e2a06c0631d220964880540b8f6621ac20d8d48a8130b1c41c479f8f3e0912916c1b72459501e1c4841107d550161678244a807127c7c7cf8f10fd40d624d8404a05340d412c9028a80302cc05886e4a7ff010416681fd053e1e5440f82728b0b16140bc53fda48a4a929fdd1a701314fe62b6815ea7ef01d40398e7f069238ea9fac05903761f329f9c0c9032a02629f8c4c127df0e9438f53ed81ca147c09753eb833206329f4c59f08b23c8a947c1b701ae05f494753e784e6209442986d6a7cb238446486a8a7c701841268029018d186647588b10c314f863b38778a7bf0ebc9eec5f10c314f6e2d385e6a7b3070495e53d788c211e29dfc5fb277d4f563bb845b08ed4f4e186810306390f2e04b82bc87770eec1e58032a7a31b141aa821b05d20aba9e7c55724c9241603f807d12094f3673390af082a42c29e5c6cb0c794f2684e90b30d4e42f29e3c23b21754f1639e93c38f0e1d6a13bc27700d54f0603f807d0e1a1af29dfc68d0c514ef6315871b06314eee10d8620a77303b426a53b78e3a0c6a9dac54b26d935762d28d5ca76707d41c253b1a31a1df29d7c8cf275b222c26953ab8b5a11da9d4c15526014e9e45688eb0e994e962a7852ca6ff4dfc3b8538580f201f49c253a38aa613929d0c07900f616ac08a81aaa73f168c2a19120a73b3f0c46d539b817202d403f807b26ee173c2c653998be2186a9cbc0b7016a0da29cac4ab09a94e4e08c83288c87190c38f53918b5e48c29c7c551271b1e0c9b6538b919221329c4c8e1116a18629c3c8c90d554e1611582bea04b4094355490992121df29c1c07900fa0be415e536586a24d929bdc72f26f54e06424883ea4034804487537f90a24c029bec38d24d94dee194874b26f31ea447a537780fe01ec9bac4bf0b1d4dce01b8067267220329b8c34f0e5e0c0c916536f820e06929b6c73f0eb94a0e194830106353ffe94184d29fe31c847f84ef983063be27bacf751ffe060c793535d85a64d729b5c6fd0e06141a9b4c6c326cf1b2c456890d265d4d96361826f11c64ba419d53638422084c38f53618e3e084c1a6535f80ea0b143e6535d840609329adc5d90b9d4d6602d81fb0f1d35ee1ca8d7aa6af03341bf82fea6a7122c1c6863b07e14d3e31d83eea693035c434534188d2167c1a0533f80ee1224439533d84ca42ea99dc1c7069205c299bc69f05194cbe398877ca6570334994c1c1018d4c9e06693258386031a897d12f084e452298ec49b08114c6616882b1262308141455307a3361d2297dc35506dd0e86260852107421c7a975c05f25d5424625f9090a437169c2a184b724354be62f8861e8f63014c3d852f59e5a0faa976d3110ae14bae0318530a5cb032476d4d4f8902106c196cd4f07dd0c961928701065909b6353826ca5c300dc04252cf88360fba965c56d089d))) (q (ReplayFast.packedGroup 6 0x17c7108d2f00c2399c29a80550eaa049c4fd4e1780c644d40318e171d213816698839100c61ddc2d2859f08d64eec7c88e0522663e047fc4f919a621ddc2cf93bb08d616947498e331f0315b44ee4e059a6210342f184df0eee167c9dd846b072216bc031805f083610847e2913f1ffa4534280856d06720c644e5871d0e2214ca3d3c72d0e95188e3d384d28a17035c28545e38bc60e442d7806322923e043118f9122ee38147004f918b5e188c975840d1f2250cc20f841709e610444de84e31d453e462d792eb00c2017ca1d841b21ae3f6c18b8501212e09544a24623827a17a22f1c3910b5e188c8a48f811f2241242f1943b289217822f1d0490b5e4bac27985e2a093018c2d792eb00be3ab471284f50bc7178c4e64f91a29216bc975806300be44947009049085e3f4c88a84f51f2141260318e010b5e017c8b491171faa120c12c82c7062e152c2f1813d2092247c47745e3827a178a892c5af25d6018402f841f0836435c7ed924d2249512605e80bb0f1a0d9a9b5c259058e21cc43487ad000a0192926c5011f2309644a24127824e49327c0c06326d63e447c0842f1efd3e4620f841b1f214dae03194751c154526031936b2892107c20d9148a89344dca1fc42f2269188e031943f0dda188c25a841d1d61188e0318413083a188c20b8ebca87f36143bc4413883e104aa1dc5af25d6017c7158501139945de2d792eb00c6017c7568e2509ea2732311c063083a3b02209c41b084245da1c8c4130b4a0e443118412a86b07fc41c52d185964b42311c7890c45135e1728259286d0e4626b841307224dac9cac7892729503e82e9218a72b169409e85eaa6d7018c7488e97082e3a529a4c2c703f60a9447e808707c21ef48b0d2f30489456e12994089cc706cc0ed45d380c20b1c1628e6289af135c1c885d302823a622e9c3910826174c2eb81411a621de2821c5952729135e0a98413072251cc26b4e17804a006420683d50c1a018c030841b086244ec85883392899384681d841b206d37fe820841b2085135e03184d7028244e226bc41b09ad188e0a9877889af05048a54413872208fc4fd8e1109ae14d420989f107c619dc39589cd0e8e23ac4438623082a14d42a389c109b61664083892a8c47135c1c88141047e27ec20989f10cee135c29a872b0e8e23a48c68e1100c2399c31d877a8827135c29a8e11047e27ec1c8840d00c601840128019082619bc6ff84e10aca0f543a086230cda1b249264dff8722384426b8e171bfe4226747840f1d2937fe1c8814109ad104e70b823f1bfe050474d84131d1d37fe4fd840d0282138474d8dff0ac9385e11f840d00c6009400c8e170282517c270856528920f5270bc40d004a006470b84e11d7f1a241ea4e178836018c0a0945c89af385c708823f13f6270429e8ebf09ae3a942078eb889af08fc4fd89c10a7a3afc03183a9083a1d3447588e9110e4634a1f84d69d7f08fc4fd89c10a7a3844206841b084242248bb833900c23afa844c4151ea7106c8b04e11847e27ec1c880631c22385c4e0853d1ea63f867568f93a2b6109c8b44f5380c60504748917128b137fe33b8dfe9c230e447a98e17047e27ec03189c10a7a3e4c7088e009f271034031806102823a44858843122760ce4a0789489ea708fc4fd83911c2e270429e8f53028251627a9c0631d5a44dc03083171d7f518c4a44e17821e0e42708cead226e381618b8e050a9538060318061219250d4863454ba11210bc84344b5896a10bc218916e896b45a4219916a87230e440318e0b1efe10c47c18f6f085e3e043ab854b13f6247c2138e0900c23d7402a8e011d7e0f344e684b513d538060318e0b08623e0c70480611eba103419c8e051ea5152e1c880631c163dfc2188f83085e3e0470480611eba103401280190aae0ce41ea854b1ea512d6396874711d623a4458888f26d6141c30e84b3096a00ec0fd926d1a810e461c8841b08423e541c8841b1c0238447c94e1384b22522708c40d082a107c20d8f7b1f2202fc05d8e111eae50ec19c4e1180c23d84702c255129138062068391082a107c20d8061004a00647b08f7b1f22155c19c83d51eae152e306944e8a1705fc7f04391a8da0e4411f854b28e90e46a3680611c06384c1c889fb0a16385431c8dff8cfa27c4a2489ea8a17384ca368391123e13b402f8dfd1c0e348420680bd0176009400c838f1c1e382424084171d7e38440a183d50a16144c70086230e3e06cc9a48dff068e0da21c8c05f28ee15340a3438f80c2380c16782c71c2e1ba470241278c760b3c96692c907e2004c1c8838f024e0c8c19094798e8e1e8447454778bb251d2a36ce0728da38040a194759c22105c707546d9c26017c69081d1028e51b4a39c5d328e3175c3bc546f8f4e1d1aa36d43d1c2551ae43592c923b64b340058122a8d3104c75154678be21b0430d54658bf618aa746c7190e1a14ba479ce8d1ce921c643888f2a8c7425c12a90d68cd71e2c9f046678cd61c3433354618b524482a2fd45f0856105489d545fa2521084898545da26a516e20a912ca89f00eca274339804a006419c545980c644d2a26d40f20f200ec6a081fb2899515e2768564a8ab137c6dc4fe180e200dc04287bd0f724bbc95c887300ca08dc0904eed9dda3f840c18ef29ddb06140be8eeca8a71c1c38085069d7f) (q (ReplayFast.packedGroup 6 0x37c40b88173030a018c20680ad00c2006406981b30492380478390bf21960264236834900c6018486280771a66167c3bc8db9214a02fc05d909f05760b1419c92bf09ba1e2427685cf0b1109260d9812701a602ec0bd80210342109c2188df102e605f40c2803900c634cc02a8d2f1a863ccc2cf8db91e3238dc97182490f5a1ebc1918321255e4cec46a8f1100ea0a644388873096611342fc83929c0b167c23b4d2f817600840b981a1024e02b400c80991c0a4b5c159859f0862109c0318d331cf63aa42368db91c8e422c879807704aa34ba754c431084e018c6998db922bd39ee2cf8063090611fc723846d0b0e4572723c0631a6636e48b24e05804202ec0b883370862018c71b8ea91c8e39ec702847f22c93aa671b80bb004205cc2cf8171066e109c0318d3308da161c8ae877909063814a24891e9cf738dc05d802102e6167c0b8833700c634cc3bc8e471c0a121423f86e722cd391e03a8077069243ba71bc06300420b1c165933b21c13816056801901320a540d980d30072018c02a8873269a1e6c3d692d500ca4b8c26b823512f24cd48704df182fa018c699806100be01547768fef1f32400480581b308e211b48038db900ee11fc7fa92e3058e4962697c2cb11dd224e29a85570a9a15844928927126a12a439685071126420a690c12701da017c0a249cba6724b8a3f0c2cf059643d226bc4d700c650dc1c7c25520dd080605e80ad04020bfa0d0c06300be38940938e91071e068472381b301a6048c95c87fd03ae05ec0c28df100c6017c71281b301a6048c3f0883b015a006404c82951a42272c73d4d2180c6017c71281b301a6048c95c87fd0fb64b540308e6b0176008416581ff266a0cdc0eb817102fa38da4e5c0ad0032026414a806100c639ac4bc82b31cb23a1412982c705d926f60c2808492f302b400c82b5013121c603a81ff0f250e0e01f80848343018c0d081431d59068605d80ad0a6a068429e88711a420e0c2d281f7066a27ea1c1c0631a661de41c191b30bb61e1497589d690e310340d0806309a23a7c29e805f1c4a034c2d6887112f203b40d649798a6a018c699877912f216bc97581eb286525e60318eaf0bb650a44fd4871803216b403080631cd6017c7128d3308da025c7548eab00ee10b423f8db91d0a0b1c43481b3036e391c9f98e368343018c02f853501da02ec010897910e237c40d08e3702e606540a341a180c6017c71280ed12f221c46f8853501a634cc05f81b702461f6c94d81a11a4234bc7028f45137a272c275815508da3aa49fc87791d5e176c8de4f4580c6017c29887790706176c8d94e0580c611c475584231d3d34be49394611249348602f853501da051a0d0c06300be389406981b702461f6c938929b10e237c429a80ed02f603d40ae80471d3e11b4754856d1d5e051c0318d33017e02ec0d087790bb61732438c06300be38940698d211c6e06dc87e88709a4300fc031805f1c4a034c05e80bb004205cc0bc817b01ea1f443ea92af0f7a048c0d983490106391c73d829505364d5c74249798a6a018c02f9265137a14c42de89c090e300fc0c180f4871f0e3c0318d330ff71e248cb4755830a1fea3a9c6290a071c642744435879a34821c7c0631d22017c712838f1d5a10340128019086a1d5c3a9855b1e8a0f54a098978886b018c093805f1c4a0e3c75688710a0613b4076840d0aca27ec21a83a90b5213a425c8754886b10d4341894890e3018c27680bf0176173c75744358e8e21c421a438f89ea14ec11f89fa824f0e3c09380631a5e42247484d2f824e0e3c6978e049e931b9c3bc4e4580c63914725840f1c8d3d160318f451d3e3aac2128eb09e8b3824753840f1d793d062078e6e9bdf37d42078dee9d073a0c2078e889c471e242f34e179a661de2707c06300c21d043344e0d80be388c2078e289c131064a344e059c12383a2f1c5ad09d10e3e7028427071e178c031913502823dfa705c2a5010d38161c781270bc6018c89481411eed34862fd8628871f106c093806328ba178c0938415083605047bd4127824e178c0a0838e8723017c0da81bb1c310e3e1c78e050722017c69085011e8934861c78d210722381424681270bc6018402f8e0f08423e547a28f610376382c76d847108da3e1c6dc8f6b00ee01549b54e0b9a4200dc7058f6b1c1a08040308f61017a02b402a82ff0dd20a547cb82cf11f938360308f6100be3d1405d8055004216b42cf814302e63d3c2858f489c1700dc0308f6100aa00640118259058e4d2447e8f57052a189c1184dfd828606b21c7ce05083610641c8848d1c2a0e3c02f8dfd03760154251887b267e21cc706807108da377a702c39100c638147bf80631c1610c47c18f5d00be3d040dd848300aa385c2d84f679106128a7aec06100c63d7416382cf1ece1ba47c24e1780c601c403b8ed708da3df2702c1271a5f05042f149dd84de460a3aac5b313b9049e2f18063024e13847038f6f08363dca093c5e307221034030805f00aa385c24681271ee63a547e290b5084206ec280914d067204fc83e903b0076095403287ad10ca4abc09288d50016004ca1c83f0824f0e4470b848d1c0a178c2d7806100be106c20c8e2d1c0e399c6978e2122da04fc0dd85011f02179c3aa853500aa153409389d69f0334c402f8e210a0206ec8b6848d0ef2) (ReplayFast.packedGroup 6 0xa543de880c89bf0184813803902a6137c80e80f70fae36e43d992e32065137e03090270072054c02a81fb08da36e4826903300ee0e3493692e287bb07ec12a80711a821eb4957929d26b2048c1ee80a3048908fe093808303420e4c3e284210836105401c814301a61034031806100aa08fc6ff902720aa137c23883391dee407423580711a8207ec9be904c847f020c210841b0726049c069840d0c46137c23888930442235411f9456912700e403087db23b61eec3d989bd00ca3c2c79f825506723bfa311c5930106108420d8415072614d40d08127081a02ec01091630eae16b42cf85a902e6159480284ed251e05f449a89250e9a12ac31147c58b4a1f123efc2e500c2096486d905f0672430a3e2c14302a651c4a2485e68bf306140be8ef08a9716bca0744d786de12ce42c844d91da48621c9c12701da017c0a380bb03420dd405e8366834311340d0812700be38840698e95010612041c981bb0a0238b40308e671f9221a2226c1a101063a54207916d1d1d0e4e69081a101063a5420c91491d3217641b8c23f281e27ea191c03f00e2034c0d989bd0f7a1ee495c879510e608f40904249a572048a0d0c0830842106c0938d31081a018c03081a12292517485a914d1a824b8c83e910528aa0ce20d0c0830842106c8a687ad255e1ebc041841b024e017c0d08d2122923f14069832304921764110914a8493049c041841b0f7600e405d802108d611b4792808502f6060c8d98ffd06fa0922191c1270106106c02f8fc501a6018485a87af24e21eb401c840d227e01dc1c6935901ee41f214cd15722861a9c87542218376140409141a18106105420d912c8107018c0d08221010645c489a40838342018c1108083227610c489a4249a7c205c2041c0630106092414c85df0bba385a14cc1a10442018c093805f1f8244d403090b100aa0a6489c81bb09060dc48808323058e4b8ca2587ac86e30884093805f00c63f04069840d0106092414c9139037634cc05d80ad06f207dc0bd8371024613b4a2a802500320f5434a856486e306841108063081a049c01c805f1f82034c03090b10fb6476c93887b301ea3504265833920f10a661108083049219bc29a85af047e27ec14c8063220207441bc899d06e24c8c3a642998342018c11080611c2642c2124c12700be088407681488443020c0d0806304920e4c1109117085e4452110c393081a0a6409381a10072018c01280190966034c26b85f91c02096416392e30f5e1ed49388805107603dc2a581fb089a0f543068220889b02b400c84cb01ea05ec22645f980c612d226bc063096a12cc0698039081a018c70092e30f5e1eec93880f709ae3cbc2178f3089af018c0118085010e060c705829505363fa4502906681ef0ce426580f68967018c02f8fd5085e3f4a1c9c14301050a6604181a100c6050c14c437f86fe109c215916a86ff4564218915e85333e4c217842922b109261bf80631a6609246dc8063028612d2124c0bb015a16b48c540838342049c0318249206e0a64817808300c634cc1c9904b1b7211c426b408380c600e477984b30bf21ef40418295017a02b478d45f98966018c02f8f9f01a601848118039081a4bbc3ea80651a8203d412e90190996412c19c84d7a082109c82344b380c63bcc0bd8eed004202ec0b88337017a02b40318373267640ac9aa806100c6408c0ff82cb23ee4cd214cc12700c609240309023034202ec01092e3058e1eb440d829902f612cc7798eed267605c48158337248d12ce09381a10492018c14c817b00c2408c97187b510760b1c12c80ad003211363668098872710c4823429980c6017c7cf80d300c236cc8114249824e0684031806100be092414c8393014a06cc7d68fd31f764b8c7b387b687270684093803900c601841c990c7222a09646de43938342049c01c840d00c6018402f84270862075c3fe92ef0faa019426b844d25c63eb485f839321951136031805f221a44647dd83938672034c26580f48647018c030940d21610a6619181a108620a64124812700720e4c06981b324e50e4e0318d3300be36ec7eb43238532049c031913506e603b405e80ad13e60bfa14cc2490342049c076806300be05140a3829906463f4c804839302b60cdc1b980bd01760d7a1c9c0d30072366a191c535122e0684093803900aa109c218892b0aae15342b08893124a249c49a81b5090612a439681d70e8e1ff43fc88eb11d24bbc95c8873110e223c03284d30a12165446b8929046e0c8a14cc9170342049c05d8055004205cc14c843106460e4c4958893036a120c942432380c634cc030832321950e4e010806305964cec3f086e921e50c8e2cf8db88533008405d8171066e018c03090c705320b2c99d90f08533017c0318fd300c2431c01c80bd015a0a646a090871e360a5415b82b11e5e4b1c878429983661f12124c1a1024e02ec056806300c2008400c817b030a05f412490c71e5e402404c8171052a0cdc14c92d70566421c8788d4103f60b2c3ef4299804202ec0b8833700c6018486391151c6e4b8c3d6881b267647848784249824e06140bd81a100c634cc056806100be015400c8427086237c41248fad1dce3f347eb809908e211b414a8db91fa23eec71b807708fe4b8c12c87ad0f6a21cc41d81d305d50926010817b0176049c0d084270862))))) (q (q (q (ReplayFast.packedGroup 6 0x4a7412283e3128900662068083002e07542d2805f1a46068409380bd00c2009400c80230072106c2108fdf1f62050c7d1855707aa0ce43068fa904aa07ec6a087ad0f5e21743dd8805137a087c77582951b7211b47df8fd9052e121c1c68451266e3ee20eac05f1c1a105420d8fce81ef16a427440f58b2a12ac269404583f6456a00bc393024e06840a180f524ae005c04080450eee16942cf93bb0b5a378c49540f38f720e349ac404581ee351400bc083024e06841c980f501e603dc0ea84190902495c03080171cda37a473a807708e201146dc8e64808b01840a18e3f0366034c0108045024621a495c85d30ffa075c0bd817d267638c2022c47100c202fc05d84ed0a0239cca3885ce802f049c04181a1072603d407980f703aa495c206814301a6015411f85570b4a005c72489ab05de01dc1c683391b720f8c71e8e41008a07ec12982c71021005e0798393047e049c04181a101ea03dc0ea85a50ac2153420c848124ae14d406983230a02005c11e807728e23ad211ec1b3090201542d840178106049c06983930a6a068407a80f301ee07542408419047e15342b0855706460f6c0d98055013a0dc43f1880311ae075c11b823d002e03c44a04371810612047b34323836624744eb8323024508fe041812703420e4c07a80f301ee075420c8481028614d4069823f09da151c2a882ef0366048c48f89fb06474ae443487fd058e076c0eb83570f4a1d32177c40d0902034c05f80bd00aa39244d58077071a0ce471e804503f6005c437887926a60fc42288e510c621a7c372423f810627342808083024e06841c980f501e603dc0ea841906e107560a1806100aa07547378e4b007e01c406981b3047e26f20ead2570286034c0308eb31cde392c6fa8487071a06cc23881d51d120bbc09187e310de0fc431c8db91d790bbe92b84ed0a023aeca1e847128e107562388eb3090e01dc0308e6f01a60b1c0a984ed0a023aeca1e94490ef103de1c980f3004a02fc6a380f50342050c09380d30106018402a846b08da03dc0ea82ef07ba39bc72581b3030a0e0c11fc7bd0f764ae411f8123014e0f6c19143dd824e00fc07a83930342050c6dc89ab03661d52177c0f5072606840a1808300c201546fa8de51bd2120420c81b31bf21ba42d882cf1bf507560388df5083236e46fc40f781e611b4206839301ea020c03080f700e237d46f48deb083237e448f85570672379c129891881ef03cc236846b072603d40d081430106049c07680bb004207547258e411bca12044d580f7037606dc7268e2f0b0e06b40b940f7807e018471f82c701a6103402a823f11fa49c415280f71c790756079846d072603d40d08143024e034c04180bb00c2015401081b303aa37d46f48deb09020b1c0a983dd0a02075c6fb817b1bc608062c3817283ab06cc093803f0ea9054e0d9886881e7020c07a815304023a0c16383930342050c72281b3024e034c02a82ef1d460e2402380f307be0f7411f81d510e21e4c0bd81851cfe07ec6f789791cb90f7e03a80731cfe3e6c71d40f382a60b1c05e80bb06d603cc9fb836481e73a8c02383890366054c0698055047e49c44388e7f07be03ca11fc7db047e4d32177c08301ea054c1008e83058e0e4c0d081431c8a06cc09380d300aa0084207848105de0dac26f81d702f605f471a933b1cf201d42d842ef858e06cc02a802303b620041ee883b00ea01cc1778e791c6a0a5450244df8366034c02a83dd00ea01cc73c8a4d1c690f7e010817b02fa4cec71d43dd8ffa1fe495c8873047f0f7c0914201834202f405d83e882a701847a08e6881eb020c210841b082a049c01c8153072606840a180d3081a02fc05d80610f8a08fc26f80f50402436c86183dd00ca36e4854905f0fbe03dc2a387d1255e08842e790d887bb106c20a80612186034c05f80bb0f5a4abc42e822111aa436427683db07be11b42e490cd046b159c2274201882a106c0a9805507ba080411a87d50c4636e488847d582a635044494623846a01541ee841b0072054c06987ad255e23541ed846d1b72446c839807726b108d6210841b082a00e4069805522c6506c84c806503f61eb43d792af08da23548ba83db00ee1e4a100c05507ba106c2108153046a449c15b820087bb06cc06992e304b20b1c3d692ef255e4a7446a83e307be3e2a11ac1b3082a106c0a980d300aa08d46dc911125c6096416387ad25de246496692af07be235211ac40d083600e40a980d300aa03dc3e887d71b724abc3d9846d00ca4b8c88d8077046903d620684150836108401c815301a6018407a83dd1e563c2c79f80f70fae1ecc6dc92e31e390f76210841b082a034c206806107ba436c31190c287bb0614038803901a601543ea80651a7e08d60d9803901a6235c46a8237046a0f6c1ef8dac81eb108420d803901a6018402a891701ea436c1ee9098922f106c05f80bb00c23c2c77f8d410f5a4abc11088d528863cf207ac757081a106c01c815301a6061448b892500ca1eb43d792af24e2235407a84ed09961592492cdb920bd245e20d803902a6034c02a83dd0faa4b8c449cdb920e51f560c2803901a64d1a1eec07107b9137e20684150836108401c80d300c6018402a8dff204e415426f8ef700e2188c80e83dd83f60f746a083db24d9188e01c80190046189c07b82310faa) (q (ReplayFast.packedGroup 6 0x11ea7efc5a900fe3acc019839708f606642744fdd869a0b6c1464fdb8cfa2b7a7ecc5b319d93f5e1d484e89fab0ea47d44f2fa3361d1a408c67710223cba7e9c5fb0d1218a27e8c7410e3d3f3e36086c314653e4e3608f929f9b125c3794fc986de50849184fc580a6013c2744fc185d246aa7dfccd516ee20145804fbd8d963cbc934932e9f77332c2cb8a7e9f731e943a44fad8d920b9437a4e839d0614a27d4c6c1260e4f726b6c6c5115922de1d78d6d275a22da545c59915153e8e952866c8c2318448d04f9d8b2a340a545c59515153e663b391a69f0f22cc42c46b18be612ac392889b118a23747d08f870d611dee36587310ef53e5e2558f6e9f2b086c8ce48fb86aa23ea7c3c26b1f0d3e4e3618b5e9de73df47794f91892e1bba7c5c5a50bc13e1e0a7830106993e1634d85630ec13e0e45d88e89f0317bc39593049eff18bc31583d1211d3df69a586f69ef7508c7374f77a6a21bda7b9c71b23d13dbe3928ffe9ed7032c3794f678752020423d4f618a7a461a7aec67d1ad93d5e34886ee9df31cac77c4f4f8d921bd27a2c2e50de53d063648e6e924f16844934f3f8952135279ec3a327dd3cce3c186950ddd3cc629c8cec9e4b03140598f249e5f17cc36586a89e5719bc88f86ee9e4b0bfc7834f1d85ca0aea78dc53d27393c668cd874c9e231a443334f0b8bf61a243154f07892e1bd277fc4c702de162a77cc6710e913bde3a086629de7125c3724a858a722a12778c1c702e53bbe2f886c11ddb473430d4eeb8be21b049f24ee7874603a48e784689d831cf43364b298d0619dc5944ebb82aa29da75ac7330b664b72759c5a9079e40e2463c8c711664f72757ce390bc93ab629d8cf09377005c4dd4ea9802e265a744c14f035102fe1e289d4804b009405f4e838e32198a73fc4c1006539ee3608fbc9cf30ea44ea4e6f8e6a1df2736c72f0e9139a60ee80c6817f02fc2344e5d8be61cac46e8e369ca3482c7d04e4d911622da725d1a31f4139261d283970c51391e10982050c551136226890e9c8b130c0194e418a7a32c271fc3c5277d38f60e280e102e538ee1d4862c9c6f23ac3a448118e5220444634e35a7e211a2718c3a909b138be0198311085b130c38f4413882610b2716ca670cfe2842715d12f1d2d38a63608c788fbf1f7c0a54e1b804602f414946b18be61b2c3584e19875e47b270bc69b0ded384ea3784d29c1b014c23d4e0b919224443be4e09a026461a700c3d1045a18b26ffc697078a110a6fdc1bd018d37de17c83929beb0f4423d4df1915a37be47592189bcf0b7437949a9802e26a26e8c7231ba1379616e86f09bc7082c16c82929bc306f40fb4dd5a65a1df26e8c6c10be2448a6e7c729273936f63b393fa9b7701c49ff49ff8e6a27fa3fcc4330ff103ce33880f29b67407c8144d9b8cf24f1a483c49b120d142639685089af30104705487180b621c26bbc4211c1135ce0dc93f89adb1b049ef4d6b8b3e4f5a4c9c1eb13253516247934e9a870b549954d3f83864d6a697c4b123b9348e3c486f69a43168c9d149298b4224a22e9c0530ba50e4623f83908647072419149d7839208020d0c0cb034126f601f89bc93ab16b48e146f98f161be24e5c6c125f126de17092c49357073c6ee49178b424242123c0730ec61d9403b8d7723c635cc03a8d6d263e35ac1238d790e261c2c48b41758eca1d9c0e381748b0b07242c249798f0a4ed24a2c1c91ddd250616c8dce926b18ec3cf492982ce1632493c167124b162c38e834c923b127416e80c6922f18ec336818891fb12642888f6491af01cc03b84a7097215d44ef48938aa61782408c8ed0e91201e2a78530900b19d410d86c5138d200616982508f931f24001800f25e91fe621790da8fbf201c0a6479f9ba21e7a3ebc49d0fab073c2e647d193aa0d3c1a98a5e8f8b0d3c1a98a608a1314e425485088bf317e477c8fe48f73168c2734755819a17a220ec41b06fd104e209841c896b0d3415891e8885b104c75e842d1d81104e20984b48c47146c8c9458581d2161230cc42f093d174e158862709bf081411843df8972162a0c6c1c903190f7638f839b07b7181c01943938f161bd21c8c38b089d0e3e1a683688707192c81a43718416375219cd05b04b20e3a191c49528810bbe3c183330eb508fe304845f0d6d087e2d390c083ab0a0c15d41a18566049e026809881e71cac2f786190e91020e4e085391399006631d9404802f017c0418017003203cc20f841b1fb503ce02f8e2b082e38a200cc05f002e0684041801901e6050c70c40f38836017c0a18fa28033006402f80171a46020c0938061043e00e420d8421047e03cc7d88fdf1dd636e44de89cb1f7d03ce02f8d230eee167c9dd85a9081a018402f81d51f623f7c7758f9d08d60ce403889bd01aa3f640798fa8847f08fc23881d4847f108420d805f1a4602fc05d806100aa07547d88fdf08da36e47ec8fbf00ee121c1c682c725c61eb442e8873089e06d42b385cd1fb9087e093801700be087c6f0818503a20064076892b047b16b40d6421f802e017c0308e1d0342020c00c8e29136e1d5c0ea84711a4636e470f82c713f61064240891f03a201542d88391281d0066041801703aa006402f8e29136e10342d2805f1a46155c2a683391c36087c6dc8e1e843f017c0308e1d03f6120416382531b4e) (ReplayFast.packedGroup 6 0x22c444d89cb075213a425b8b17161a1ac46974eb5874a3ad45cb86c519b222443918c7d06aa3dcc29c8cf120722c947ce867f1be13dce5cb8c7d06aa33646e78f731f393ad675a85350be21b044488729020e0c7410b919d0cde19f433f911b15ea2c0429c907d16193ad62b485ad1d6a224436087290e461d2c47588b1110e226c88b8107063a085c8f489cb029e0ea48938b010b2a373c1aa8ab4a24f449c62c51178d8219fc88c911716ee085c2ca84ab27720c7275ac89122ae1ca475a505d8b66417275aceb51711455e39481670b420d341359156a2cb1cbc8a1515f877a13a28a4c5c320713ad688c8b1691f700c41184891a45e3ad408a831d23d2059c68282170b5634642f8912922be33cc7f78733112214d427583a925b2187a448d22f0ad231fc75a8115063a47a40b3922f042e053c6828d192252457c47d876f19e61ccc2588fef0b5617c45cc8723004a2c9c8a482e90e1e1c6491d88b31122234c9cc89cb100a514c33783a91a2e0f5c23d8669012635c28afc115063a085c2d585f113f612dc27483a900a6187c457918d203e345c3a083dc91f73ad42d58115245e34645cc91291fde23ec2b48c7ea2bb1c1c2b8515b9106200a88cc6c1043644628a1c5f10d82450a78ccf190c35455e3a588eb11d223148c68e7b247e112c2d7858ca073059c8ab89168b8740e40b391e91fba0d341b885c2a2af171484850478972411a8a5c6c1222d452610b876709d20ea402989cb046222bc8e5918d0e4e1dfa47dc72306aa23ec46d889f116615c44e584a71fad450e33f8f94a24f1ac47d050c786ce0b8c16f86669d6b3ad491780251a29170e0b3834d04260d7448b85c323f64102826c3fb087d3ad62b4922f1a3217c45cc9129224e1c8c63f8355218e416c682904d115a243480f8bf506aa22b4486883f13fa1cd49188e6f2342280c8d58eb50b6e1b44182830705d250244348324a18f48bc5cc8c7f06aa0c248948167069a09ac593821b05d2431c1b651399052215a897c4c10c0a3f42894c6c50d822e8a893d22f19b543ae18490eb069a1c641b88664a24b19fc55f48c7918e43c288ac21b222a1d32891c3091e35446e338867f1645446633f911696fb1b143608b7ca22f1d1c88ad19b273143d64588887273243d426a48a78f96229c2dd51118e6612c42d9910da5da1dfa11ec111012608f2082c5a102ce117408250978d36425a882c3111fb943f62d691f48f0343c49348780a1eb03b499050f3875211e21eec16300f61d9c184811507ba13a2705ce0b21e317c43554105820a40ba875c76726c23f72823c5a102ce424c2c781cf208d43868e693dc820b041404981aaa1b323842f89386a19b08ec31e501d87864072863c85710520aaa862c4950b91430e63883551715393626c8e4d27b943063f3840a9ddf1c8c77750bf8a5a14bc24c85cca1530b849fe4f7382ce3dca805c0b30b9d23ee36188fa804b00940b383091ee747a478dc107063938c68c8874a9c271654255831d0c5a03b4718481198fa0e96197930a804b0e942d683c50d2e11cc0128309207242647098f7323b218ac0b193428d63112c23943a5874a15a63c58f98874b48bc1d286b119b62ddc66c8ccb18b2323c39090bf0d860d543448cd70ad22042358d22f0d62346463e8b970e523904649c3551f862c9442c90548d6348bc3588ca31a0a42a4344900b1a011ac62ca87250b5a430c3948f1b20be19bc34486b1189631ec29e8fc3121e407a358c7290956165439290c10d862dac5ca853d248223ac72e86b1214a324a860c5950e4a431429e90c116d5431639485951fe23f0c1aa890f203e2e5278dc5950e4a26744b389b106aa1b0c78d50c3973231fc4fd86c306aa417c4718689231a407c68b50c186aa37c285fc9a920bd1eae3d58884a153005c82fc30920be058c84c90391c2618a431583bf2351429622583a908e5427e44c8570a1330444117831ca12f158c19ac33523754246959834ca11f1cc464e4ff782863fda844c2030cd140060a790009ee71a5c82f8f73061e0c441dd506f8e8241ba841c2e1254941f61fd8446a0f307f43ca881f266941ce10290269def0fec77b506f87f619a2833c14f0d12417e82f91e90c5540de2d7877a960b2c1433b867915e1384e30085ff206d324e38387011c252c166498683160937d62d680931be9417e38d86011fb9416e2ca8d04a0ab0ba41b6504d9a0a12ac66d504b97aa14f45e450498b2a31ba823c4950b9d41060118215050a031a773d04720823b9a823ccc119b614ec64750418a7214f464c503b8806199a81cc07b00523f72773ccb30a6e33ca1d2c3cd074935be390939c874b16ac1d284b91add0e962d591f3074a443c1848227045e04548f48ee709d140de817803302c63f72819c0b30b9140be187831100651fae03d87eaa05701dc95f50298e5e1cb45db502785a20a32811c3350ec1407e365932ea03b16ac084855909d54066a11877c9ee718a47b9862ea0171b2c33b83628ad319dc90c8df111d246342b4877aa01319a433290078936100a1d2c719074940160a78574a00307440d34fdf8ac646e21d2c5a9079a13a4012871b0c020e947ee846901b6030c7ef81729fff012404c4a9f953e1b1451b4ffd8be6346a7fac049019602627f7c5b319e53fa6682859715353f962d48093079e))) (q (ReplayFast.packedGroup 6 0x1fc234816523523dfa056c0ad017a0bfa0b2c0ff02ca06aa9ffc6ed0ef2351c9fdc3bf08f54fe633391271b89462e0b2918aa077449c81d53b5818a4ed29f9c5ad24fe24fc2fe93f7240a0bfc05580ad08ee117c9f886ed035206b49f9862aa7ef0b4416b86b8a7e7036c8d453f18ec6469a9f7c2d105154f96137833aa7bf08ec63953d780a618a2582cb050a7a32bc33c8af4a50f030494353c790924d429dac0b305fd49fe3c5893f276a1de40f4927ea7770814148527f835249fc0d653b583d24ed29dcc30906354ed62b485a1127e0e94083830d034a071c0bc53b1872e00ca9d6c32f23f54e8e60b853d184142fe07090bea73b2c0411d8cd6a58b034c091493f927e265e3c585ad0ef21c5c1d2493f80f2265c49f85ab022a13a438a8719097612f410f862d269e46a249fc361273a0c24962893ea73b0c240ca93a6927f265c1b08767043e00942fe862d044e4eb49ce8ee70a6a0c2484c8079127e26ec0838147025604a48488033033a1de4373823e927f265c1b08767043e00942fe862d275a19bc90c88eb1052089c10b8767043e00942fe8309213201e40408f990dce1ae411f826b127e46a40b193a2a75b1d9c10f8629012e17f4012539d86c20c24962866f06c21d9c10f899700f200942fe862d273a058c0ce87790dce1ae413593b113764eb29d8c025042e01e4040874d11d620a449f93ad847e46a249fd117127e3aa499cc35526714e761b08309273a4e9e0e09090a73b265c1b08767043e00942fe862d061242649ce89bb274d4e764cb83610ece087c01285fd0c5a0c2433790990e9a23d442d939d274f4e9c373907b1b794e9e113909900f24e8e2d6823f260a069a9ced117127e3aa49ccc35520a92fee3bf923117f5441e74b910704b242da1b8c0af06e115ae42488dd0ad60cf29c3c2e30dc94df624c8404a6d71404a0a53618a6a14c4773535b8e424e9a9acc34f06dd4d562fe90a10d7a081498f5353869e4c029a8c35126014d1622e8472a3db17fc018845f23d938467088e42a58b08ac78d499786c21d9c10f846d132e3c2c96282b5004a1b6485052c588da1d9c10f80a9012e00924cbc46d06c21d9c10f8097004a17f485086db0dba1af418493510c564d143bb930b042e0094144826b08da42840268317077e023c364807901024b1488b8017137624fc4cb872906aa0ba415493b1104d4d4631392eb03460c729a7c01713614d268d492ed26914d2e976871ea68b1bdc7be9344a69303fc18d53478072019a9a1c39525d947b698f90a0a0db47b472b906d20b14ce617482a8a66f039438f532b883210c4748531f8d7a1b7414553078c561c6c2ff8601063a4c1607f8032a5f33c6c976c30b061a00ca6e7c7211b9d4bae37392490ef14b8e0e6814aa5b34b640a2812b02f14b660948144a4e3189c78d4e5d8e4239728d9c4bf236547b693891ec9c3f3a142808e1e927f005c49f4e318e5238c2963c05b26d536e66dc862aa58b00cc06381dd02c2069a95fc34f0efe4cb419f52b387820424947d3d3063a0c2c019527398861b2c620527184be094c7335269869e382292cc115063d442674d910904b242ea926c5ab230a00cc08084e6a48f06b40d581dd02f111362d7844ca48308ac160523b812e4eaa8fdc107063d37561a78dd5067d47de63f8c590a7a312a8f9c1eb0bd12fee3988bfa998333042d98ccaa3db428c8368e808f9301743e451e19082243a8eec5a71139473606e80df0e3d245e3948916a38716ac6fe84e69cd3070c2e741e783ce39a28ddd1772146097474051b98b5a11e28d9c5a10b11468e4a4867913e1466e1819193847647ba8c8cb270476345a8c5c4c70b1545de12d82651ccd45d6115862c889b1134a234d9786b6365a8b6c729099f1c8c7d484cf1be1459e8b391c0a2d311dc8b3cf5f08ae471a663ccc70a7a14e464f4cc7992a14ec6635157988a14ec62a5149875e4382893c7410cc9445e00b895aa10309ac22586aea0f702c40578366a0cb419484086a720f543ae1ca8406a13f17c43544f2b8e5223ac4868f2b0e8d411e25584a918c53f062af91409ee71f0c2514cc9a13e238a4f7c0250d631e2435849178e661cd45f146b18b4e4f822e1d4210ef90f7643a887c86e302cc2e84105895612c46644025804a48bc3588d1506e204141ee921f19d90f7629d8fc0820b0dc47b986b1004a27ac4f7922f1a2a3354798859519fe059c25f8f69020a45221b8c3090d6200947b983710b8633fc2c98d1313d648bc68a8115063a47a4394874b11d2463480f8d11122e33b425b87411d660f7248bd18d0e5216cc3bf437186121ac40128f7319aa165467f8167069a0dc47ee8213245e34543948d130e9623a48c6901f0efe1df468885af0d92424c49489170e1e43ac8ca86911b893dce1848f72a07316ac2734fc1a03a32b27b9c6b1004a344c5c986c3245e345439083a518f22c8475ac3551f81170e2e18f728d630c243584ead97aa16545f24c938f1647f41c248918e821c7c1edc60507b520461e184728d6322443948eb50d622e5c40881150b56324c29a912109d63ab41e18cb08b87170c8234f73a072411a358c8911d6a045436085f10e520c7410b919d0cfe19f42d586b111d61d2c29a84eb07862bd2358c8911d6a045436085f10e520c7410b919d0cfe47a40b3814f0b56) (q (ReplayFast.packedGroup 6 0x113c99a81550111387e0e0928c9b7306640b9415980ae05626a8d245049d27ee3298d7a93e300e406a817d02ba36e403349eb837613d496249d3891a501a4e6c487071a0faa4d8c1b503ad267607089d68fa700e43e9497b836e048a1bec37d0ef125261c4841109a20eca495c5fd0d710f7e2ce83de8c8308ec320491f8f66019a48dc6032005152e254850681e710548b1408386021e8202ad26d00d5005e4a4891b00aa27ec00b909713610156a0289f10e56468c495899d0e9223c447488f5102e20f442d805505ca25ec4e99179042e152a02ad40513e23e5411c91a30e5624ac3a488f510b623a48c6899d002e26c4041869713d617bc48f806300be0d8c369877f0c7616bc07989cd0b7201541b68e1f0eda354202ac06300aa096443992931d553e5600b89b101061a5c4f59405234627c4395874911d2463447888bf0bde247c030805f00aa18f431f848f0daa1dfc2d780f3139a16e428085b11f6138de28092f493830c0c193492ba80a468c9ff892a92cf1b0445888c5138e259c7dd492b9bee24aa4b3c21704d60aea495d40513e2005c4d880830d2e27ac2f7872b2346259c3628f94810750144f8872b2346020c71b454b86da0c9c1ab83011e3624aa041d4052346020c2a580f3802e26c4031805f100d020e00b89b10106504c4f54083939a005c4d8940513e21d144e080f30786020a4e0c0171362018c22140f3910e005c4d883a901e61daca1783c31381504e0318dfea80b018c00b9405136219fc6ff89eaa81723ac443942ea80b018c030801713621a4433393ff8d920d8a9fdc3c9277d020e276808313f51bae37582c0a7e7073c4d5866b06d14f76240940aa7630b2417841658b420592878c0972371427e360909e9f771b0487848118b522042545ca8b1f75385e3c18e16a7571b049ee49938f0a264a792c59b1e49462e2d0918aa5471674951450b80b2142a3cdc0590f3548b60d8922c9afb11fc6be48ff80e623fa9aac05928d5240e31d890300314d3e0d992c4a693109c983c03d00cd203e40787b300ca001c12252f5a816106c8ed88d50026001497a52f980e650526b6c7231ad94bae1fd854f088d4a0e39188aca4ff18142015273825e0c3418d523d8aae1ee2809d0130e9145a616b93269eef3ddc3774e419c82336285fc07900fe11e284cc07b00fe163a825c4890ada509a6fed02f006603e40b184c31bf93e5e2ff83c10c51386e2ca8f969b734a6c3d7493fa0962fd2056c93f24fe02b484c822b058216b46dc82bf1c364eac9ff80c3209d4266056822b2245089630082250c55417e0de81789e3f3fbc68241a5838206926dcc7630bfa36e2707c4c1074d37f609480ea935f500437a49a9857e0b04179829283bb08bc9a440ad8b5a02b429a89a91fa63c2c344805303ba089c08a84e70fd61c3ca09918483bb26a47e98f0b00a617ec34480ad0a6a16b449f8227135e3b9c3a08e0f077e041c6fe83230fd6417c0ee8165235107760838f1f03ba06ac07490be864706b40d480ff064537f678589051bfa3c548d449a9815a14d42d689a9022a139c38a821f269e42624d4c0ad0a6a16b493f893f135e26a493949af8f12087c3b1876522d217824d4c0ad0b5a49fc49f91f7160a486447a885b13524d3c90c88f510b623ac42485fd08f60efc91e93a326b20d8c0e886c903521ae40a789aea47b0c2478a92eb247949ce8fb8b9906aa041c0d581ad17ea053c0e8873525f6215c42c8855109221048c6930117f639bc2d786c925064d844dc90a1004a49ca941c119026e4a0a4d4c025135207449ac93a2a5671b749fb86f4a4e309bc1555157a2ae14e429e8c469e4b16f41a040ad815a1e2493f893f236a47041df8f251a8e469a8f6c3e31629445e135814f067d25de14b836c815b02b493f85ad127e04540d68977213316b408a87eb1d5226ec49f909903593aa627487191d5142661e992b3044e4d240a1924c9d5326ec274862d097a46a24ddc3c1097613a24bbc1d11d52445c4dd801706aa38244bb506b8db21ae2216c741085902b62d6893f015a11ea191c07b006502b619180ad137649fc2d6893f213211dc83593b5280942661e883bf0b5a24fc313847700fe4be2191c0ad137616b449f90991bfa0c8c23d4dfd8bfa3c2c34486d926aa1ae44a093f8864742642d6893f23da11dc1e887630bfa24fc03f92ed1bfa49c431591a901fe06ac19180e901c214ac3a1871ea13316b449f83091e2a42649838fd31e161b64113816121414c1e18492eb127e49fc2d68f1527f648f2975c07b00fa0d3291ec309213217f48d48033260e0a2497586b8a1cb5004379506b9f9a50124d4c107035902b6056802524fe0d820b0c07f276102b62fe80ad0b5a24fc82888eb110e41ac315923d26aa01fc4d4845b004203fc37981ab0dba0584872523da0a223ac4438f15135211da872c0c7020e48f24d4c5fd0c520ea4315807f072e11844d491a8a0d7414447588870b5a1d8c3bc85fd127e1b9c35c90a100fa11ec6fa823f08c20ea431389a925f13c7e08392469bfb041c6fe930a9e2b058c07f81aa9e033c048728f1f053e41d2780cf01052e0a9478a4f019e020a6c83549af84d64a024d4c9a9002e03d44d740ad8b5a49fc49f93f3276a02b49ff8476a837041c0d553ffa7fe5016a02940d8bfe50261df8628a80b) (ReplayFast.packedGroup 6 0x3b6ca7acddf29e70b3c12c841b126953c61298297101553be2c391e2a9db121476d54eb8d3e1b5aa74c2c700b620e43e692df03f207fc45482951d9e1b5c5028dd30d3e0d147ee4f6d8c6e09dc7b654e78d925396172943d8cde1bca13bc003001a09da87dc63103861264031865f0c963b3477082c704b6532c17180c71db6377c21894e51db250f487d54e580ee11fc034543d87f6070c24c81f30b9d43ee69d8dc50a36195487d8ed2a87704bc9f680e30ca90e0624a80a3035e34ec9c3837d06ca1a7c35a833709423b3c1c0887c903b20741224f9b9f36096c1308ecd235f494c7654f9b8c6a10642408f9b235e0fb27cdc41909023e6ca02c87f09413e6e004841925de01ac6ef4f539da63cb609d8ddf083e3b72481c4811db5192632481b1036a3b1c76f9053027613b42918ddf1dba3b5c20f89031a934b249778d489207414c28e85251a7620dc48194851d99240e82985231f363b3c76b8ddf02763b7420f84ed12063b8c4d5836b06e63b4412c82f09207240c6a280091e59240e247863b03fe01d4167805f00b634ec48183ed04b20954964886f1da23b2c3db92cd026e3cd40338ec91daa00d40d881b51d8e3b7c03d80e120a6149428e837323964adc1cd80328c9304dc76446438c92190a75cc4390705023604681ac9d4b3ae47a98ea49d73103c20a8eb89f073be47c19404a83f145c286871e8a43146c2909244a80b17bca1d52ad8a4e1c7a884c5ad08e53e3e7c78d7ea0ff1204a1e505790fa21d42284f6d859e09740344f59885e4b0267eccfd0cfe2c42790c73d0db25012787c86926aa3c0e00983ea9ccb399483f90bb04aa3a6a732ce6504ba095c72b4e65a0b2098c7334e559002510c8354df9838e0d326f5c1e30bd137a66fc8e551bd6096c6f44e5584ba09947814df99e423c3c6fc4e4fa37644226d9cdb3283e393a729c71b0d660e3a70ac5cd2736031a701cf6d1c06385412c8f6282e3039c0b84e039eb2096c70148f391e6399482b8e5311e6399482b8e549ccb23cc130826304ae3992729c25b1ca5471636e86f08eb31e0c3b187790dde4ab43ac873f0db647142cd8d8ca38b1e0c3b18779255a1d642cf91c4a9c70d5c1a78a4aa11f1ccc84754e186aa0d5c51452ada9be167c9564ea78836103c75354df8ac215442e354dd8b4a22727e0c5a703d63f024e8c1070fd5270e4e1853913a14826254853909a93d2e8c39209230524863c489208bf317e47a554db8b520f3485f54d98a8e043ca304f5984ba09947ac54d78eca53562cd87789dd71c8c775520ba41615d2a69c7110e36198aa68c07900fa0af21bfc66f08420dfa2aac73d0aa9415e12e826504c6415aa66c0b7016a533230bcecb0c2e3b52a67c5cf0b36163aa66cd6506c9532e6b29396a99301fc03e86bca98f05fc0eb54c589c20f526b2c07d00f63592a61c711063153064dc84768a0716a41e68503221d52fe5298599184152f601784c527633da49d88588a9773cbc9d5547f8cfa51faa5cc2b305aa0d340e380c6a96f30b42cb8a52a96b29942cb8c6e8b7f11642df8588a96701f403f80a8a9632a642cb8d028b87170c9ac54afa3a64ee402794929b5b0c146d645498a9216f42f054ad8b5e4252a55c1f50ac952a606981bb024546f62c391bca94f0dd44d554a59a7a0bc2a51c1ef0bc952863d68064a71317bc9c450e18d824382a4fc72f2025527629e8cd4a93741dc37754998dc21bc24a4c0471291525e39a83531211525630186b8a9270a0c1448230a19b1ce4866549185c220043785239a4720aea78ec34f23060db41358f1ca91f0d3c8d5548d85be494c952820d0631522e10d9466a91314446e243a38746160c234418d9ed206342c4527186a249c2a43c66d290b4914953548384fe0d329bcc35506d945a610b919ca15b0c2c18c509b84565192846c5a9079a139283bc49d22d1418e23089289cc31cbc33c8e6126f24862730c23b1381302e5b08c8704de302a479d06311e63982831d06304b2095483b5063a0c6097c8564e2580ae016402e8e24a10f426c8468485210d426e240848f21350baea2a825f05d547fe3b291fea903155c275547f9eba14f4797547d86060cea835c60320d551ee004806b0f6e220c77e54778db23cea49ac48f126951d616e8292a8db48d48c1546b8b5213aa7a8c7250b3222b27a5cedd1e9605fc7a84f0f84b23c3aa34c3170709515601d9454a8c70994036545f8076019aa2ec0d7024551669b1828a9b63071c1a48db0a8af159c0b942eb9a7a0baa323c6470e3d515612f80649a4b05d46925453871a121c1f6544f806e019a9d8c1c902e1496e164925b276151360e8878d2897168ca24c5570bd5511e0fd8244808305fc0208084a887082c16c92a4a883124c1ce840a9f1b3e341f6800f002a20e2a1ec417093d0cae02c805b065550ee338863ea87311847b442e185c20942a1bc5991add50ce087831ea85323a43d35423a5da508c01948938b461e24449542381f60c6aa0ac60507fe19a2a09c7650b4247d2a05c35706dd501e38e87110a5950163018664a5ab3c1c36d86b6922322fc488528d8abe47ca936c59724030d4c45651a380a605822b8d20b0ae1436639190d8a2c714e4a0590509f630b1c3cf4f958e6a4804918444f837a05c2044c38d090e017403b81b704e24d3443c92d50f76)))) (q (q (ReplayFast.packedGroup 6 0x47401382c30142008406382cb1d9e00b46e982f7209d028676682c3023a0da41678ee3092e3b6424d8ed7071a127476f802105963b3c1638ed1014e028404e80d1005e006c0138337205e0d24763856d1ae61fa43f6887908aa1a7c25a8ecb03f61e5401d8dde830f061c6b9461981461922293c40d10cd0cb64dc8ddf085e120c1968ed10a4e3b8421c8ed50c2f4d243db888319d5149e4bd945f00da3b2c12e935d1d990cb62498ddf085e120c1968ed51af61486770824328c50cb66ef803d041f120c7ac41c580ae120c0e2420d865a34ec2908edf041a083ca0f8edd1dc6082c76782cd00ea12140188617080a27ec2068ed51bbe015c30c92bb097e49142938ec50376071230cc4851db21e44353838b20ad185e7718ecf059a01d424983f71db21afc3538ddf090a015c2178cb11cfa32a425285b70f450cb6018840b2882185c20380b308fa126476c8ee300ee1864766820b1d9e1a9c19684391bbe3b541c5905719d50cb61058ecf059a080c7658edf1dc2377c131803b120206ec1968ec48c3311f40fc92ad1dc218646ef5337836a544230cc637059e0974122881311061862956c40d0872377c76a838b007a33aca01887d04aa21d47658451040a23be3538ece8f8304743e08ed28f2335fc76c42ed823a0fa2090d35507d504766ef811d081a3b6c1768ed70f223b34061842f084e10c476e8ed51dc235ec7b288fd0c9613b428c8edf1dc63b149b182cf25f223ba08ecedb0242120c08e41219bbe4cdc76d87911d9a0484770825d039e3b7c7b6c06d12f71edc433c88311c9048676d82ed1dae030c0908ee30c9635ec372ced504864d220e2d2cd02b34bbc9a441219db604841768ed70f223b3402d81af01860b3c966806925de09549a480671d963b5401a8005072a10e4313840311b213b4a3088690a323b12090cddf0c620bb476b80c3038a0564202839502423b520e2c7911d9a090411c92792559056631882ed1dae030c0ac8edd02423b546bd897b1dc1048676d87911d9a016c0d7803d26924d2c3d6823b255e21cc039800b1d8e04840e28ec482b30bb476b87911d9a06bc06180c1087610dc7708ed504ba3db401e8ee302b201d403b8ecf0dca3b62176c2ed10cd511e033800907d9217e207885e85db0bb476d81c11d9212049f6d2f51bbd4d8e2468ed7092212247718ed9073a0e0a93cd27900d94aae1a7946c92f71e44766825d039e3b7c219806d0f5a4abc0e581c71d8a3b1c27a92ab12f54d2e3c88ecd00b606bc954933780e623ba7b6c25d059e3db299ad363052524062188900a55b072c0e394fd1d89353e329824c9203120c0ac48ef838e3b1a433c1cb1d8920262d184e88f230304a8192a48cbb21cc00394a08caf018ca6580c705aa539c768461988fa1e4476d432d805a532c0e58d3b05be083c10682031e863b2c16c847d0076098c276832d1dae4fb4956432d8c6a108419642ed8a0204760e78ede8047082c767807504063b2c76282ed05be140476f81cf09da07e431880230c323b6408e8eda8c33082c10682df039e0dc42c3838e80473b2c76285011dbe07e40148023018e125476d8ed91bbe04761c6805d00761f3c4048867023a1e4a176c20b1d9e080c76584ed006200a401182cd1dc60bb46c78edf0a023b5c32f86178936102a176c2cd1dc60b1476882ed26690b660e5812e85a713e40908edd0366050c76442b9819a240205ec47f07161142015c2e30706126c01580c6816f3b140dd8edf036e3b1c31882d51da20b8c7718741018a02f405b8d3b0a5e0ffc15c94ef1db21a9ca788ecb239600cc07388f929ce3b8215cc0bd016e34ec301934a852f18c476e82c300a6377c765842f28be1eb494e82971d9e0b647668255288d0a5e765863104d6545476682d31da20ae414b825f15590bb66ef865f1dae1934770803b0842098c03587ad0f6a185c41d8ed1058a0a5c17646179db6185c24084851dae197c7714617819a3b2476d80af007618c403a8d3b0c2e3b5c20d8d4f00d613b43d987ff0c32028c1668ee30cae19744778ec50a023b7c4d5836b03b523be09780e3266d186602b88ef10e63b140d890531d8d185e0668ec91db602cc01d805700ea197c3298ee31dc20b3421888ef10e601ac76281b52a2618c410b87ad0f6a1edc94e88c11106545476686531dc2098c21886850c32185c7b28edcaa2b07f41658255048950ee76d80af1a7611fc2408483090a3b6476b8edf1dc6148ca1d9440a66b377c0668ec91db602c499a8ecd2a32545412655199bbe3b6c0668ec9266a3b34058951b1dae5464126551b9bbe3b6c20d824328bd54666ef80cd1d9200c40598405081a517c3d987ff1cc6545e1b5907aaa2b34ec23f848109063b6476b8edf0a42510299ac075059609544778483090a3b4c76f8ee324cf0dcc4d542eb858a0a5c17592672669541627685012a09541ea838ddeaa27148c76f551189064a5aa87c1cf0d6a533ea6785d0aa1b1a7c149550b826e3b4a87dc0a5090211fc24184851dae3b6476f8ee300fe510483b90fb1da144761cd911caa0f5404768825f007601ac3db88832a0d542609c8edcaa0f11f42505505825e3b12a81c203041a0c72a80c41b1bbd1b9635a86e4a7cf0b349f354ff85620c721d1c495074553f66eb8ec6a86b01d4a1a54fb9d9e53e65268ec6a9ef) (q (ReplayFast.packedGroup 6 0x61c7668ed31bbe028c0948631014204740e2806904ef0fa4768406980323b146ef80a3025218c405080d1005e0964219849b101e476c09184ed0806103413b80688867028405181290c62377c12c94351d9e3b8ca74843300e60daca7c4433a9d20bc40069161106d071616a82db1da23b3c12c9434830f00b495340a39bbe028c23e8129004e00b408e81c50162061c770826504ba3b446938ecc838b4a94766825d1dc2061e32581868147028c052847d025218c400c8ec501420344017806d081a100c276812323b6203c766865f030f53b477140a3814a11f409480191d8a034401087ad255e4a7409184ed1db6121424190fb1dc63b7c051864b1d9a3b8412e81871da6499c0674187825218c4010811d25a24af476741299db600bc0948405081a00647628021004e377c0c380a503663b246a18ed1038a10e437241c59bbe10342904187805e04a420580191bbe101420684ed1d8a0344091818723b612143d98ee301464d240368ecd1daa097475c8ee0830f00bc0948405081a102c27680191d8a0284068812310d2476c001891e8253006476280a101a211f424c84931dbe3b640dd807710d23b6c00c8ec500b211f424c8edf037602842498ed900ee21cc3d6802f09da13d42038edd086e3b549a48dde814700b424289b71dc50066051801901cb0b8c77140198146006416a8ed080330394071802d1a76006476681291dae0bdc127412980323b346ef848f005a038c07281291da6038476381c500e60284016824f0c623cb43cb41299a760994770824f0ca2191a00cc3ed030e3b7c2488ddf038a016c0708ec700e602843e6926b02523b5c32e80188253071402d80e11d8e01cc05092cd25de028c0628128859f10cc76e4129805e04a4036840d0805061ea76805b038a028c0708ec700e6039407180a1005e1f3493580c501620b6c76781ff0032061c76b41c58146031405880e11d8e0394071802f0042009c0dc81b11dbe3b246c78d4305be3b8c6ef8ed11d9a061c76b94f31db5061e08e8d3b0cae148c77091d50815028e0708ec701ca038c01780271a760b3c25a8ee30f463b5c0e28ec905723b4405181b91dbe148c20594e723aa3b82051c0270042047416780c7038a3b2497284b51dc60ae476884850f22028c76680e11d8e01cc0c394e8838b12d477194ed0f8d061e3d18ed7030e3b6425a8ee3059e028c76680e11d8e01cc07180a10c6218dca208ee123ca35ec76f8ed51db607146ef47c781c23b1c0d8807301420b3c0518ecd00b609c444187a31dae061c76c80e3005e1f1c3189441080a47942068edf11ca3b6a3e3c0a31d9a016c0708ec700e6028408e82cf0f9a22a43e58d91030e3b6425a8ee301a200bc1b4833702be159ca7584688f4712d47718791004e008408e82cf018e028c76680e11d8e028431d848f0f8e3b240d887a28f8f4b942bcd501126a377a0c3c4b51dc6122c08e80a31d9a016c0708ec700e6038c05080d10af23b5c0c391e506d23b7c19b81b9252235ca0c3c4b51dc6122c225811d059e028c76680e11d8e039405080d1030e533c76f4579896a3b8c0518ecd0c761f1a25ac11d01c203940718d3b0af212d4729871e896b0b3c08e80e101c615e43f68ed90f22009c0108ec7014203441c7836906ce0cdc1b591fd1da20bc441a929b1ae63b7c29284b48fdb1ad41c74579859e039407180e1005e34ec9c386310caa3b5c3e38ed90cb211a42bc93f28f8f1e440138021023a0b3c06380a31d9a038476380a1090e1e8c0d88ec925ca54043cf8dde8f473d4c7c6418780b601cc0dc87cb1b22061a3c8c0270042047416780c701463b346ef82591da23b4c1b9907a8d673b441f6c2591bbd0b3e0518ecd00b60384763807301c6028423e82cf07da3b5c3c894f71da23b4c1a68e5a87db0fb40518ecd059e3b3c0ff80e11d8e028406884990926126c76f8ed91dc606e42b686a71b160cdc6ef82591da6396c76843ed81463b341678ecf01c23b1c07283ed1dae1264249849b1dbe164476c8ee3037215b435386b316390fb676d80a31d9a0b3c767847d00b60384763807301420fb43c8cee3093a125c76f8ed90d7f06e42b687c687db07fc23e80e11d8e028400c863b102650d443781b90d7e3b7c1c684951db10b3e23e80a1059e192476942cf88fa028c766805b01c23b1c03980e301421f2c3e682711b2222a443c82cf1dc60fb42498ed70c7653dc76894eb005a53fc14646bf8fba377a1f6c0e11d8e01cc050847d01463b3402d87cb1b2209c443c82cf1dc64b3496480d1005a3b643598293066e35cc76f84991dae18ec1c68f5307d91ace76c847d00e6028402d827110f21a7c359856d1dbe126476b838d08a11ace23e8452859f11f4068802d0936127424b8ed71dbe3b642b68d73071a0b3a330c25d1bbd1966234859f0b150bde32c86610e3d0b3e22a83372a19028605082c3014700b495240a185860084013802d023a3b3416382cb1da23b3c05080a31aa60a32051cecd05963b3c17b8349005e009c010801b205e02841678ee3005a047469d86b301463b7c25a84c31c5e149407544b5aa1e131c2e840a39d9a0b2c76782cf1dc61ad476c869f05ee0d2476383371bbe029c05180d1005e15b46b987e90fda4bbc43c88ab08aa16ec004838d09da3b5c803840d00cd0bde76682c71da2) (ReplayFast.packedGroup 6 0x4af476780b701ca1eb494e92d10c6251046c3847481cb02dc76d80191dae377c17680611d9a09640cb806d1daa10341ca8402816f3b6c00c8ed700c6377c17680611d9a096408e92bd1d9e039431892d1253a1eb405b8519253e3b7205bcddf05da018476682591db6047400c8ed700c64af476780e50c624b4494e87ad032e3b541fd81c51d8a06dc0dd8ec71dbe01ec28d8511018e0a5c05b40e5838a3b6c00c8ed700c6377c17680611d9a096408e811b1d8a06dc0dd8ec71dbe01ec2888d8f1dba3b8c217865700da3b846bd80e482373b6c02f80191dae018476682ed1bbe146476e842f023650120e2c1c51d9e006476b8063023a4af46ef805705da018476682c700323b5c2498ed904b2126476f933f10660bc41b580c504f304741b341c59db6017c00c8ed705da018476682c71bbe096402b811d00ea50d4966863125de065c76a8395038a26e481a84051db23b8c06286a724b60dac6d241c59bbe0bb40308ecd081a046a0cbc03d084e01aa0abc1b31d91017e76d805f1dbe006476b8063090a11fc7718ed900fe363a02fc4831db5006676d83d705da018476682c71bbe096408e94f30032106c2408ee30f3e18e477081571d9e01f416e80c700be3b140cb89190389055e0308ecd1bbe0bb412c82c70902106c3cf86391dc218c4a798ee307ae00640ff82e3051e065c7628f4300f601fc7638ed9071a4e1c08d869f103e21dc13c815708a9065e00a811d1a7606dc0dd81b31d8e3b7c76486e70ef2065c1c0c57b02e50a3e0308ecd00ea12046ef841b05da0b1c12c81c580ae0a3a030c2df00c104a6189911c80c3018476d411f87023b4a030c06105da0b9408e811f1dc2532c06383ed02523b5c0e2824c87db3b8417682e507da3b5c32f86f287db18c46ef843105da3e6c77184971db21f3c43787b728c5047e1768ddf023e3b5c1f686310c9a3b8c164843308d6097c8d7446b9bbe09dc01a8009007a00ec3ee8ed51d9621b4313820310761b3411844338902377c20d824287db047c76b82ed023a09340e293e2823f194c08f8653023a126c9f143818c3206ec76242d3807a109c7c742cf85a2507213bc41b00d509b60338ddf00764944765420d85924b320fdc7890ddd061e7669503254d01a624081b3082e13e4034800f1e1d01a620b81b309f2048200cced71d9a0b1c02e847d002a0474a7a8ee3092e127476c8edf00ee0e34a808187036a06ec7648ec500d2377c00c89cc838b0b9410195071d95061e96692c92a0a0faa094ced10936124c7718ed9049a080c1058ecb1d9e0984136411f841a353a08dc2591b81039676a803d085e14d412c8f8f1db2039422489b881cb1edc3da883b04b20b1c08e8493137251046bd8ed50a4e3b7c2918ec505e20dac1b3803d0f5a4a743d7842f04b20b1c02b82db05c63b3c77180751ab61214439947b023621c2051c5fd0c5902861ca8eb880d313cca844021836a4cfa00ac0691dae240c76d801502523b2200ac1fb00d23b5ca808ddf002a006643787b700d900560348ed7030e3b34a8080270042047c77182cf1dbe41dc76881fb1bbe3ec431880191d8a028402c80a301ca07146cc89cd07d63b6400a83891daa11ac1c041fb823e3b8c0c38ecd059e3b7c010802702523b2483b86b28253039408f8ee3038a028c00c8ec5014203440a9411f814601a476b80191d8a3b6c08f93ed1d91047e09480e5059e3b7c010811f1da23b6c05181871d9a02840348ed70c76009c99383792a02377c24a93b51a8a095476c886d1d9622a415888ef0dad04a676d80691dae061c76680a10af1047e0348ed7030e53dc76640a380d23b5c00c8ec509f23b7427681871d9a0b3c76f81291d8e034405181b3023e3b242ec84331bbe0fa47718ed90c760e3476d87dd10d6476c1698ed28147061c76680691dae028c16a82e31da253dc77140a389da12d400c8ec5030e3b340518ed300d23b5c02c80a1023a4b34977852103f60fb413b41fb830e3b340948ec700323b1402c80a1005a50d441c8ecf03f60d245028a4d1d964c6414a836b24ba3b42290c23b07c601b46ef40a389da028c00c8ec5014203443cd84b5859e3b7c0948ec70042009c08e80771db212542c38371018d028e1678edf02523b1c08e80c5014601dc76c848f8b0e1742051c01901463b12219c49d1a7d0fa624a91bc859f00b416792a71d990b3e16782ed8f823b420e2c1291d8e00bc016807500ee3b3c0e28ed8859f006476281bb00d23b5c28080a101a20bb47718869005a01d403b8ecf1db20b3c35a947485db01a4a7b8ed6859f04a41a48ec6838b125c35a829302de11a2094c0691dae006476280a100e604a476f848d26d504a60348ed71206009c0728021023a071406380191d8a06dc039814f00b20284068802f00364d3494d8369066e40bc0af80eb0ace04a20e2c1c51dc6006476281b700e601a476b8059014211f424b849d04e23b6476f8edb10de0e34280950107d5039607281c5830e3b340348ed7059e0b540348ed7030e3b340e282cfa9ee3b420e2c2ed1da504a6261837081d30dac4d540a381a202843cd40699bbe04a431880191d8a02840178021004e34ec0c38ecd1da601a40dd81b3036e3b7c7648ec709320dd407380e9149a350c7678ed103fe0964122929d0f5a01b4206840311f214441678ee080d3))) (q (ReplayFast.packedGroup 6 0x4c8c9ac45e78f1216942f34d45879a3f4a1f8c67b0476432a120c6931fbd049601b80650f5a4abc432807100ae06ec24682210a024aa4009812504820fc26a1c6c10d8a2d8a69fc5f3279534ee39187251921349e3018607052532a62fe80ad14e70f148ec4a4da9361bda502c07525ed27ee02894c4919f0a2410a488b8d2a18aa3aac3330eaa4e3c5b44755966e474c5a283030f06043c5b380ed0eaa12a439d83190e2e1c443ae875b0a6a1a543478b6d16de17bc467888b09aa26de2c991f485bf510c1a682df1367071c1b3495f8662256e18c87110eb91d564ad895f0e462db43928b67021e1d524d5d22b064d25ee18188dc926b085c989491f897e425248cc705064d242e24084a08dfb17b437e911f0d71240e0f68719287124062a8936c91df07342e748959ac21af243cc78b24c521de24092f490e306cc0eb486d8d8245220d2c5fd03da028c6b5820500960ad40d242e18c9a0b82433c3c50c5d20e691f890d1092226c8ae833c906f20dc513834f144920de1aa8351149120d61ac835716b920ce1ac835316a5148624a85209037018c9a148138fce100a407c02d00623dfc1ea480188f6167c23484748fdb1a5c7f947d38d2e18aa3e7c32f27711f364d892f100cd1f2606a87d28f8f122496547c1815602d40fb47a381be39fa3cfc6ab27160cea3cdd03122e91e5e06d8172837b036c0de81728f231f9c203437784560ddc94a831c8eab16a41e68ea88dcb131c26291a88d9b1e2493146b38a9e359a330c6bd08da0afa32fc70b1f4d09b6136867d1e5d0a46018828b05220b7411f465d8c1607b232bc02d003608c2329c3531add192614182be8c8f08bc8eb463b8d82436228dc1110a35186636c891a8c0b1e2c17c86f680871b7402145d3a5da0c722c0c3cf01ed15ee3bb847a8af318141ff86628a4f0feca084521872e11a228dc22923ad143e2d185ea89c707cc77444b786ae0d3c52844b58b3229ca235c07f092a4c9222ac1c9218910ce03882c505364b7a1f6c2cb28690fa625b908c86fb151c890437787820f4c271928e81ff0c3407f920286e70f0ca35435f8d9224aa196c32909ea48c2176c26f06060d4419d42eba6a2053c8719068852f19fc586428f8d923d141b64279a7322c02136c67d0c41098e1aa8d6c84a30a0c35e424b86ee0d9a11cc033046f182c14481ed88c21af20e2c229022e0c720d2c099016247c414641879536166466d4179806646141de85e282af416c66d411f8eee11ca08ec2e32651046e82282fe81cb036c6dc40b78eee06b2046c1c70349017e23a91e30b3e11ea011c04d02c1006622d8f3a800f001c0c3401586924cec50281790b420232003ced3000e0b1c7688373003202c413c40078032001c00a92e50906121476f8ee3294e3b4a00ac015019e006200ac00729da3b6c77184831dbe499c7694007800e3b3400a805f1d8a00640588ddf254a09449298ecb04be098c7688ee1019a194c76d8ec91dae008c97a401580be3b1407281570032039411b87ad1036017c76281b71d8e001c76680b702363b440588ddf002a04740e28ecf023e46ba0e2d33b03da293208fc1fd05d503960038ecd016e377c02b92a9007646ba05bc0190162005408e8d3b00ea01dc0398ecf1db23b1c1058349267628140bc8581011a0df41af4007816e047c76880e506d6529405b8ddf00ca08dc001800681cb047c76880b700be3b1400c8ddf01ca001c0dd81b31dbe3b2497282370f6e220c0e28ed729e626ac77141c58032017c76281b31d924b94250801900be3b140d98ec925ca06ec76f8ddf084e10bc0e28ed4846f006402f8ec503663b2497281bb1dbe377c9a4806d1daa54042178ed7038b23f476e4007823e3b4405b805f1d8a00640598ddf00ae21cc96692a9258e1eb4979800709da01b4122840d07c618c42048ed6823f02dc769837301ca046e02f8ec50032033476481b31db602cc6ef805710e64aa43d68005007a01b494f88691daa106c76e84ed1eca3b5a05bc05f1d8a00640598ddf00ae096433082551da23b847658ed3019a0dcc76d8ec90366039443992cd0f5a4b249a480b71daa0024002879b10d208ec27687dd1dae0e5448540e580ea01cca7d40b7803202cc6ef934900ce3b54217841b0c4e014c76e8ed711b2151c7b240618bb20fa202fc05f00c202dc76688010e82039205bc01900be0334764806102363b5c2918edf036a3b6c24185191dba377c2178755016e015c08f823707f62bd45e489b3038908de5918bf10312071611b8872823f006402f80cd1d923b6c030811b1dae146476e85230eaa3b7c05b8ddf00ae18c41968ed9004208e41208ac4823702dc432805f1db601842768ddf083612046a283ef1dc618e43748ee081cb02dc432801900be3b6c03084ed0162377c69d88010c624ff428f8ed728764b3a05bc05f00c234ec05b8ecd10021d040728edd0a1e491412540e59bbe017c05b8ecd0f5a3b6c217826c816f22543d6805f1db601842768ddf016e097412a8ee11d963b4c09d8edd085e019c9a4853f006a3b5426585d30c4e3b3c46c82cb1dae120432487c8816f3b6c0308ddf253e3b7428c8ed7083601b202fc05f1da1018600a811d025d017e00c82e52a16033a00cc0191dae017c0e280610932047c76f406180323b5c6ef82ed00c23b3412c811d00c6) (q (ReplayFast.packedGroup 6 0x184430786151d914d2e39684a91fe21d1c475888712f6184ca174f6f9ede1bfc6b75345820e27ca9a1c67f15a14cfe9d18c1ca67b112ca3b5005812e43c40d5844b20094cd609393298132007c8e34b718d8a1b045b844b58b2a12d2992c26b0d7120c64189466a643025c15f4831906222e298dc35127c94c36181872f11a54c2633f867115f1484e00b85fd08c21af4a228289260a391490983d10dce3a1a11cc3cf04714c1600b943902de42542308349112a1aec6c7808b1c094bde024804b23ad362624e8d88a5eb059ca1c52f1821e475a11cc017287205bc11c4d61802e3582972c53524ca455a969c5011931249e28d892686bf09ac1af5093821e4992761c03d1d85249e00b8927212609fc7224845877a211282fc01702224c124d4c017012e0afc94e82f305f616b44f981ab1bf648ec22d845920be475c4d4505f805a09fc82f52cf8f161bda790c71d1e414b2e3c692d29ad716bc6b552a7a54e0c72808c11520221c742f14cc986a633222b8c3530ae14b1e2cd86cca55b1b2c70552618b3a4982954c85b27314a9e38e84e892ef0d544bb9182a53f1cbc8b0529d812e0b023d2c7a5230d49ae2cc926a8c2318447b75295822a4edc2f152918b32458a947c7890de949f69849042a4f312a4a3c50f58d8243d2938d4450e324252935c539285d495e12f8e70a48b043c9e74017802e495c3fd523785120d3290ac71f069651628b5c35106a628e275ed24524d64854186871d246e043c8cf832f0b5213a40298033137636da20ec41d1d7a346c3408cbc9d7b19ec33a8cb8883b2bf45968673165d03ce20e8ebd01e645aa922d26b242a0c3438e9237021e467c11492449c3f387c0a250a98e361c4438b871d0cd242a4a69526b865e485c9cb526780a636da92ec35106a628a292dc6b70d7a0b74a2c4ee985b63ba2753c0c506d1107620e8ea71d6128ee59983591475491676a8032a46f0c2c90a4753879a16a43a952338cea45e281fc601040618aa7e5cb830a722dda71bd1552276123489d903f229a3f2c71b8e9aa2071a9c8814dfb80f637ea8a9cee722a520c64188edea3c347849185173890a124424591729e1f51941ea47c394ba055462441218f86128a007cf0f001e0482915c15522214886391872519bd1f0e3e18086a43b01d403880771e25481e8c284e898af12c462b51e58eca1c7c722c4c723c91ace35984c11c8947962628032a38714e458651bd86ae47228d7c5eb03861782139c1ff059609ca7cfc1b1036e3e7a8c7c60b05021ae28bad279024545b614182bca2c31c8498d515f82de131c075515da37e449a48ec07d1239434603990d0a2b313d41c0402188fe008494945f5838e17d2132c26528623d1a8a4c38503e20472894d187231e39ba890c53d16d505c61b0902f2121043601f829b01aa060c90340bb82e2043405d859f1dc24bb288fc3b71d71447603a82c52599356676d8d59139943ee3c485a50dee11dc0658126845b1a5c11682250775438e141892aa1c31c4438d8664824f11dc0938472a1b344a45cf86c31a3943361408214a18b423438c910ea0b715641b950578ab24ad24d5c9ab06dd2086410919aa09f4c049c0919aa0831c8c870501b8db23d5a7f0c54f028d3f7e39586790e913f6e53c867914250d961b282d5261908b611686289f6309f435d4f8f8d8235ca7c6cf8f1f193e6e135906a9f1f19fc3418c4c9f1b3f6c574422da06208b431745718b3205542558571260120e60aa859710712366029862711b13e2e3228d7a9d5f150c757939e867b1c0419e4f838e563e0a7aad18d265d14ae25f852a9ea731642cc8a649e8b1a8c1394f2f99aa1b0466c4d4f9a9e4142714ce2918f914ae29585889e5b16f46f8452b897e0d0477a852a9e431c442974eaf9e4a16f47574ee98e221c5c38e93348a0f4c0419d838124fa4b420bbc0e305b10436073817680c70c2c03140b9896216cc28340638ab2151c0318403017203f420180b90e3a018c2c092ec81fb03f408680329dc706c4a634d3f8e6234fa359c7410d6527c60d889f09d4f10647534ee188ba52f276fc6c324e13b7612c933c9db7121ca134d6b8f1a35aa32fc5a50cbd217e240885e8af31d042bc4ed9856a48ca76bc68f1e413b562d4915e8b7f166c2df4ed385f20aea035c03700d5387e16a8e1e9da31d04a0a49d389e6274a767c59d203506f60c981bc9d9b1b048b64ecb861e4102764c725275d3b1e24a87d497f748fc5fd4e0b8d82382a3c0c6c10f0139363608e4c8a1706cc2854d7d88fa35f2762c10923850cf61a7833c9d73167c9a24d638b4a358a463c6c1118d3aa63c192208b4316849f04b298cfa2ca2752cdc508ed0bde24989b91b8a143417b88f9207511562c384549d47013c91b4381836e51720cdc1c901b6066c1c04e838b0e471a73fc2dd0d6a3faa72dce5b1d4a107c20b84111d45396e7f08e5b0852108c7554e5ba2b210bc74f4e539eaa44d26f8c7891f15257e3c3895e9bbf4c84310437d821e0df2320c67b0c81374e340873b07c617bc11d863e9b831e2c17e8db98d2e1bda349c6932789357e6af87ca8c831cec1f186409b4b0c0446e44e58f1a169c2f543b9877213926ccc557243933262cb8155199136466e284729b171d041fd8e829ae71c846f84d6b8b4e528a6b3c5ef2199356e1ac88da9a9f) (ReplayFast.packedGroup 6 0x14d46568a750bca16bc41c90928bcb0c0c29a872f0bca4c0442588511092210448a93f3065a32622f2c14f02aa0f7c65145c3a6aa414460b88eb11d22124a0e930114ea0554651452b8a0e4d543c485a30a5614d447f85c314ba37c42d7883918923abc08792e48b870c0c29a85a30f121cbc3e185c3114a07442f285af281e1dfc338867f121a243c424884128fa4c041938181178e35b4360880a8b870c0c29a872f0b8607442f285af281e1dfc7ca86710cfe243448788f7109221040eb947d064e4b2c3fe45c3860614d439784d71f92170c9b889ab0cde19c42d786c9023213d41198a7922ba29c23e1cf45108e508c75d452b8f124d54828906911d623a42d788491046507498087c320d216bc2d187890a55208e2d1935517fe14ae704855724f5141e5d38bb31792141c29a852b1e8a4d62295c855231a208c91f4507a0d2353c2d781d11792155c3c485a30bc90a762729355053a14d4295850727463b9c6568a75191e166492186c119624b444288849122a4352968d47d260209ac0a781551206328a921c72124024b6c2d793f28a0f14d49aa88ff0a0e490c96891571be23cb42d7883918914b4629a8f45114b0c0c397836f09ae3f242e19371108e26ac42b86710cfe124427a88f702aa21242dd947d114a4b2e97992d0a48714d46488c4d0a72326c7a283030e5e135c7e485c326e226ac33786370b5e1b2408c823322ba32d2283c53514de29dc52e85390a0e3d160e88f258f1250ea283c3030e5e0dbc26b93711356215c338867f1092141a47fc78926aa2ffc47f81d128752f1e3c487211ae622b48d5866f121a0b949218e6e91ff208c7e4452b853a14d42729355174e28fc5e18bc90a7214ac5e38839104716bc6f8429d89ca4d54965872f10461d2c47588e91092221c41e90691c62124460b8303260251f49bd832b064e01cc0db80d703fe0b2c14e8f251c1223fc0be818102a648246474f258e5e1d2c475872114ba3d4c62286531ada18447a2930f0701208e965872f26aa41448348e3111d623a447a85af0922212441e885b28ba0c0c980947d26f60cac19381b703fe0b2c14e8f251c1223fc1b6818126be194c6b688231e893c960a7872114ba31140aa8599189218447928c46853b414447a885b20d238c424888eb192229dc6268f5106da1a8c14e8a04a8bb4d545ff8e0903a2179aa1dc5a50bd54b2e5d38bb320d2353c2d781d10bce2f226a5c1ef2596352c0e785e689cb0d842728535268707a4083832f029913961b0934309ca0c0c9bd811903d2041c197814489cb139460b534389ca2f226b5c3511ad913961b084e50f160422272c361287635ac272830326f60464083832f1c3e4b2a6b5cc1928ba4d0c6b5545d83de50c4834543b86c22f2c0f78abd0cfe50c4a075435994616cc64c50d5a1aa4fce181872f107e23ac48689c10652486477c877d0466046433793f3195d50ce33f8af491ff0c0c8c389ff11fe44a29b7c09726dd50c62d785e6a84f4914659541da31a4ba491885af283a4c02a11cfc9108e16bca0ec14f07bd4dfe0aa859726fd4ecea2193f8a4cb025c9324d3b86061cd465c8c971a7612ac2ca91a1115a238c2f8890d25d232fca3e826b0df939f63c693b28a5714d449f8bc50b363c942de8e7d0a563bd41ce853087db0c0c3949129230e382447588e913fe06d4424883d092251f41f6832691ff3824475849126f62124980947d059a23faa0ac6c90b5e49c2272c53509c950160f49344a7db1d8c8cb53258d924c92272c1ef09c935ae29a93a31ad6503a802c5ad20093aee75d8ca4896b12d49f68a6ea7e71b248ae5207a40e29ba9f6c5990b2e32329f2c7e711f14f8e91991e8a7b319e465a4fbb84de3eea9e7c8af11863eea9e5d18509cd424e8498ca2a76f03ac2c0803289d313a495384bd097608a41118032a6ab538c9aa8bfea75f50cc18d822904461c7476a9380a36302c48d852658b56499427384bd248d3ed66f68e77053e395a772cee51f4a0a7c7da41798b56025c0d581630fd6146c8eb822302f1366613792aa8b0b0c4c93341098b563664084855703d617942c281a6a46705cc3cb865723ad481e53e853914e1206610d880505d222e440c9232802f005c903491d802e24726fdc0171bf5479600b91e49c8b005c72246b3802e1aca8a4c01722913af600b8ebc9d47005c75140fd802e03f2116c017045905c600b8170949b005c5264895802e22521bbc01706ed174e00b85d28dcb005c372479b802e1e6a235c01708d5203e00b880e8f47005c3d143db802e0f6a448c0171121010e00b80428057005c0154023802e008a094c0170251468e00b91a2823b005c08e4179802e05e29c5c017297140c600b90309c2b005c70a4e2f802e38ba9c0c017284541de00b90769bfb005c6fe41e7802e079a0b0c01702c10c8e00b832283bb005c0ee4d97802e365a926c01724994bb600b92ec9927005c649502f802e40ba7bfc0171efd0eee00b83baa6db005c9ec4d57802e355a993c017264d4af600b92bc9aa7005c6a94f71802e3dc26c7c0171b1d47f600b91fc8b97005c2e551a9802e46a28d6c0172359031e00b80c68067005c0195185802e46128c4c01723114dae6b090029f871cb429c8fc2a6c7538452e835916a94d561a7835314b94d2e2cc8a748c231cb425483032696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d1433e867f16e208cc4f787290e422ab45788fad142616647e18d5a8af312d46b742858fea0a143a294cb0cde2af43688233179649ec6269051225223d4364885b0af22f441ab8c1d14ed2f4689486c906da0b94656894d8f121bc2368c683050a2af414a8631299619bc93d8a7d129a253c5958f8d26be44a483486c90da215e45e88357143a3076083851b23ae088c6fe4bd1a30e23d442d9129092238241b681b525bd2af63a2867d0cfe08cc93d87671f1a2bc455e8afb230e1b0447588231426087c57a4a7d958e1a0c5e54a298d9e229a332c3db0cc90a1614287f58a6a28fc5e842858cde1d14142925326e23b4432b874129961fd41198767061223cc8f48f8d038e4144718836711d623d436482d510b6199451487190c0e0f6c751804b183a37a23fac6830cfa1fd2479c32f06ba365c0f88c928feb2c842a68a3e850b1ca43a094cb0cde380c1b08f8d20f61d9c18491d701f6041c08583db0fea4e7c10a82850cca0bfc36488f31c621df453e937b12194e7e16f8360936726cc1a64e03a33e4c4c085934a983b00940f58c1c9bd319bc9bd867f1bd2380c5b68a77030a4bea9bdcaf715e2284c5b88822a6bf1d14119868314fa2b649af834f07d94dc636f84010ccd4d7e55e867d158d4d2ea65866f21520ffc976533f845618ba994cb770b2a2e220f3c09108ed06b60f381aca01317eca08839520113f3653983c50bfe3f32987c3cd0c514c367228588a183110ca2090c1221211d40598098a6131b0c6b752e5a30a4b9221fd1e3087d151e2ff8546a387470c58052e581fa48f2924c66f2135379e92487fa85a30a341688de6a5a3532c33783bb206218a293fcc650a723162542ca8514fd462e8f1851123153f3623a8801276a3f32872c09925ae43928b1d4cb0cde49fa50bd163142d49fe0199031281129be537868314293e464008f9108e949ee3378604a4bb532c33787539f2e0f343a986290a8f180407e43e98a8e0fa2591c6830cef19dc59152438166030c0fb523f8b461e240f59448a32b0d541ab8a32a2bb1d9c3fd4ef38f1207ec77990faa1ab2d7c1a88c08a1273cac0934fd18d8a236a646c55f147d320688d8fd09687320433c8ae8906f20dc646835306b22d0a805c031003e08c27e8cfd116413f667ec8cfe9fa319e46884b2996524c2459493d915ed3eb65b48c9f15e6446464d4ad995b22b42287c55703ea143a7d3c4b90b3a0632331c6df0802198a7cac78b299619bc8fe9499018d3d1699490fa9e5702bc8054ebb86ae293a757ca1b0cfe2a522e8c5cf0ba2031c3c4855f03e623fa6f5c45d006527fe337878913fe1b7c3774297852e2c0433f8cd4852f3cc429c829693ff532c33787890abe138c3778deb13fd353e029805123ad352e29a8a3e9a77155c51f4cbd8b5212ec8c280fd079e13aa65cc5cf0392163a655c6830cfa2c82651c59f1c0a16240458e449933199c332849924fd325e53e8c970cfe326c29c8c90992f2bcc29c8af095b319f456c4c8d86ae20da616c5951859307682f81ac97a329f4581d433195929f6341867d0a7a2c0a51fc789299619bc51f4a4ba40a17aa51fcdf1149a3c92514c7770de127fe37080c69357073c0634951821e416a493c2e92665243e3c681f51ac523fe2cd85ea91ef165c91548d38b32165454648a58d9238c241cc599152920967378fad06d9208e1ab8f508feb1e8c7e844c1898222423e1c46704a1194e18493128c23519c307c3a9042e40422f2c3090a36439c0b1936a8b87085c89144fd82ce0c2449381cf212104261198bd10212170c27e8cb28bc31e2ca1544fd9972307427e8a7d0bc232ac3b288888bc30d4c2cb81552602213c3fa85e1222232822f0d39f01da179227eca7d192e13f41a983030e461cd40aa84ab2602212c42788d3113e17bc2f885e11f41170e11985c31965178665e933d197d170e084832f1a95042611981091965162e230923a8a5708a40194109846632e43c4858b18a630741a7872317a2042453e937f0a5632aca138c968b171b049f68cbe8a5716641a787230e6a46f496e850783a250c2084c7890466314c60e8bd10b4e498c65f810919721b041a78d3b09fb433c655429d8f123caa119c29d1d7a08ca1a0c5a30a861782119c5c3053a1e2c2728233068213f42958cad191e141ca158ca28a0f0d4c39084ab02aa4dfc980884b11da4c34307921889fb14d4283933e868314d42838a748467170c397829d09ca414447588e9109220f43e18823060627fc1a98e3126f60c9c980947d02a208cc6568341096b4d2c647434183fe12440dd872f0e42194c6b586c104e64f9c40f85ef257225ec27e812284674144475884906a651f4135930102aa053c18188e9107a1cbc193823313fe38c4248937b037616bc8c68721107212d42cd83410b1a162c6e284a70e1e1c644bd91950bde17c437e8cba896b0d4c3978721096a32343298d6b0c221b0413985bb1156209241ccebb0eca166c7d3482389ca0a742e187c320a223ac60c8c110b32202c5a28951182d202e1ac8d6c8f8741444758a77149638c43648df710924974514930128fa09bc6b6814f04d629ec48184b48bcb51340c545c3853a13945e58ebd179228fc5e185990e522e9c3c5852b0ca61b049f68bce8a5714d4283c1f51e490a762729355053a141c29585c3182e) (q (ReplayFast.packedGroup 6 0x29de7e688670887012c8724413822e0894a65866f19020cbc9de822f044e2ac49684233a5ae11d208bc225022e3f0411284130cde08cc29a843e8467104c08b82250e5208cc3a588f510b623a48c688eb109200949fd877d14ee1b2422194e506d9104e2098e3f0449104e08b82251f82089420985350cde41f414b4413844a045c7e08413022e0094119876f0cde38c482888eb11ea212442d828f14ef2b3c55f8bbb05da31f2537c1cb039e14ca209c11708263f04112411186320c7c08892ec932f417c18e4811a0be4bb418d45d1839e072c29844e589ca0d541a78b3289cb2e941a88b34882708cc1128e3f022e00942098443159e0d44272444386aa0d3c55d4413844a38fc4ff8abf0d861b146894233932e045a0f2c41317a9045e2e88593044a0794a65866f0786204423d844b08860f5c1fa91e31b9212e4930811725da026432a8f6a83cb089471f85d103ca089453785350abe1dbc3378f530f4a08ca537c22514de19fc53b4233882608ca0f2cebd0ba208943c594cb0cde3d5c37b942b0dbe0bf48fe81e5151517461128e3f0ba12bc61ab8acb86aa28c2555caab16ad1e968c388e9231a1e941728f410de52aae60082ed18bd174655585d1153e2b2c7168af1178e3aba578c355232a19fc50545d18cde17446918aab0ba208944a88b13044a19bc39489ff0de61b243be891510b62afc71493990d8a2c824ffc66f1606373c96d86c90a6a0a5c2d78d8a8ba32aac589822529964ed49438af1061242449199057160e27fc56c82d50ba12c4e1ac83570cbe19fc5af4b0f9a863e4c6414af195e22aac41b822512a22c1e172822515b20a5c6e7905111ea216c1b68d4318f12c0e390872912112bc66468224959f2b3c33f8c0895b319bc9754a9f9f9e2a7a565ca0d0cfe291255fcab50cfe2e4a555cebd15552aee554867f16992aae197866f044a1e2c7ab86df0dee0bf4a158f7d2996031c0f286c91576072c9288aab1c612af684491889577532c3378319063e42a41fa8aad82164bb20f2d0fb03ca3d7c7a285e6955719bc29a82970e820fec7468668954f2df45bc86c319b9149e3a0852694ef19bc21f8a3f107320e466a4a6f8cde28fc21f8a7d160113965af867f155510fe1e18811256a10fa119d12517ad0896119874514ee089225ac74513de02b42724225846608943378ef30466089455d8a6f24ba32bc3958679096a2ab47ed8aa7160a0d649844abb8466089455d874514ed0896a65866f165208ac112862b0c5e1c6c2ff920300a203ec0194abb957608cc3378ef2957708cc5914ab1805e4e02553c23315f619e465d4a77815a2ca2537c2331651285e64386c316c105e608a817888d3089c8c24285897a46a2119c2850cde10d42348a170e8a45741194a1788d22c0a1bfc37f1aee3a7c2128eaa94274cac74a84212269168606d909088d311a4142866f086915e65af8c8305da30221f6cc7907da30da234c2851a7632aa14ec35916bd0a16142866f21360a7414287450af214d42348a3f1dcd15e6142829d0af21d14056863114de1ca43a588f510b616849b186830cbd16862d08683188a41545b345a195c22afc1f68ad322ba2c022bcc29d050a1d1423485791a963b9a2bcc285053a11a47e983a90e8a02b42bc876f26c61a0c32f8a168af319bc2bc8789142515e6142829d08d21ca47e983a90e8a02b42d0874b0d0623ac25a8579110e50bc5b486c3193d11a678582271fa6014ca65934b08d20d822d0d4cb050a1d1478582271fa60ea40568a7d0b420c2453b84698ece3c2c7e980530bf61d0423445a18e8a0a140568a7d1fa60ea42d08a778e52421453b4a7d8b32286a53bcf6f285e2ac43618b128b4316845624663a3d2071c863465f86b20d5c555429d850a3c2ca6587210cde1e2c14e8a7d0cc62f0c53b8b67192a30449dd865e94fb492414246638f16532c337866314ef1bbc36f88f28cc70a743c582850e8a02b4390866f14ee14e43319207198e1bbc5e28b691826166436486c3292d198e33782851e161e2c11386631fa6014ca658ed1065e4e0253bc66f0f16284e45286ee853b0a14337909b14261d9c14e86830ff62c02509c29d0d060a1478593bb0f161c8455f8b07155e2b4c32fc26f060634ac7fd936488271664521416b9c8a05ac7b4429d8d0614f414e878b050a3c2c7e987450cde089c33190090cbe1e2c2b284130cb61bba331d25129324a9214ec66f0c0a0a147858fd3053a1d9c3a080530bf6532c113934b08d30e6c717429d8cde0a142fd87410cc61e2c7858fd300a60ea43a294cb015a0a742d08227269647941df846921f51686a6582850e823c2c7e9805307521d1405685fb044e4d2c8f28a8b164a1cbc2d0867d1ade1b0c55a467d86a60d4450545a19552283c56a86c306b2386a14ecacb154e2aec36183511c3650ac5614285850a325c14287290e8a19bc14e867d1426326c1198bcb24f631343a588f520d2216c2d98cad17a232943c483570b4229da509c285053a19f4341927b0c623e34587935f0ece41a42d98b2116321e24a6a467d957a0a7639487450cde19f414e823319222f2c5b68cb70d86284c53b802522521b240fd4a1386b250da3fac34f06aa2d3214ec6830cfa29f414e87670ff62c8214ec7f510920a7459047f5956e2cac1768ad88da309bc7a5467d850a) (ReplayFast.packedGroup 6 0x221c7858a5d06ee256694883d3a4120ea4076862d0e36480a1bbcc4518ba3abc5704285821e0ddc142811707a632421bbd4b5079a4982142c3770d86256407bc3cd0a0635dc14280f687a729941bbc377270a08ac6fe920313760f4c9764f5d822e1cbc530917d1ede1d1c47588b11ebe311c6338f5d18a93d7e07f8f6f022e2984397917d18f23d4c7af4f6f8e5e298407f8e29822e043c7bf917d1ede38a27bfd4b524c20ea47d48c789c53045c7148c909edf043c63c8a778eda17c47d48f190752085c2d492a694c3298407f822d0d2e38fc53b422da70a08b2530c0ff0e5e045c390874911d625447a98a611c5222b2530c72f12a23d4c93f874911d622c47b78c6718aa1f149d5946706120ea410b90f50632475c53090469edf254463c8f5324fe1cbc7afc74911d623a4390808318b129860a0859f089211cc22086912881297e11d8f8294bb29745308a5f064229a27a2c30f04fe3d061a68df90f2d300e1768c029e6350348d48df481ff03fc308d15d06c111a67e080ac81ff03fc3088745015903fe30881170e5e11a493f874711d61c8462c8c65095238fc63d85f312f6301c0838025270a08ac07f92030e360c2c1dd862c8c2311a408b872f24fe1d1c47588c511621c8462c8c6518f238a425485f12756519c4bd83a9042e301c69589ee88d311a480e917c88d311a408b872f0e8e23ac4588c790c224eaa234c3cd08d1183e8a5860f1f513bce08b872f0e9223ac8ae8e029dd300946104103a9b6431484683cd020651aa770c69710cd3b563c488249d1b0efc75c43c187823a32768c6c3222902fe05f80ac9d9708ac28143c1a52a4e841e081dc9a7f08ec69f4ebba73228c2757c5f304760f8c31f41138d2e02b2080c113020240c2755cf99253a02b437688669d3f27540b0923a9d1b496408a9267252938be01285789c5b407c6394e1b96c22a5a704d01f1625302e884844b213e39ec3658c0a9c0721245554cb78d8232da190c4a90e5e0c8265bd14b0be252ec5e3c217075234aa511c35706aa28aa284ccb7178d0c862f98e5d07c618fc19085088a8f0d5c1aa8a228a07443ca6d85470a052d3e8ae8b4e949f45745274dfda7a61e6c316871b0389160638e85808bcb35942f24b29869e413a20ecb29083902e639980b8901f00a44074df5a81a3dfa234d3a108d1149e34685268a1f1e342874de98ec636ba6eec59f1dc1372639092209b470d147744d7789763b52196c73306590bde1ce82f691b71c8c46d4d6f8ece38ba02ac05700a900560e380149ab71274a874d4b80f24e2a6a1c0291d95203e00e880e9a7706d46d1418d8b3e0632663ccc717310dde9c283768f374e143cd41dd83ba0442695d321210243c266ec78927c1331e8908b76966b2cd41ac835114b132961a98a22966b2d441a98a368f8b1f1475d8ca4947b28f41ac8b3494cb20d45324cb796b20d6453040838be2020a655ca6506a6301a652c7c51805020e254808321e9325e64b8b6306a2303264bc355069e2d4264acc9516c60d645354c9586aa0d5c51b4c9386ae0d3c52c443f8ede10fa62bc7410e36315c9764c919fe24a7c8bd4c8d87524eaa266c7210be23ea426687a098af0ffc3364c1d8eca4ddc25f88908c43085c18b8fd70c412f7e38e8ed50b012f76533859718e12f467ce8cd88b030c2c07e858125d92f1e62a8f5114c12f0e6358a6b2522317a5bccc5718a92aa608b929e8cfb19f45078359155110fe21f835716f12e961d4900496fb2a541ac8b9296cf2d9c52a835718112de6633920918b52dc601287f496db2a541ab8c7896cf0d3c1a98a668207040c25d91a888d3045480885e3045e11a25b0c6cb225116e62dc820c95831c4c3bc414d8296053416c47a78e42236c47687a71ade1cbc5604ad995b22f52543ccd70b322a5a396c35326fd10fe5409209150d0896396872f17bd05360a680d90295045e3378225022e156421f429786120a5a599c10f06390ee60e38ddc86471c7438893fd21c105a62ac84e70ab20ee407e4117844a05a408b89d5078e0edc91d866f012e16b4a6592ed1e36088c0b08811064605940a191e3088d2b6629c8bdc82d3045c3378169016202bc302836682d3045c33781690c0a2b3e06180c506cd27fe0b681cf0b19130e0b6858e852f354c1588df882d3045c11294cb045a08946468c8102d2045c93d8225098627fc36482971c6127fea1e812d061249eca65866f1aa637e413f82cf23a60c740a080fb00660fd422344c3852e19bc26182e51c621b2437944c39d5e130c1a98357159d130e14b87290e9623d442d822516660db471489fe82d3045c11294cb02d208b6116822b15d603ec18e41698cde089456c8b61190104b6114810b23ad03ae18884c3025a05a40754b618f123dda403c3fb0256073c4034b5f83e20bf406747f58fea43525a1cf3119a92cce1b68f5295d71c6c185830d08270eec8ec411795d6104c08b82250cde0f145398df50e261c6c591c70d0892153c8604aeb822e104c1128fc11901104e33781171de6104a14ed195053a299a52bcb430ce219fc5754a3594ae28d41a98b4e94af0d641a88a568cbf197c508835514152c4e5898a3506aa29a2589c35706b22d82583c16f1fb92c0e0b79104957f0c448af4abba3a60c249f14ab197261b0c68944138826045c112866f1902))) (q (ReplayFast.packedGroup 6 0x407c62e84c1112200cc25f8f4487db0c8408383ec899f1d2447588c51162133a1f6c72f135208ac1f644cf8be23ea45e3946683e715342d28f251e5a37c40f9933522cd0fb63a488eb18f222c473c93aa87cf153449843738a9a16f48f94285906e38243b38d6506121d047e98f0b0bf60e6c02982271add040e5bb89dd1dd103fe36084ce810703fc041811702060a141b9850907ce0fb2284c0ff0106040c2d2853503d6041c0d39053028d0dce190837307db1cbc1e9c74911ea216c474918d1da90dce1ab834f06e614e45274373a2ba1f42190c1eb26890a1608185350f71040e29a872f022e1d2447a885b050a0c840818fcb2732470a142c28516860f4c3978285168617c4360919d042e3ea41d489c30e8a3b9c3a488f510b623ac46288491a563c74542835710464a7c6108a8b025a475c91c80fb04fe447c01942858a6a1cbc087837328d63f5414243e786ae0d54511853914590f4e7e5916523850c867658745045a3b9a041c61107da1cbc07f81170e9223ac42486a501060f4c190883707ce52fc368935324d2060451843e78e5e1d2447591610d862ddc3618b83169612a42844321822e03fc1f686a501060f4c19083e70f1f1664397874911ea216c75d8a7c87cf020c08b83d30e5e09e63a488f510b609e45bb4321822e03fc1f686a501060f4c397874911d6221c4ac91610d862ddc4d1821717061cbc8b086c30c1a1d24474888f11e222fc40b88eb110e50bc1d48fd3156a2e542f9823b064218fc13483e70f1d268e6b291d701da042c07d84db206238ea4accaf101fd0f4e397874911ea216c47888bf11d6221c424822b1e3a10fca5f895907a608ac7858b6118510f4e11583d292b308ac60f822d1e1630445698eaf184510fe1159385025a475c07d8f310f360efc019827f1e8a0aec376942a810710fc04147c5830228aa041c08310721f1453e859922ca28c23e2cb0122ca2dda041c72f022e020c8ca84bd22c1020e397874911d223ac39086c104c64a7c1ab8a23010628b221fc117087e1f14397874911ea216c4758849107252fc8a5892f842e3c723e2c72f022e1d2447587c516ce45847978ced095230dc284c72f0e4214223e2c72f0e9223a447587210d824a7c3e880830f8910fe39781170e9223d442d8d65025a10fc3b78839151652ec8a583a9042e475c91c80fb04fe3ae4019443f825a35943978117087e085c111914b19da1cbc3a488e9231a48c482e85af19fe167c7228eff1bd6162221fc72f022e1d24475888723ae474c0768141087e45843608f2f241233b221fc72f0e9223a447588870e420d5c21f94bb075229fca3f808314e211245b08691152d23fe78d87c18e360c34185862d077e0f4401946a5822e03fc352802506c11a96083872f0e9223ac46289f3196e0744934851b186e08ac4d4451b812e16b428d91231e2a183e1118e9e8bf333542ca8cfe87a70f4ca1745099e961a944bd44eba4ee427c73d82cd20f10fb6530810f07da140ca6d85a9079a089c1178016897b1b0c5c943ed822e03fc08783ed09d6142425e81170e5e1d2447a885b1726415459044bd821e16a42758d770a12183ca3584e7079e1c7425e8b33044600cc03d8079125e1f042fc460f821e13ac284872f0e92043c6bb85a911ea216c47588490c1e0db417294d109d216049d783cf09ba04ec4dd93b70cc7053c9a98c368c1f043c6bb85a91aca485c184812d09d204ec4dd84dd276e00cc0b78ced20ba33fa284c72f0d8252ec8a5929f0752085c2c992a689d71cbc53b8b6c87db1cbc07f81170c1e0ddc5b880250e5e045c3a488f510b62d841f6837ba7322e4a1bbd3a1021e35dc2c0930b02f227cc0a1926485d73a4c74e86a71ced0a16676853b195903fe3978a67050a0dec2719157022e1d1c47588490f1203fc1bb8fd31e161a2437783a9044e08ac37092a520121c3c388865b0cc62aac1758c0316b10bae44380f5109250bc9358593144e29241758a6286ef1cbc8ab81170e8e23c445f88eb09d623fc1bb8b590d8614221bbc72f022e1d1c474888f11e222fc1bb859912b23fc49b183211625256608b86c3142e0c845aa48ff8e5e455c3a388eb110e433c4d188ff18aa31a42cc84d51cba03b4180920291ff08ac47888bf11d6221c39783770b322562271c7890abe1a5c1168d2314223df417f935709c623fc1b84a67850a29862ab87b9821e1ee438a892094231e242af86971a463df494392050fbd13ae5088d3f14d10dee1bd8c6709d6316c07f81170e5e14e43a388eb050a212453390cf18e245745b393a918110dee39781171f520a143a28a6107520dec3fd915d1b8a34dc699840f0211298639785f1022e1b048ce82170e9223ac27582850e42298418e830111ba433c4d14a618e5e17c408b86c1233a085c3a488eb09d60a142af85f10e42433c4d188dd06024e5418c49a3a08e2de2275c28501fe155c08785a309ce13ac922872f075212ec08781171f52268c5ee83cf197a26ec587829d22c126ee11185d2850b29848be80ff0e5e045c3a388f111d222fc4478f5d050a3d4c4dd8c6514ca45843618a2716ae2d54948832107523f4c50b49bb8e5e298408b917d0e8e3d7447888bf137608ac7858c691a7e2b8a52ec3a90f3526ee7ae822b01fe1cbc530811722fa1d1c47582851ea623a444788f1117e) (q (ReplayFast.packedGroup 6 0x9221f6c72f022e1d2447a885b11d220f44758849021e35dc2d489f9187613a42c0830326a63c741e78329029e088c08c9185276d0a16081808303560a1454c83ed095f166466c43ed86ae1cbc08b874911ea216c474883d231a27dc4fa8d1319b22c941f483ed01e203bc2578e6f2462502c1b682c90922074c0a98271064a214c11d86d6895f27d44fb83570e5e045c3a488f510b623a48c688eb0e4212a494883ad0c26237418287951cde48c41b684910b710fb666c8d1313ea27dc1ab872f022e1d2447a885b11d246344758887241239bc918940b06da0b2424881d304e2229c43788530956410c36b84d913a6297a1f4c1171ae50a160968d650e5e020c08b87490b52043ca6c921725e235dc11191850066139c09d8abf19e2417468141ab81061cbc08b82850e9223ac42481070b5a025c4f981ab03a2053c9a983e90eda527a1f4c37713e607ac66c83e9228e30ea1f4c5bd11d6226c45888ed022e2f4468184ab174a344c46d8ddf069e0c2461d42858e8a040c0f584691f82025c8da89f31e4a48ec1cb89fa8207020c63e40ff8bda18b205fc1070b79020e39783ed022e1d24474918d11d6212404180ff07d2040c05f8285106e07cc2578b7714622d2c2848822895f1cbc3a488eb10921b0c4ee94bf253d0a1605f80ff04f31d1426140bf8206020c07f83e90e5e0fb408b874911ea216c475888710921d1405f8279045a16f49c2822b021603ec78e879b077e4bb418c8141027a3c949d194bf0ba509e61f4872f0e9223d442d88f1117e23ac424822b1e3a3c2c6118d3f15a5040e07f872f07da045c3a488f510b623a48c688eb1136020c2768745020612bc0f9827906121e3c14291610d8625a44b28ab514620db426b8e6f24620b9c0e986a10d9e1b2c4538b9520ce3e8213cc745020607cc1f4872f022e09e2257c74501fe10fc081c9ef04563aaa07fc3ed01061cbc08b857901fe040c0f9883729b212bc25e9160895f1cbc3a488eb109223a441c94bf06064d4c4ee84cd0f8a527a081c08307da15e407f872f022e1d24474918d11d6212408186c10d8614245a64103820e020c1f385ad07da15e407f872f022e1d2447588490206198c397874911d220f447588c511621c842f88fa928ce0ea41d883ad042e0c7418084730656133446e844b22c2098c257834f09d5198e61b89dd1725040e04183e7243e0fb42bc872f022e1d244758849020503fe08b866303e603fc25ec6c1097903fea6c86d101fe465441c929e81ff1cbc3a488eb104622c47d4946728fe0ea410b91d323ae05043dc929f01fe29f488c8a308f730d54a708a0b08820f5c1fd8a5f16251b46184872f0e9223ac4588a23253e164c41c8a8b28ce085c8eb810b01f630747df8a868cc70f9c01245798c22198c08b808307da15e4397874911ea216c474918d11d6212445894d90f721f4436886c1186e142628491828da31cbc3a488eb1162212447a885b29b21ee436847d1822e1f4479791608f7320e4a5f892f28cd1b46397874911d6208c94f86a5869e294a331c611022e020c1f685790e5e1d2447a885b11d24634475889b110e13b418486630d4a1db43b586c1152a27b44f48b2106da135c737923105ce06d435086cf0d96229c68884ab1f42053c0be909109aa201c29e8cac8d4b198c09683091aca53643b3872f022e1d2447588b110461a9494f88391516519c07f84bf042e386c44880fb23ad1a965b6872f0e9223ac41188e9231a22c4a33947f042e474c8eb8133028248c480f85af0a6229d41fd8a968cc7536408b8f2f29b21cbc3a488f510b623a48c688eb118a13b43318357253e20e42cb9277137e2c041b684d71cde48c417381b51451198ea6c8a7e8af31cbc3a488eb109216b404b83e7096a146c0838663035514263518e6e896b1b0426743ed86c212d428483ed0106045c39794d922ba3d4c2bc91610d862d722bcc72f0e9223a48c682848a130fb43a284b5098716b408387eb11fe08bc2d681070fd602b471f83c50d2e2bac5398713164512d61f6808329b212d42618509106e2c3c39781170e92458447588e9109215e47798599099a0c0c5244509a2ba130e25a83ed010653643978f53161e045c5329160896b130c04183e707da27bc39781170e9223ac42488c51c5e51fc7d484b50752153c60586912099130e04183ed13de536408b8e031bdd0fb604194d9022e0fb42619385045610fc2de810b01f61e6c1df92ed06320f1409e81411e4a08ac39787451ea647dc3a388eb110e174c78585088b7b08ac18e85bd0e3635322e9c0ed021603ec52e84da8b7b08ac9c2831d0ba61c6c700450998022b847308c5c8987184408b808307da53647a9872f022e1c843a488eb11d246342848c790e5e1d24474883d231a23aca6c87450e423ea4a3f83a907620eb4261853523ee407c22083fb18f5130ea6c8f530d8222b426186d10956266c2de86a48da317c46d290f48d4b298c9008c048b7b22c4a3382170ece0c2409691d71e8a43d407d87a30956224471644c39162519c10b88c527d212fc2cf942b26ee130c9aa854f08e6112c73d826b05761bb422444c38b3e22c4a338217118a0a5419b830921ea1c1c257832b09d6112c23c85890986024470a8d5304f60aea284c8b129b2266462d86c128ce22b410b87d10ece0c2409691d701f6) (ReplayFast.packedGroup 6 0xd434a868f065e0be411992231b6e161400f8407095e32c2119c2f906e600d434a868f009e08c43098031080e32c434a82f9009e08c401880290cae396c3a8823305321d9c2158d4685334114751857d099100d634a832f0f1600d429a920f0e22488c02783ed070a07c414c82310c264ac40148393023a125c23a43a7874e096417543a7a1be440c88542998f160cbc29a920f0e22488c1c281f103c21c3438786950d1e0dcc33793830b9604340628f07053209ac6fb86c9263a0e9c1d488c709ae32b21f6c535065e0de40a640358d2a0dcc1978035241e494c3889223009e04940a6861306f20fb48838af487db0cbc7154125a41e1c44911832f0f16494c34a868f052a0be437c81e103e204c408680c505323b646fb931d123a04947388f0d07da4dca092ce971e4e3f1c89b9107024a45421f6ce712192106c86b42998a8e0e3a086d383023a37da01ac6950d1e0dcc197878b06d60dfc32b92530afe48949118db727761c742c2801f006a012c2038623070a078422783ed06d210ac32c82c305c616440869435053104369e686410cc6381c7198e77021a37b2331c25905e234f40324641a20243fc20a8e808c471a3c34a837f065e15fc91286570ba515fe197878b0ea21a54347837f009e04fc18a82310c2651a4018820925ae188c3b3866b06ba47a455d857f0e3d188e215880086ff0cbc3c582f927061be41118229027e4e04911871d0e2e1c6c6d191f506fe0af42378df7263a0e9a310d2730291184e47d83d48ba70b6470f45c38c9e204a2dec1f5027e454a2dcc4ab1c990ac615890728b031f9c8e788128af3468c1cb822707a9151ea1587968a130c6c0bb814486ff1de423882bc800f00e401b800681e70dfc07944eb80a2014c18f44258e321c3c55e427384e613ac21884251d1d13ae74d84272261139667c85b31a15133e50984ce895f394c257945b1d29138e8a7913f0d4e43a226bc4d71d2a105c74844d7883e50fa267ce9b229a106c89d44cd91762212261c5990b2a2a4a25ec30112690dce2b08372896b19b4a4392510e3a0c62257d171081e3a3a215c0c525cd0fb60e78ea71b510f4e391886c850b14d475e921106e60a146584373865e07d40a6428599b214dc678427982aa49d2139d14d1d2a10ac896426d8f1237c47928691149909262d186fb0f12224c22091af0c45060650c85951429057645888c52756429484f410391a633342cb8a8081ff286c2cb8b16810718440418bf30c22040c07f80830e8a03dc0f281070b7a130a09bca430b2e2f92081c0ff0ede020c08b810302ba2fbc76680ff010604dc0f280251776045c59c8ba9158a086c174883082bb045c04180ff02062fbc59e8ed11589040e081813703ca2fbc39484b4826f5364087905b22f5040e2c9874d020623ac08788b117de25fc9d583a909d1040e3a688eb118a22c43b581e517de17c478c8bc7275503fe04181170e8a040c07b813701fe060449f8e3f17e21cac0ae91608303020c08b8103026e03fc9ad815d8d862cf209bc0f70e8a16f407680fb02161e6c1d483c5127e1d34475888709b62f52081c1030106045c7c78bee8207020c08b87450eda03fc081815d17de2b6449f8bbb12fe0d5c1a78a43175a041c4f984cf025a448c9dc81370e56088c3598bf082bb1d3447588b117762fbc1ab834f28ce290c2e18bac81ff03fc0a84103a9b20ddc08141518a8e28f2081c08302060d5c5214103a052254471440ff804a1392041c72f01fe045c3a488f510b623a48c6810302a2020c3c4915d192e209207fc1810e5e045c3a488f1117e23ac0ae80f70106040c0a8878903e645742718aed18d62f0c6068c51075203fc8da8fd325ae321c37a86c90c81040e0a8808302061cbc08b874911ea216c5cb9399164903dea6d80f68357159485b40ff98be1cbc3908c6b178612a41d480ff12f503de08780f68303054413c815d82a2020c0c08c9502ba092413641818e5e09b408b874911ea216c0a8808303022e749cc8b2a830309b439781170e9223ac424810702ba07ac2d381a7029e4d4c79c80811052054404189ef04e50576136815101060dcc6898c950e5e045c3a488f510b623a441e88eb10920f4c14281ab2962159c61d830326a6460c4e0836f065248b40c080d7146e05744bb93990fd23e0496541ab992a1cbc0d543d3992a1cbc08b874911d622c414292830b2652c41e98cd910462a621e9c10f242e12e431091d686e70544041826d004a041c39781170e9223d442d88eb109216b45cb8c3b26a6400497d42858d8a2e5a0d5c117035509ce5a893d115b509b60418c8302a22c3c5b1810304e63254535872f04da317c2cc83e884e7020c397815116c609b462f85a5022e27bc0f58107181a069c0a782730b2a31d41b98c6b0a721d1c9e388ea84e7020c0a88c97155109b608794d90aae416c635946b15da31441d4821b0a7609b20d5c74911da236a0a8c0830e5e045c0d5815104563b2c2de843f01da03ec085879b07520f14139874911d623d4424888710b63c7452c8c251836166429e84da84e73b2c08b8a6b18be31442cc853d28de174a124c72f022e0f4a0a8c61103560a540418103050a324c1f68a99095e1cbc08b874911ea216c474883d11d6221c4248cd918760c0c9a9918313820ca41b7922d02a209cc0be881f2412)))) (q (q (ReplayFast.packedGroup 6 0x26e4a65832f0632072e2758474824b532c079832f002210048fe81cb0af20cbc17c94cb01e6004420091fd03961d047fa83ff009e0c54092823103c2138c0a543ff80220ffc200874105f2532c17a91d306321c74275945920d62002079c32f00221e2ca1580f3070a15fc175c78b0fae1bd2079d4cb065e004407993b906361c74388842b05d50dce313869c85d729bc8fe40f39d7a532c25a90450b2614bc38680fb065e1e2ca1582f900220bf4294804f25ae03cc11393811e62458c1df86e91c1e08fc225845706e647f40e581cf26c212bc57a82eb099e1b0c285452f865e3af43c5942b299612d417c801105fa14a402792d701e6049618a91ad01f60492079c78b0d3a184c37780f308ea042424b8d968a5300448e9831f06321c74388852914de14ba2dec53d160114be21585cc86e70dcc9f48d96896b00443a0832f0f1650ac25a831b0632013c92985bd005a08242be86690dd21b7c8a444b580221d0438e871b096a14bc0f0857f063e494c97e866c896b42a438d878b070a1ba425a45bd862a1e8c07d88908a5314a4299452f827e04c42974529826a14a22bfc57f06361c7438893168aff04c409f85308afb1d041ed866c8af34ee470f450b99663ef428544eb89d6206a2a3cf790ddd142e51a935a8a131914a0f44e38412507a26bc0530c25133e65d8bcf197e398460d44c1a3d20d7491944638ec6180c227c42d098200ca1fec9b9206a42821f6c6f701421bd2119d1d306d1004600881e9020e08ca008cebd00210e1e36c9477276641aa1b9c3091fba0d743cb42d98c0218b214fcdc5263a428214cd44305c224aa142c44f1ccd080e96b9302838f071c31b86392279071e8588635217902a6051816101510046008832f070e071c14f837f07fa05320e3c387053203ec0858011038e07c40f086050406010c01494b30461071e1c3829901f6042c197878b00221be41c281c704061b6c36c840905b20a1403f857911e63a1c079810885b301f44799318850b1af4054860b0461080e1f6807d1e62137a0e3c78b065e0e1417e838705320c5407d810b00221d641b993c324a60b6438693c10dde1b6c142804311e6071c98c86bd0af203cc57a8203120650d2101d15504063a621c3c32f00220e1c989919f23a60c34185810b272e4e0423181f103c2010c11f44638f161be41c286e927de0fb21c3c387065e1e2c26781f103c252ac310804f01f6118c26b869d2966189402186b925aa4af226bc6d90725118e19782f90dd20fb403e820509be355c2319380899f0cbc3c582330df20e1402780fb0dd20fb403e82052632137c9c088f308c7118c8504387865e133c989919f23a6257c38d830b027e0e1c37c86e927de1ae2267c695065e1e2c26781f103c2138c09f875d0e1a4f0402186b9295e135a271d223244a4e5c38d80430d72135e98c8392899f1a54197838704661be4374804f01f6132626f83ec889f42c420d90b4850b0a1498e43fd9bd215921f6c6b90d7601fc6b0438786621e1c1c2437f8662530c9e1425986fe3a2c72f825920e90dfe855925720c10bae59b8b7316de39845a2410d80a20f52044c67d164a2adc4368aae80230044197808906321c44177810d053f07c4197831906160a6408591d3272e4e0438d862b0e220bbc38b871d0b7a107485483fd290a0474870410d8e2e04340a640898022022414cc32f06361c44177823303c207d42b2862084670cbc2844089802202241bc92ce81130cbc0a6808904660a6414f8497270d0a7e19786f9002243ea14cc089002207ea119c01101f60cbc37c878b28d2022411983150dde1b7c14287730ff50a16803865b1b0a1f9a119c04f26ba35c47e9857921f5022609a878b065e51a496b82fd0df2479c008836b0aca4f149ae808915ea26d4377931d1b1e4e1c24b8e2508fa487471b82030466390c7108e7703660b2c94542339cd638749698e728407097485890211f5642e485a850110ed02263c5832f00224f14267931d0ddd0046197878b0022022418c831f0e3a1c5c388810b040639f41c28ee70aca07c4a428da3220e3b4c04c8f011569080e197808906320c3416c820306f2052a101c32f01120c6438b8011021b1fec2b2408980220cbc3c580891cfa0e142b281e10c42004419780891cfa1594773804f0406441c08680351c562bd2086c78b065e0e140f8822b021a1a7436f8df68407080c12786890c9a37dc1184089865e02249dc831b061a174a044c32f011204d40fec1310299049602791cb0e3e3a8c2ff823081130de417c804f006a4b5c008832f029646d42b240358c4e184a008c32f0f160dcc34780350632474c18f895f0e3a1c5c388830d06164e5c085813f026a354401986f9070a368c2fa82fd0dd202641198125196238941c384af072e00440448b251c2207f47108e771d3a37b47198e5701ae36ea0fec25505323e92044d059217a3c147d5909d21623fb414f81fd059a0222092c233024a1d5457a82851dca3ed412a901705333f9c843850b1df50a1682c8f05053e4272119c42b0811049671284af072e4f2483284e305d6350420d87ad227a3fe489987e11f3e3e2201ac373006a32c43478695024a0cbc1b98035050a08cc3c58385053236dc00f8407244616142574299809e04fc6b891071649049601a82850d1e0dfc092423386e6) (q (ReplayFast.packedGroup 6 0x2abc5bd88bb0fa112f6479826791fe0b94255921911e2205c47587290e462e5455a85ef0476237425e826691ff1e2c1c988fb8db61aca479c60d171a2acc73088db969222ee45d8770889b511484a86c90899234e90c88eb10920d8c992947c906b299441a8aca919f0a0c37e43f98dbe0fe478848bb865e52ba403c3af100d225652b8357143d09262a9824889830c242604893a77252bc1848f409123271c7aa88ae8c0b1a443024831861e20c2437c6c910a22454737486da7a600ca423c26b2301030606082db0b9921166469260902352cc40848338cea359a418c60b119d09b66ae826c903f00744dd40b5803602d205dc309017515263c485488a671a4429943ed8c120fb205bc609016d12ee25d88448fd7015c76141ad8fd606b22c2c3150b0913f66b284fc903702ac65148118ec6484a14bd24b242905ae6b28296816b02d40b548019aca23ca05dc07b01751f4e0658d4a8a731c8429c927884934a8c12447d1900a2ce47308b468f832cfc7308b4c8bc701ec03f858c8a93166c2a4433982c24c32129c33904a63962080c7190202178a1c7cac10c550d6e1ad838e8cc3055419f464385061982311c78927ee292a14cc44b0c450a4614893850f820a62311c6c921410a6631180830522028c1df8ff30bfa0c749c28299219a1dea186c77b06390a46148810723f60cbca6591d7063a020c38b830c8bff1f4c05644e38e3617fc300899687332b0c58e8ab305da2b52148d4cb05220c2498991d723a60c243b38745010617f40518ff3053203ec099810b0282233c0b0877b21420e6c1cc83950c861d0c29884e31e910a46148862380220f1419794168523020c05183c5075217f441b85030fa2486447588e911ea2124443918d10b620041488623102214f45d98ba7124e2cda408d21911ea216c31188eb110e020c2fe80f506c61b24a228bb91676249c5d54623976a2ce44938ba88523532c2818837010617f405183a9078a1f4490c88eb1092221c474918d10020a443118811103614f41b186c90d725114135947d1c26305240dc837010617f4408921911ea216c4758887109203d41b186c90d725114135947d16924e646024811a43223d442d88eb1092020c1b186c90d7209aca3e8c0120aa2d1a400c72901061df436486b9288a09ac408947d067e2004506481195a62b4456a88078a7a03d2400c15515851f869cc8b3e8fa319bc7f981168f8b19bc1c347b98db21a440fd47a3972e1b045c9479ba96646a40514795a17e35823c7c0af2065094e19c8e6b04a63a12155c355055644e49cc405f876e017c220477b81f6042c0194773a79e519a3b8c309069a37e49194755850e031a395c6910de518f631e8d1c8df70d3c42345798af2458237cca3b06a23292374c23b18611b4617986f48d6f086c17546b3865e4522317c2f9002208ac34b924108e218ba354c24f249e42b2353c22708251a861278299207d06060c085970b322bfa331d1c3164d104e81884128cb70f8c1f8464da30a48f2320c1551651132632b84c88c7b347c33a8b308beb17d45368353181d18e61418f40861b0c742d6871d0e221c6c186812524b6024c23092468c4b19bc17546238e364bb41e8862c89e31c8c278462189b23382309cba320822e7a2fac357069e296a2e9c30923ae439c0cc864884ef00ec13b45298132032c29445cd80861ae22dec5bd2991172e0198467112917062f7863c8a8f151c2cc859716e916f638c90988adf15bc8bf84ab198515fe9a9852f230515e6395872f17e1151e5158595145d14ce36c86031ded14be135814f120514a6a00928e874b1dec365896712190bd617a83a516c9142e3919388874b0bd41d244eb81820a346fc40a98bfa085405444e7869e22b43b8885710a23c72271c1cf03364242267cfeb1365130e32a8f3a896b26e47bc86b688af115c23ac35106aa303a22bcb53069e2d92200cce30d963382148c609052202da1ffccad293a34521f6c287016d0e961ab8a38870b130c669859715050c7e3628cd485fb156c27387770eb90bd61ac835514d9049618492ed05220492175c7231dd9076698f86b6824b1c6c05b92ec8223427c7fe86a8816f117c35e408d87e61112015c52d087614ca008c011280a00aa044c111044608a4408401180560cbc0088089015a1a54092408980560e9404494cb00560cbc008830903d2041c8fd9343028a0e1405b85150eee012c0d392ed25b211748d9408980560e94044900b299600ac184831525da012c215808d23f9049639f93c281e70d440ec935081134eb4015c02b065e39f401581f529960bf417a802b065e00442a6814b1e8617042f4402b865e34c40089211065e03cc3c5812507da0e140e0808913720bac967802b0de90bae0648474839745ac4198a5a81131e2c1978125070a532c0e0808927720da437086f48113004419781250f160e1475e813f0262072c18a804f285606f40e0948d01e60fb47e98401208a164c17591bf089e088c10291eb03e2452483581091f2a4aec0449107198e24fc18f8d19074f0e9c9e4431f8e6a14f4720914319a902266e4867d164a02243618b270b7a4d6a0e5c78b28560c641759406824b03cc19794cb024a26e41ff831f06364b5c0e543ff824a0be43c580f31d7a3fd41ff804f137211d401a854687ff0be47fa812501e6) (ReplayFast.packedGroup 6 0x2c2457e86c10be20ebc27843ad8c120eb21d8caef06ae28821d6c7c30c710e1e5808595162d0c8e2b18010861b1e0c34d875a861717b435c42f7895214dc45b428fa12a51140f694391e56072448e427d8e46269213ad04918b1098e0218df682d300740b480970b5a059c0418763247601fc22d845f04ea0bcc6ba918f04c6417c4d44275a476117c22d807f012e16b494e83cb04fa098e111905f035908fe337841d03d3180c1c3416982ce020c00e860d02d2069e1848f1b0126524c26486dd136505ae22f83b7221105a60b3836081f316b407c40938b5a024c706413784fa0f2a060d2f50e32030207cc23d01f204da0b3c01d02c718340aec107065e07a48fd823d13e636da07cc16301f2069a0a8c78b23f104de11f86b9051200ca060c7630b5a1184a22906302ce27fc6c440b98d8a1ada00ec01d02ba020c306866f299602e430187c50182180c36c86f327ee08fc835876302d6463c09b40c18106180c36c87c5288a054205cc67f0ce219bc0ae860d14ae225456487a50a6a28fc88d401d82ba020c3b183c7003a1fec05c86310c061864835826b02ba03040b48caa826f1a44379832326320c32060d21911ea216c474918d11d62124394815d01061a7c060877d026e48c41b6918306de06d424882c90dae214c4c6898b04e104de90c88eb10922f945218661175903060ae80831776234c60340b981821db4394874911d220f48c688eb113605740418763003a1fec1e380b9026e05a432488cf22d102e60ae80830ec61fec3a2860d0d3a05ac05c816986ae1a92060c7290e9223d442d88e9107a4634475889b116205740418763003a1fec1e38263026e03049188e6f06da20941b785af09221b2417282c90eee06d48c794d106c20c24141864921ce233c8018df90d76085c114814f1c7a37343868d61089618740b493a501a233047d083b1075a33944ed89df1b5a14e2060c7290e9223ac44d836101061d8c3fd83091aca0a0c87386390cfa2b3c83d87d51bf2053c71e8dcd0dba0304a0786bb0e1a416c22593a519823e845f2413782ba020c3b187fb177609d409b8c7a84eb020c3b187fb0612359414190e70c7219f4567907b0faa37e40a78e3d1b9a1b74060940f0d761c3482d844b274a33047d08c6e84c71d140ae8083003a183434e816b06c102e6474888f11d6221c0ae80b904c631ea0b5c3090c9219f4567816b0dba1bca131c8e9107a04de0ae88f2817305745dc8bb3100e02e4a6c8bb4803b0f1c0ae80830c1a007409b86d902a3406c11f8777051e0d8209bc3c702ba020c30687290e9223ac47888b1117e04dc3b681510cbe2c4c41b89c7106635943b88289042e1b248eb823f0ef504de22687290e9223d442d88e9107a46344758849078e0574041869f0c1a0bdc09b88251cde0db43bb86c904c608fc1478b9504ea2d2a147cd650ee20a243bd91d709be3b647064275a30627048cd8274826f11343e9401d878e0574041828f20d6510c00e830b106a18c40ae80830d3e486447588e911ea463442d813706da48c473782c906de12440da86d710a6098c4b2896904e1098e13182e901fd04de09b8d6d16790c2e0ae883505ef0574a5a8d730d8a2d7200ed06b28ee180c36c89050ec616943c4915d25661bd4145920505fe188c00e802d0616388c17b857d06e10a3e0ae844d106a11343e987450e521d2447588b10c2223d442d88e9231a183434e828f1cdd18460ae886f16b911360ae8610878f0574041859f08c216f4a3b880b258e47c41e3844d02ba020c394874911d2463437c87d290170574041859f0b7a202c45d88da91e7301c8cd8ae691b705741b0480b9016057404187290e9223a48c686f890df2b9c4028c7a9017057404184610c1a1d14a3b869d21f61f4e59e87290e9223ac4588ac5100a2fc23e8c57f10de5112324c28303aa192405b8079012a40bc56787d2889b1134a07871929591e8e230859f273612fc9f49375212a072423b80911c2a010c7d846f99cde505491840b9977e2edc1f1853b017119f614189b2847308e48f8415d82ba045c6f480110c1a1e2c80d8c808a8f4c4c556919e84cf0f0c13344c1812a0b021ccc59f273622ea13cc5a50d99099e3c691991a41057625e815c84932174949415d84ce486447588490e4618342f084c111e6057412487d12402202c3d14249a43223aca5b880b169505763068267098223cc2f080110f164864475884911621ca43918daf02ba0d4c13c926d24023d441cc867d0a8e0f0c124467da2861cdc66883a9049109e636086c504f22e3a0aec5a5243223c445f88eb11b62cd41ac867d0df234fc0ae88dd169d13062f0830909824c4a479c5e104ce486447588490e5223cc47d87d11ad628c23e8d4b10fa20bb409b48fb921e0042479ca59144a450c50748dd8d923d5a46dd21911d6212439488db0b2e35b46b986c116a1236e5a48c3322860e62226c1ed089a0a04722426784ce12f69ff8df684cf12f43b1878b1b6a004480d8de92432532c46e8359167a236c1338b7691b748646f485e1097a1e2c008901b11ba0d641a9860d11b5237647588b11462286c4028a9691771184128871926091f465c48597146112f66f48763243223ac3c590450022164c6b6901b097a4e0c17c88fb1bed12f690c88eb0bc21d8c82285a9167a532c458860d097a))) (q (ReplayFast.packedGroup 6 0xda2219d0b5217a0b2417290b90376016424280b31b3e01c49fa88a90dae1a7c6d1909d279210cc9a087c320d915fe2bf90b48bf342d414288fd215e15fe2138e66840305ec0bf8fed01b60802281d3731af20a5414d90591cfe42721c3c1351f550d7ea278e6684eb021c042829b02f64cec84e41879cce42d414284271af642ba0b1d03f2105055e240849f10fe4b249779446818303040b181570106061c13a941318fd03061af80c10a0609bc2bf92ab05d20e1c0b1815701062c9a1c3c0c106be15fc281826f25560ba40c39413070d140e0b181570106061c5e894131a310d7e0c380c1052a055c01281630106140ca098c3c82af1d8c0608295030e164c1af852f0bfe17e40b491f502ad17fe0c3876321fa32a21afc57f0bfe183c2bf816301821dbc13a85030bf21cd41c382e925560d7c80c460f8c1e05a40ab8763136d183e2bf85ff8bfe0e0e230876f07061b2493886bb0b5e09ac918932d28f917fe2bf81630182301c56b939928421be22bfc57f17e2061c75687650b2647d43108bf502d22fba2bfc0c11d5a15fc3b28593158a0ba48fa8bf51fbe4c8c9bc457f82c62eea27ec9271f0e2012271ce3f0021058e0c3863902c617e43c5818700220f2e1e291f923b1058e0b18186818303040c394050182164c271932882cb0cc4349801081830f2c2ff80c102d2061c04b876f02ae31fc5fa84fd187a0c0c0b2857f0452183a27ec15709fa061a2bfd321253a09ac1729235067503060c380bf1a2a31e42fc8083030e03045f786f9186e2434424857e8bff0f2c5cc8187265214bc5a58b5d0bfe16bc30f8b3c8c4338fc056461f8106425438c87d08bff0f2c5cc8729030e4ca42978b4b16ba1dfc4868849167a15fc041452f81820092281cc2d18410f2e0c3859323ea079638b896e830f079441c801d0796061a1c1c7350ede1df4486884928fa14bc98041e587060792271c765208907960f28a8b1ea60f2c0c380830bfa1f4440894be87972a2c3b289b687072a2c3b2859320890b1e38982c7045618aa163c77507960b1c31382b508f50b1e1e580bf02ea091c389862d078a0efc69282c71b0a0b02163c7670ec6378c694805b00fa11b404882b31a6a34dc696847f058e3d3c6e583831b1e34cc35f8d38879708ac6c282ba867b1a6400842af8b465202151c7d71d8e1aea150cd170542457462042a1940e2cbc151821705422a8c4798ba10436346c27185fe85430a844798ba085430a8c10b8b2f11a632241a789270436215c42a8d1b109246342818ce11ea20a8436192810676347c0aa87011a1a0f2c3be42a3965e234c644834f11fe2a8c4798ba1124e0ba442b8855105221248c68edf1a3e1a2c68b82af0d8a346c2fe82a3055209ac49581ed0d92343480c815506790a8e4798ba111a6322447f8aa3165e0ba4493885710aa463442488291dbe347c3458d17055e1b1468d876b069e221c04082a3236a4a0419d83a9079a060c3838620855f234c644834f105222c441182af19c202048da83a9079a187c68d48ff91fe23ce4798d16920b07449a248ff965e234c6448ba1124e0ba442b88291dbe347c3b1821f1a2d23ce3c488f311a6379a479c6f522ba1e2446988f301860d92479ca071aa6073c5038d530382179a317c27b0579172e0b785ca871f1e2c008822b0c5e1a5c1c741018d2e040246dc16f1e61234e47d8d16919f17f45398010912b00440f7878d1ac5224633e82e30bc9024e049906a90df0c6409e831c90d70c244d94539861214e22a0d2ef289d1046279841113a621ac44b8540908f01d46ec48359c0a47048ef47d38022020a308c5510c210bf608787d305f9117e39e845e8c8717f432180a290671cd48f08326904b08ac14847d580220d8457987d5193a20cc64d8675104a00444d6830923a64ee410b804f106a0d346fc80db106e327c6b0907b0b9920de36586c1112120d64198c9b104a1f548478c9d04d652bc9568c9e9067209400888330456474c1b048338022311c57987d5193a2da41aa82e9178a2084609830905be2bcc0088c4716d20ba441287d5193a2f1483d823b2586428a412c011188e1f548478af3193a2f141998ca10106398433c874918260d8c47a86c910b64e645b490e30bca007464d47d58faa1b2436c88071942202e08b83628fab00445798c470faa2da41aa82e9100e00446238ca10106180c1b6885911da1f1490c47d580221f540418ca1100f1cf434782ee8fab180ca4a8f3b288637149fc8ec119420044623866f243223ac4248bc50106525448d826b2306304a3e9c71d2445001e00380668f871c7c8e580e723451dc602e8077090e4b323afc0d907363a8a1fac3f521511ade0b380828127081435b809309be29cc34b85fd05a11d6e6868bed04762c7a35bc6b70126137a35bc6b701591bf6102828b263247149dd46b78f0648bc9f893ba8d4b4b1c5fa427d895209f2128d0e70e360942345c705108e1bf2338c3c5015919862fe8a728c731d9422d462384362b321eec57d07ba0e42308c73f0ebd182657a85ed8ac23c922bec47f19d5123695788650a021234781822085570ba4155453985aa26ca275c4eb02e63f72264c6910cd1117e345875a88b716b482242cba45630fa0ffc1ff05962812080c3c9020218a2226c5f320490f2e36483c78bfa51121d8c3b11662) (q (ReplayFast.packedGroup 6 0xd481090b5030e014c84e8003056a41b47b6405380ae01d416293368007000c058821101d100d600a90b9000602cc05780b11ee2033478290a3006a3d6c03587e9010e0a5414d8053213a3fb40dc82110516060c06a8fae810f01ac3de80af016202cc7b88f05101a399a035c0af016202cc7b88f05032e399a01ac003062a02bc05880b31ee23c147338037019a428c0c3906d20b201ac15287af0f76021a011c0150d1500866f98802802b000c0c3802103e2408401a8015215e399c98387b30ffe075c010837100463c140f89021011e3fb40be8f5b0092000c00a90af05a6061c73393070f5a217485a80ab0ace0e44859839d25d9023e00a90af030e399c98387ad10ba023c00190b5015e039c0b989d70149008e00a90af030e07c473393070f5a21740479021000642d4057817f00463fb485980e702e6038e2b38390811f05ec00a90af216a399c713808f1e09005600a8e66806b06cc0bb8faa802b07c407180150295008e0c2825e802b07c481080e31f5606cc02b8003216a23f485884810486032c851803525de447484e8211002a01dc03990b31fda039c0114015800607c481088fd2162090c06590a300ae038c7d581b3216a120401a92ef223a427410880210e3a02bc10690bd1b460d146ad80e727d6005201ac003030e42d40338277007200d2071c003004202bc071812e83e302ac05980b1264e428c0578f711e0a399c0c3944f0f5e1eec00180b126e635e414a829b20b2427410380e986120a2a052c5670149014e001871b0e221c7405882950536014a05ec1bd0ace161c052c3912165014e14b909c804342d405284812162148c7d58485217a399c029802120424ae43fe80e91cc502962768003216a399c0299021014a3eac29190b127ba1ffc05e81b11fda0d1c92a40a5a16a061c3ec802180a640840d984ed0006061c46a8381000a3fb495b836b0041014e0f8907a806b0c547ad40219ad2019a001d0b500a63c1405290af000611fc28b40039cce42d40c392c1006a13b405290af00a63c1406490211cce008485a80ab1b3e001401c803b1eb6416400190bd057242c443b8fab0a4a14743af42b9806a13b405290af00a63c1406490210196399c01081870a4602847d58e4f036645d2001c0050012000c01a84ed00a63c140649021216a032c8518021030e0b2477e815310fe3eac964852307d642c201ac0531e0a00d4064802101660dc46d4859b2281029673380531e0a03248108187260e1ecc3db87ff11060ae405280bdaa2e076a029c053215e02ac059802101620da481093272146399c01a90b7030e42d4a2793730f5a1edc14a82a5053621744419059213a3a847f590bd0d3e1ad405e90b280a702ac059802101620da481093272146399c01a90b7030e42d4a2793730f6e0a54152829b1106416484e8ea100a6137c7f590bd0c4e1ad4238847f21650da673380370042061c03387af0f6e1eec4418187216a02bc4de8085093e3d6c23f836884bf08047ad4035806a097c85882439e0a399c85a84810c3d00d612f90b1030e42d40658e6721460b4c857804d048609dc0339463007242ec7ad843d09c2024401a4243a16a097c8588481030e090a28bc46d21650b4e73390b1030e00f403387b7110642d424081870949097e29a80210b5e061c85a80b31b3e23f428890af0a2e42ec12f8f050196399c72790a31e8e1ed416988c12166510431890690d0d097e01088fd0a22061c85a8e6704be3bf485e85412882160a2a0d0b5010200840c38d9f0caa15042c1cd7f216515062c191b50f1d145e288843b0b863f8a286c43b0a2e14349f24471830e42d412185fe804342e401086391e0909d60988faa84bf21fc0cbc1870a81008613a90b100ba42e40c390b5019603248519021032e42cc03b8021217a0b2499b4021a1660e3406490210196428c733805d216a42e424181870d92097c857808f08e2127c010887d058a21d484e904b1b623fb212fc483007a15f4a01887f10fa00848bb825f10c621d416283b50ee602f213bce6720da09dc82c4197a16a120c0c38243216a120c0c3849f0192408473390b5030e142406590a3058a427416490bd1cce065c85a4275a16a42e424182750bf242cc3458f050196399c85182c9058a0ae485e909d10fe4bbc0cbc09108da39fc857906d032d1a2e85c86399cce42d4241861f830e090c0c3944e8bf342d42418187057221fc43e92ef10c621d42fc90a30196183e1af8f048bf30b2416285f88bff3b7403545f9830e399c2fc9463217517e685e8187216a19bc05090af007a065c1c580bd076a097c3b94275a16a42e424182751e0a032415c8e67204242d40c3850980ae21fc43d92ef1a76000c03342b9830e129485a4275a16a42e4241818700e209d47d5805903764a5a13ad0b52172120c05980b10156142481082b91cce015c2fc90d11fda038473380372146061ca2787af0f7609d22fcc187252642d2284d0b9036a01c485a8483030e4a5c219c0571ccd061e85a8187216e10bc7334369840242ca0c3d0b5030e42ec2188e66830f0a1405983690c96061a1b4c285016602ac6cf85f9217215fc8578d7b072a3d947c586310a12193c27685190a1a3eac0dd83692146032c0668f05204210cc7ad805118ad10ce0c28eb7269d0da605780b1015610cc782804d205e) (ReplayFast.packedGroup 6 0xa1428c90b6806f035c0db8e6700ae01c485a8013217600dc957803b0246120423f84ed216242cc21c8dc4806f399c01b8dbe807706dc3f2887302b60b0c79b4013806e10c46ed400582f6399c71390b48003001485c803d215e00ec85a806b0006046c0988fab00021214240847f217a42c4859843900fe11ac85d80151c9e360436e8117164d000600290b9023600ec85b800109da13e485884991cd1000608d8005217201ac2068013216200040db8fed01b6064c0de89d70ace35648594013800a42e40e180030932532c06382c325f23fb40c98e391b2e3782000c03b216e42d4035840d0002004c3d680671ccd004e43292af07d6004c091411ba16a408400290b9007a42bc01d806b081a399c08381191e0a513c010814b0f6e073444182010b05046600180791ffe11b4859847f093e21fc43e92ef10ea019ca2f800920b2114415a8d8f2791008601b8dda800b42d4035840d090604640bd8005204200844d8400584ea04640bd90b5090600ec85b806b081a06ec27a8e6702364abc09a8123204200143e64119a16a120c01d90b700d6046481081311f5604d408dc40d023504d627a81bb255e228c8ac85bb1fda159c0de412f891a046e43d88e4823342d4241806b081a038e733849f01bf06d443f88810a124bbc3ff944f00da517c0ed8f0505ce416496b90a2807b42d401e90b90906185c73340bd82b2399a053d3491ccd01567a68380807b00ec01e902102623eac85a8e6726921eb4957885d017a3fb41c084ed01bd00f61d4803b00d600f47d581cd0882126429185ce807b046401d81d1029500ee85a806b081a153c09f81352042399c7d5803b216210dc85793490f5a217405290b900aa00f47f640a5a6921edc441848319d5015624c8455039242cc07185c8807b4d243d694cb0366015c0018073007a34ec43990b9090a015201ed3490f6e220c053849e807704fc81081351f5606cc7338057216a01ac2a7840d090221dc28090b9007a10f4a6580a51fda01cc06687bd0236428c01d8d831e09046e001820d00ab363c85e403b9cce015c09f9021026a3eac0d990b500d6153c43b8501217200f421e80a51fda01cc240840d019a4b3416180d721760ea427f85050ac614d40878d9d1b3e043403687ad10ca4abc6eb811b20b200ec28b80c1071a514c02a8633060a3b243d094291611046e08392d6821b365473240cda1760f5c7338d9f25924bbca27806700da3c140048e4f1cca1f740e382d71b290296733806b081a11540e490b3014a4bbca27806d1e0a393c732819925ad0296a65800310fe1dc416180c7093a3bf485e403d826a3eac09f9021216a399c43b850121721204035854f1b3a42bc01e934907123cd43d687af255e02947f6819b08aa11ca052c87709fe141402b807301ae375c3c983050bee1c22035c0a5215e15fc06681351f5604342a887d5014a42bc276811b071201aa08dc10f019a13b40858e67014a42bc01e80670f5e21843d6885d023614d406080ed076612a426a8885111e04bc8588dc52166057c7f680bb02ee50d4244823482ef42c427685351b3e42e42a5900d128a1c9c32a91d51931057e42e92af1bae1f1c39d854a825f033473380a5215e00f403387ad10ba043424690b929be159c2cf8edb273642cc22a845d1fda1dec03980d703f21faa08dc10d1b3e046c0d191f4823702948578e67007a05ec0868f05010a1ef49778d93289e42ec9e6868f137246e2086c0cd014a42bc0878565027e04d48108e671f5604bc08d810c825f02942bf90ae821b00f427680670f5a1ebc957886111aa004c1da40cda16e043c06680a5215e399c214810d07fe046e083801d19650436086810f014a033485790b71cce10a40608003021603ec083801128323ffc8fb8cc71e0a5334961903121463f4c31482e9054e19bc2bc8afc821b029485790b71cce10a4083801128324d8a066c0a5215e03349c690b501bf171c2b38e6726921eb442e83912166125473492e30b9d033685c938d0e8a42dc05290af019a10446e390b10812030c3ef40cd8262399c7d5842909ea1f52052c0a52162037c08690b7023642e427980cc8237043408780df216e029485883a9018203b42d790b5082e1f5427b84ef191e1eac26c410d821e037c09f9021026a3eac7338565014a42c485a8285090221dc28090b9023604341cb94df2166159c1248eda82371594074c6951e661d643c1849d08be3dda06fce67216a037c27680a5216203a48108877070d03a609f80df89da029485890b71cce42d4240841f20fe352443f40cd8faa107c73340a580a2043c6cf925f014a3fb4047802d01a2037406c8fab015e17ec21691cd0e7a3b9c0d540af836e0e544dc8407080a4df47bc83fd216613b4062847d21720e042b687db253621d40af8453066e0a4c9e440ab81b23eac0db80df01ba0e546cf88f923aa239c23e8499080e42cc85c84ed0ada0e043f188ab0b75023ea658051011e497a020c7b30f7e015c2d680730006367c82c880f008251540508f05214642f4236811b22e60b0c3e540a5821e014492f80db00f6023e1ca92ed23520c62043c4ed09ea100c24c90b8806b4d243db88830f66225c29f857d09da00d2035d0b1071600d66e290b2804704e47d54015890a120c85e90772171000e0118f051cce032c85180152172))))) (q (q (q (ReplayFast.packedGroup 6 0x1204011902100023d6c24a8459217201040da81d7093e05ec0be887b1fda123471e8faa8083001c02090ae806b001c857840d081e3714858402380fe000c85a80232162124c01a81c1018d00d600290b5006a008c85894411b8a10ec85d8631000e42bc73393490f6a230441d84270a6a0b0c2ac855f01820b548518e4f05e20994343868506aa18543d34023800a008c2408005006a012400390af1cce4d243d692af25de015c00182212172176422a846b1fda0b0c03981b7259901260008f5b01a6008a01ac007215e00843d680a6804313b400390af000a2194957885f2162144401b90b8800f00140008f5b08da3c140108053216201240c2818320423fb47338285000e1eb409c8fab091a018485c4005800a016485c400580023d6c01a8f05216e11b485a90af1cce4d243d78861129242c40a485230009019600d831121ce026201ac0011eb600d4810803f830a012201ac0011eb600d47f68183009100d602c90b90b0e399c85b80352162107c24a90b5009205ec4ce91d100ca3eaa01ac0592172399c85b8001006a3fb4024817b133a052201ac0011eb6060c3e4803f006a42ba032c12f2172161c2ed89d70baa00bc93191c680c712646c64059a16e00047ad8e670072083c85a4055858626aa01fc0011eb600fc6ed404980023d6c01f8e670092376a029c4371b89012685a8e671c4e42bc1428431006a0e5485d8d7d1ee64b8201dc68f072a159426e80630e3d00de0008f5b09da1464a548faa804313b403f8003006e103421b843d2162399c85a90bb289e12043d6886507de071c24b8021023a408201bc4ed00023d6c01b80352912146485c8fab03764b148ed87b306bd00de85a80371ccd00860008f5b030a008201bd0b1050a00047ad803f00ce1edc441890a806b00dc01a8e66806f42e401b840d1b8a13b4249846d216a3c14241804900763eaa024c07100023d6c00180d3037621a496282c30fb637ec3dd89bd204100de733840d1b8a13b40008f5b00723fb4236803b1e0a3eac0c18055010900d62069489009242da00ac015072a42d40008f5b1cce00e401a840308fa00dc85d804d88624b0201bd0b5002a0e5401a8dc52166100c23e90eb1cce00047ad803911b246dc43f887d25de1eec032906d006e3c140268ebe806f00047ad8121137a0a541ec9020806b42d473380011eb600e4001840d086e019c3d687b30f6e532c95787ff110600d4252847d090a361c06386e1217900d685b80011eb600d485c85e913d606fc7d5403580023d6c0e681c303923eac8108fed02fa21c200ac005215e42d473380132166157c6e24013a69235542be40098932123a002d0af216a42dc21180011eb613447339349006a1edc22488830afa42cca20864b217a12146754001800200dc00980fb000a00dc7928000800b00046cf80052172176c8cb4005800a3fb401b90b722b2476c3d98e67001242bc9a490b4800b002485780052172399c05290b4800b00140e489d70f2e42cc2b38009215e42d41ee8e6680273eac0988f24801342d400490b1006e42dc20b801510fe4bbc00990b308da183a00ac009216200dc83f90b6802700dc85b8417000a4b2497789cd09e642e4733944f02323c12004ce67216a00247828013006e42dc217944f0f6e220c3d987ff0f5e1eec002849f0906121423f90b9217a42cc4eb807f0a063fb48518ee3002a4082004c037216e00140018fff08da42d4859847f1cce10bc035887f10fa4bbc43a945f00ce01b482c800925ae0ad42288e4f01420e9a009c395006e42dc06880d901b63eac7f6805900e606dc0098f05216a014c04381230fc6220c733806ba16a00dc85b842f0079014e23690b308fe367c20684391cce42ec01e887f10f64bbc439806d058604348dd401381b23eac06d8fed036e01cc02c8027072a00dc85b80031b3e014c20684391cce42ec85a944f00261eb40bf92af204245641c090b909da070c24c8907018e42f41618dc280a703647d580db1fda06dc0688037216e021c09191db0f66399ca278049885e42d201bc0011b3e01ac024803700a642bc02884e1011e497c06e85a51d4a53042fd842c80a742d401b806b1cce185c241847f217252248594049a16a00042d2806b0092154c2a184e11b21012600085a51cce367c02490af0c2e120ca3890b88093014c024806b072a10dc04783d5005a034406c80db1f563fb405780ab1e1d014e0008003000a16947ff806b1cce367c96b82b528e61de4851909d2172177c85a84832042185c02990af0862138446c90ba80d700047338d9f216200dc85a82850902185c8578157093e18c443f92ef019a517c82c85a50c4e227434e40378abe0002002c037215e42d40028f05033e40840cc8fed036205ec0eb8041817a1ff201bc0051e0a067c81081991fda06c40bd90b503ae200c4418037050a00f201bce67000a3c140cf902103323fb40d8817b216a075c4018883006e00f62368582806f0e540028f05033e40840cc8fed036200040bd90b503ae1ffc0248079081a00f4218842f217642dc27085d711b202ac9b78041006500160bd8005215e399c01b8fed00f642d4010840d050a10bc1ca90b703ba27ea01bc037010200042d38e88807b169c2f593db11fa0a1201bc005215e05ec000819303be07bc7f6803704e900ee85a8e67085e) (q (ReplayFast.packedGroup 6 0x4e6c230804d24e227fc144881b0085014ea15878300a637243c480c10752003c297878b00b2045c17a90d911c222b445a88571a2a018c08b8b2704c20db463f406393963462030cdc901820154033806100c6198c32f935a80cf3f2c3a688eb11622e4ca338b9680c701840608eb51ae649fc3948c9529760a72030ca9f154e1b0c362929119ed017675a8b2680b350ac3c18dc90f1203041d4800f0a5e1e2c02bc08300ab0bd486c861311c2345468c8b27116a522a029c59f1dfe50ac3c4939b1e61012e313868908f6012c294404d8b3e11842de89030cba1af435d85cb02da1c640218589011620d2024c477024e032c4d74047851a409c6f2400fa8561e2402a804d0b3e4e6c702809113fe011c02b8097012a014c4a2800f1aa60aec0b7876523ea0c24024822b183a363c379911f0d39015e06280550f1621aa02ac04d0b3e1e249cd8e05012a014c0b7804713fe1e2c04883990eca47d413f827b06960acc15a891d0066031c3798e8d1d72447c791866f077a0e6c773856501821a74328825901062bf45968b31162a0bdc58440539ed21c74a418e44809b1164023807f009a073c6a9404d809a1174023858700fe014c8f5852a80a70b0415d809504fe00ca026c04708ba161c03f801b039e50ac3c58170808f167c2f180470b3e24a42c685890e3a19ac6d8804d05e626ca026c59f0b1a162426285e31c0a025477f8048808f167c77f845908ba011c0b68d53009208a4260404980660d2411182ba808f167c184845d1dfe0d3413f812d006501063528bec807f219c11383bb011a46a201ec23b000100ee2539094804f0b3c29c40218d22111a001cbd5004e4e740018021066200e63548000806f0cf41bf402780420594001c021100e335c01c8cd500062ddc01b80268073000c5bb822b0042222c386869505dd00de0108bd5249e4e7419980008043008466a816919b5008666d8003104a2dda00ac5f30d96004a001c03518b2000c66a801502ce336a00ac00319aa2c0401a8c5902ca0cc40088cd7061a19d400a802117a9000e01a8c590f1600dc34a8bd502ca4e74a488002800b00143534037806e00d42718c58806f2c0466d8bd5006a316466b86791fbe23c445f8d3f119e336201acbd506aa0dac01a8cdb01061cbc58082e9006e1b1466a85fd14e6323c3418fb8806f2c04174803519b61c841aa80c1235500d601a8b0117aa1cd401186c91e6500d658082e906aa030466a87230d8a46aa013cb010c62009c66d8bd50106007473085d31841009e62c8783004e0d5c1a78a7f1f323082013c78319ae31645ea87390e46030401a91ab1212139c17286cb004e308201acbd518b2183479792630b3e16b43248ccb14fe1904610402783aa3362011c35505d24062010cb010e1a1cf49ce8a73063e1a6c6d580c100063ad462c4003866a0cc400140158e7a1e0c34d949080271b0c13783030f3d00261978005805e009c01693808003399c009840d00023d6c01c90b500ce1edc44180050b05000e009840d1cce00540049021000610dc85a90af2692532c3db88831dfa42f424d811c802742d400290b3002600541ca802109da100c00093b90855008601a80211cce42d400290b3002a008c05090bd091600047ad8039006e3d6485b40379cce42d400290b3091600047ad8057002a0024810800311fa146485c8fab006e034c0dd92b92056211c16182c9213a428c1bc936d05fe48ec9214035804242d400a80231cce367c87587d50c9e1914217803b216d00862d290b5000a42cc00a8023014242f42458e67001240846cf8021085e1de42ef90b6804742d485d80011eb6399c01c8005216611fc026402180023d6c01c92c0802b399c14280011eb600e400290b32162121c96090b4801310cc00490b5000a42cc24481b500ee16c400a8f05004242bc03c8009216a00148598489036a000c16180231f5600d401f803d217a0b2416690a3213a06840bd84a322b6075a01fc28525de00047ad93471ccd00f624d8f42806b42d400290b310fe46da011c0011eb6034c01090af001242d400290b3091206d4251887f11024ae43ff934f13d608840ed84ed216e42c41b58acf1ec9004e00990ae8043001485990b50027004c7334009801242dc00290b300023d6c85a80151e0a399c01c8013085e019c85787b7110600f2004d0b900120a1485c90b5001242c40008f5b1cce00e403387b711060014859848709410056000803f1eb500260e88005216623f485790b50012103473393490f6e220c6bf40098002144447e849908060e7c00488090029002628884990011003e65c85c6801300044778144800f1a3c2aa400580023d6c0119021000a00fc78240058046408400290b9036a42d400290b90906003c0bd80070042369a003d0b50046408400290b9090600d40714005800e42c40119021000a00047ad94890a2200242068fed1cce27c42b38062801f008c810804103ad002628881c90011001e0119021216a00047ad8007215e003c7f6807301aa06c40be804700a6012403f800300a9011e240805d008e357a007c053009242d400390af081e1204011902108de001403f80031b3e072406382c30ef2175c22a84ed0a2a3eac0d9800e80a742d400390af081e12040119021217201040da81d7093e05ec06f8e66809342d400390af081e) (ReplayFast.packedGroup 6 0x49c4e441639a5e27620afc03d134e056e0398075250105664fe8157807a48bc1b0413f8f3a18dc12d881c823701c403b80751e26031424e84991a4e0624794824d1e11032e039807700ea267c4ef806300063944940403d807a04fc065811a829305d4123413f807a04fc0248a00827f04fc504803d24ee233446588510292055c4ca89c90ece22220a4c149126e01cc03a8353067d055e01e878d00e601dc44f8fa129ae27920a4c8950079051686789e4827f37a401ec9fd06620594354894b031200f44be41398646046a09ac28304a20ee435d412f86122242096c7630986102a093c5a319ba0d82091ce4f04e602c2090c5ef0cea02e208dc3310235047631387b082371e1c3b0869b0021046629b8f3e822733e41658d0a800b020c47d81130e8a270c77380830d6e2d0c148822f0009044e75e80828223243c041410d84560c62074c34f2391038e40a917880a71b0c02940238e6a008a06fc2e102c50376a6485cc81b316541d540d7a9b61d4a014c029103d02d601680b480331b8c00c40d58eee1aca068c22f0d4d033e05f843e819b0f9c0f940cb8aba004200ac351002902f60f290fc81632bd405885610f0a02f4199895a817b02f406580cd0d2a02c2066c0b1014e1b0457d876329ba2bd205ec0bd0cde032e0588af50666278a05ec21715ea02c405e880715f102f602480a700222b7c05e89c71172216c9ac915d15a102f605881d10c1102c657a8afd02d20124053c0a71832457465640ab86121e2405540af86121e0c055c67d0dba1b42053c3370212201c0088c4d17961e0c1a78af7196a466c41087a905ca24547a7932e814b0d5c80940a1a3222fd204cc15524164a02047c68903d102361378062810f0bcc3174063a542301c0438c3d00c6059c61b4063810e30f4148822f2542301c031898f000b0cbc002408b865e0002043d2a1180e059461c833115ae2eb4042c6a90079018e0318c1680f31e1c191902280db1e0c34786d91dae3954378406b86660bf2031c40d00c300441b040598be213c202bc3c90d1a3a1a02ac695022501363658d3f122239ba025d3d70c55012602685e700920ccc074404988d201342f385a504f21e240258f0b219e1de438982c70c5a1484024404b809a179c2d282790f12433c3bc9167058e4b5c02586f680a709bc155404d8b4a1e249f081f503c60d92018c7312031003e0268031001e50ac3c4852f0b3e4e6c029811f08c21174031803300aa46a416c40558f061e2c04182f5023e112c3c480c108f60264058886b04d634546e88d1880a700c42cf92f708f50136018810f24c100c6007942b0f12167c9cd878b0f060ea401884b9079a0ef41e783c3205e08e4031804d07b64bc404182df099e0314171903b0cde31fc68c8d1527562c9c5cc92a9117101362cf942b0f124e6c01883cf077a003c25c83cd078608e43c587830d3a01347678459270e1bcc97884df0a710136018942b0b3e1e241e7800f0a5e1e2c035837d212500c66a7942b0f12167c9cd8031009a0a2472293048063018402a805328561e2406083a9001e14bc3c5878300da00c438c860700f2112c02b811700b101e6007942b0f1214bc2cf81270b12500403c403180c201b401883d500aa014c1d4808480af372417a90d90542238c02b88c301150216187942b0f0637241eb87890182003c297878b01060bd486c88e31186021422580870542015c045c63d0c6a0442043c2df0106199c36486e1136609ac3568d18810b0c3c007942b0f1214bc3c5859f1c0a049c06580b101661bcc4d99387041641bc3348f2b202901b6007806300aa0584184859f2856003c3c4852f0f16049c16880b11365018e0168b0280c30154007942b0f12167c9cd8811078a0efc1e8902f00c2203c5838df480c3167ca15878927360f441df902f001e204446d91e880af372486c88e32712463480f8d1c80ab003ca1587890a5e167c036942b0dce1bb433780530f120ea4007852f0f161e0c2308d4f00d601543138dc90182015a02ac59f27363bfc19c845d205e11b422c84610cde0ea4297886f23a6475c067814101060b7c030816d1a86180402a406187ae14bc2cf939b1dfe0ce48e991d7026614c422e902f05be118404184590752249432c82130e1e19b41508055078a4d84659825923d901560608dc900a9014e6a7942b00a61bb4337878901820ea4007852f0b3e4e6c3c58783010a3bfc0318339061e021c22c8061183a35ec04586271b92015a030c08708da0214031805328561bb400787890a5e1e2c3c1859f00c210e47524061a7363bfc19c866f07520184045c30f01060b7c1298b26810f167ca158789001e14bc036c78b00d9018610b862700c10216a15800f0f121e2c035852f0b3e01b683d812680d7167c9cd845900da36a2029cd4f0612003ca1587830f161e24029806b097e167c9cd806d1ed205bc06083a90a5e1d9460e8085006250341d083b70736093c6e48231083a144c84590cb22de3ac412a83ff198e197c00e86c527120a82042c00f28561e2c3c4805300d612fc2cf939b00da3da40b78033046e167ca1587892736003c3c5805300d612fc0368f6902de30749f4852f270e049c03ccf6b106901b62e2846108ba3a0c817909080d714bc7958d4f0132381422c8da880cf0c2416f405380a6018e2cf942b0f12))) (q (ReplayFast.packedGroup 6 0x31a410f89211512208c662416782ce2e140af8cf50d8a058c6348b1117c2086c9cc802310ae0aac364826b02e61a0475487d482e722c45c2815f19ea086c362948b0c360c2c67d41678542057c67a8b8502ce33f425941679622058c9cc8c6882c704e4150815f02ce33d20afc04919dd056e001815f02b631820afc15f18ba2b8403b8bb482bf201c630800302b7012462d87890d6e00742d392628017002c3cc415980164a12022c00b0089055e005820c82a7002c45341498016054a0a2c00b27e904fe00588688277002c138412d80164d3208dc0490d39039e28684028197113c2fd823081770d8483d8026813f374c2668e1880d701ac087882e813b1a440af409b8036002204cc7831f09024e3408673163501de11d8075866600e2039c32f007101c61988165007101be7d9813b21b901a66888b2104762fba023c355024100f61ac8120801b024c150400b80e224ec038806f00d224344758857013200f402391870a6a39bc91886c90b5e002c03990e312724bec0e885e900e2252a005c06911d600f48c3883f01321a7c006800b013e026c04e86d711a24ae49798245043a0c92039c03d00d223ac77c894e80e300f4023806911d601c439787490d0619fc8c380991fbe0624301806f121a215c73793990d92400c35c895d12d6510c3dc852700ae3f2a038c03d00d223ac7ef81890132055c3dc897c80df01a4475803d00de4864337807100e601d4023803d0e523754364806910ae4ccc172894d12f901c60398075008e00f43948dd500d223ac41f80990d3e003404f809d13824aac09f921880df018c034890d12ea48c42d78e6f0d9223ac01e921900ee01bc038899080df19bc04c85fd214224ac0258e491c8e01ba03bc03d003a01244c8406f80d223ac01e91870a6a01bc92689891ec2261c946806280e319fc49e406980d201dc97880cb017620a4023807100ea085c4b4835505520ba44a540cb80d202642d186cc817701dc03492f1013201dc14183091bf201a411180bb2772032c2d585e524c60b8c12540cb80ee01a4111830901ce00bc0e2803d104a032a073c0bb2772026414183091bf20714873806f26d605cc171824b23fd02ee184809900de04541d680fc80ef212401e8077104a02ec0a4407781ce21240a48829008e01c403b895727a224f2073c829008e00f403880750522085c03b8957267224f203bc84900ed032e01e806f02d24b944f64069807a032c03480bb104a271203bc15b008d01a6065889b00e601dc7d0814501ce01a44f080bb82d200f2034c09900de118445d8223045250ac7229439212a07240ac8ddd1dea02ec03487a31e560a3c2e7804302363b6435d406981324254230809d00ee01d486985bf0bae176c09691c11db243e47db90ef21ee01a481640e780ee01cc44d8fa1007a039c0b489e081cf026403788bb08c205640b181ed0502039c38e8e4502160c72073c4610b3e50e49d8818d01ce0c720b1c7190e36063418e41598b1602620a2c0cb104a00f2065c89b013201cc03b81450bfa032c10b81591f42058c4b183c703da0b74007931082c701dc039889b1f42085c4248829008e01c403a835505520ba40b141599052011c038807512c20d5415482e912850516414804700e205140ac896127a2250a0acc14511362124414804700e601dc0388fa102b24f440b1c04700e601d44a3800f250224f20acc07700e6226c7d08849008e01d44b19281001e255a0a2c89b1092011c039807700ea27147d089e1001e4a044c84099807a011c1b58082808f00f402381590132045c0a28e6d1305026604c803d02ce05640238099007a4864337815f03123f7c4a7415f8f16406c0f4415982b2011c01e8fdf03123f4c1e2815682b301244a54157807a1ca401e87491fbe19bc08b81e90311051604c81670079011e04c804711d6212401e8167130605144f6915d132105264c181451321011e0a4803d052208bc1138825002201c403a878b1b821a5c6de8661022e011c78b414991d600f44128849105205240248062829300f40088291042e05240a28954829301c403a835105520b943c58db8828b01cc03a83428133267c3c480991246169c01e92630105032e148803c813302644d08049133d02660bd801d007b05640a2807300ee057c0a489df0b2e032c001803d0fe61fbc42088991a5e15cc2ba88d7139e16bc37f87070e7e15140b1403d829205640af80cb0006277c2cb803d133e0514039807700ea156c0ab806325020264888884b094e1bfc38389cf10824afc39f85af02c714b49c9897c82af05140a4815f007a267c039807106ae05644ef859702ad032e4ef8597007a267c1ab814500e601dc03884cb1f42032c45087f702af489c0c74149828a1e140ab8149232d057e0ab892d028a0524a6e4159828a055c0a4859f23e905164fe81450f120564450885102be45744ca415982ae24dc2cb807300ee3e842b98575139216bc258834113b1055e0ab807700e605d4413889902ee27940b1815702ee27940ba8827113201dc0398fa11392486c0ac417782ae05640ba8827118601245009277258e28220bac15702ea25cc0ac803d134e01c40248a0127a2254a0bac1750ece087c0ac417582ae26540af884d109e232444f817513ca02fc50092770b1628220bac15902ae00f403980771f42) (q (ReplayFast.packedGroup 6 0xdc3b7815714c62a340238675145e290402680af1521055e09c808b00e200dc1ab819918e219d45dc804d015e31d2045cae506ae2862038c4b701160d4c56a8c0502ae30d403881650dd22eaa0abc08b06a600dc00e8c2e811712dc01b8a63151a022c086c01d1525022e50c807102ca290402bc23b151d00de02b84b701162094115810d06a6298c01b8a92821b301401b8c348117022c51783531691022e1a8835914a1015e02b810d145e065c5488355119e298a02bc10d032e0d641ab8b8f16b6004459d819917220a44929808b02ae015c9df852716ea0ea49488b8081172acc11d808a83330d641ab8b5b0e8a05940cd8156821b065c1848825045604343218a911a1e0d5c1988c74832f06640cb819f06ae01e41c78c76833f065c0cf4199832e06640ab819b033f01e4549419b86b20d5c5c88ab316b601c411d8b3a833306641ac8357172205945ad4199945e2a4c1aa816514c5065e34f817586120a44412822f044e13ac004808282af2e341ac8a8e828b0b940c1413b8c1600b4144817503da3bc2055c01d00b6020c3b187fb18f1016e04180ab00b604ec172866f0de6020c00e80ab00b604ec172866f0db2348c688413b82760d5c397836d284a4064364866f003a065c0f485af10b223b48c385351b1621548c6801d03f61be47ec413b803a2a7430187c50f722a5202dc0ab003a020c397874906c6503c47588e911ea1b2441e885b00b60db48ca8b6706ae246c54e405b9092016c50e82e914662a74835826b0c32460c52a405b8592124434f940b036a1b5c42988a90276051402d83248157055c05582e50f1206647a783628157055c00e80830e5e06643a488f510b60db48ca80ab16cd066600e866f0cf228740fd86c906ae19bc397901905ca348a0abc01d03320074397874911ea216c474883d11e222fc1b186d3281e27a454a835728160db40e9815725722c8411d9193064a1c1418382210c7d066633c8b20832f2a7468883570cde28fc29a87a481cb0c241a682f9057a37e400780e50f9d064e184834d1bf2475c15f800f01c9063e3b387fb164d0636a21949483132d0c68a41778abe09b2084c10f09d1029e08480a702ee1e142b083330eba1c2c39e8189130a329a0c4c0a7021205dc3c283330ac21d7439e8011189e2f340c48a7906ae24043ea85b31f9207440a6418982ee04240f291dc82ef05dc403810882ef029c65740b18e461b1475a40a78022065c053890d203d029e4628189031a063c0848079014e17bc0bb876d26aa02c433a81930d961aac4b3826b0a71064e53d835718a105de0848079014e1c8c0c681770c6222b43608192831304240c481990b5e264c5e441998212063c0cb80b100f2029c33a83a51b0a43f20cbc1090c6206340c9c0b100ee2f3a0c6c0b10ec618c40848783031a08ec8cb8bc8831f042403c818f02ee18c408480a70162011c03b8b36831f00443188109016201dc5d9418d80ea04220bbc189002205dc1b04189816218c403b8108830b17bc1818731047619d48cd8833107e210c4bd88bf09f618fa0bbc59302124f843c28bc8821304243e9818502ee04220c3c75501b904de1798136830b00440c280491895061608480b1104a0124037866f243223d442d818480df209400881e900dd06169cc8b6a821332cc8ae810883071e247a7410982120124659417782d2029a0a3d357028d05d61879236828714f4001404180822ff2071c5971159017602e87250d12012421a800280bb1a2402480e300ba10d406040e3a13634643618b9880bb012402e8689213601245cc40d780922c9a069c2e901c64e62037c0d70eee012403c80830e520a442fe8e870d4212d403780d302861d2c47a885b27321ca43a588f1102e085c0c38b6b0292432c0ba826882932cf411d8b9482870a441178227299614d40a18cc7160a12cc9cc41439f2e03f49e540d381ae1ddc02480b101a614ec29e8b0d06fa000a069c079015a197c03780490f4a2b12037c04915ce012403c80831d0e17f41d4806f1766313c7ef8e6111d62ffc443800f261e31240ad91f701e901be148821701063a1c2fe84b50d420124341921911e2205c63d8bbb07e208ec1f082690ff21a0c14880830d423a1c2fe84b5042e366c11d865b062e4c547b190dd00de0b940a180d31b66060c36a814881af05dc06b86ef0d92012457381838306313c341836282ef035c37786c902ee06140118363030f19e43418b6e830b01245f881838cf20d8a0bbc049016219dc1b140d781ae17f437786c91d0e12d4a488079054205dc03c80ad00922c9c03c82f500922e640bfc2e9006105de03c8c5315de2f0433d83f1047639d40bac41b21b5035e0248079010631fc02480d7099603043928079015a020c17a82a102ea2cc49b48ab882eb01e40ba8b4117462dcc33d804c82eb0ba48d5807900921b0c68c40d7810601e406b815b17b21004584802316fd01e60ba869500f105d60ba8167250e36820bac6950f061bda0b9c57b0de9059e067838f06c1002e0dd800a82bf058c0af8cf482c7058c3608cfb0ec61fec677416382ce2434677816324de05ca0b3c16302ce020c1508be1246216bc677817513262a220bacbe119de433c67487230e5a4574614416797c2059c0b187230ec633bc10f90cf15120074674872d054202bc614417382c6) (ReplayFast.packedGroup 6 0x1b4056804901fe050c55a803514362b142559043281605f473782990ae901c614886e5225501b690c88f510b6012c41282910fa61d1410b80ad011e01240378373034a001c9cc921911d220f48c68149262a0b9c59e8057a46239bc8f784910b6616dc1928307027d012e0b4803880773f1494c40398076004401c806101063594184812f25e2071433e80ab04460fb407e864d17dd00e602580110e8a020c11f921911ea216c02b80390155015e3f08ac68097004401d8bbd015648fc63c403b8022020c3b18745014e08fc01d804b043e31e2025c011014e020c3a2823f0096015c397874911ea216c01d80390105015e02b80110e8a029c041823f0076041c025949f03a227ca02bc05706aa00443a280a7010608fc01d810700961cbc3a488e9231a1fd44b691d71cde195c26b86c91726169c0f5823d0f2a03e202bc0110e8a029c041823f007604bc030404b8076020c5eb8ac7243214f447a885b1c624e6402586c9167e0d3c2f28bae809726040bd90691c620dbc1b681b509220b240ac403b81061a7c0558a4513022ef45eb8ac70b320d5c90c853d1b9e23d442d803b03a641a4718836d2732124416486c7025900ee0558729148a02945de40398ec6087c1bd8b20806f16bc01d8006803b001c3bb85fd00963fcca59940d08c20f1c0f682051c8a00cca1c9095016a05bc48e81e703b1005606f818c801b12bc053400b8352445c15e4007801602f4003400b801a002c0038083006e32a45f38039185e00546838e61163100560058037001a020c00a8295000e32a401c801d243219bc5f38c2f0606430c83586d91e76180c1358941067604e49fc4039801a00dc003800b010632a43588cfe802b002c00680830ec6001c01c821f006e005467f4039806e002c0068083000e32a45c5401d91ea216c006801c806f05a4005400d801a001c018c0ad00531e2c1e54015904a002a009c2f90cd60a0c8b6835d033a0c241ad400d82ba001a005c9e7000e002c61a800d1a1632a402480ad017e04043108d0f14e62e4466980c105421b0c13786cb02a211d4392844c801b002c61a80070b5a2fb40068c7700262e4404b80150df6053ca0d4015800e004c4828b908027002c61a800d18ee2fb400982ed2306343c135906b0542206458f40139092215c9cc8b1e801b002c61a8bed000e16b43c588791a1e17c4a028b9106a2005400982a10d923d5c008400b800e002c68580290a362e442b48c7706122c7c5f68f1b10320032014c0070a3627ba005cca9017e27ba004c3af014d001e00483330012001c1208009000e425c004800b17722b9403b8c728017002400380371c2e3aa417286c900163dec5f4400b806e00c2004c0091a0a00240388d0b1526001c01b85a512a2334c005890d0b4a157c0bb86cd1be20a8481b8d0e80173d4436086cd1a1d001e0538009000e2c7c0388d0b0d02004463b8a93006e002c669810f00723fa401482af17220ea49cc8f870e6d00e60058cd3163e02c45c88029821e279c6bb8bdf005207149728d0480172c7c340859907a6343c3b187fb1a09001e05380710666002c29a80390a6e015c0038ce712f233fa02bcb0b12f22c5a003c333000e4e340b1807504762f6a01cc33300d600e2005c33300d6002c01cc00715fe2f4c03b8cce80170ccc03580a7006e022c00581810f06001c04983d3163a4fb458b400b8666002c520800700ae00e2005c0a701160ccc00880370b3201b404e800b0f062404631809f000e31ca005c7350b321a041d78fc92816215c42c88b1110e210470c84db09a603bc07887030e0e12b430e832906560864005409d8b32029c0458681006e0f4c5f5876329ba2f92036c1d100da17b45f2406d811600dc0e88599014e1a0419983d3271e029c199814d0ac23394681809f00da3402045c33300d601c401b8a8d0206022c0e88cff0ac225e40a6408b802231c45f38b190e4a0ccc0538fc9237a502c2d7885710b221543f88849110e21048c68e6f011603b49128c2f28fa466c0868d06811704640c8818b09aa339c040814f094e1cfc2a88f750a5a04c481e4071801201e40248d04808f1a5c7708a731c7e0f14a0685fd088615ec7c8401d963230bc5c5892718e10026023801d00e200245f38c2f01563984008878b013a23746834009852208bca65816501a200240ab4071803a01c4023872115aa2acc5618b190606012407f9365163a17f4539808a82cb022c3e941578cc2020a038c071104a011c01b801d17ce30bc58c80ab1cc20044683809d0d9204e4a3e826b021a52541f48267020504e61818729109621444768841122a41443a492310a6a0cb433785af1b16339a04ecbe71cc2341c04e880a821b09ac36486a3292a3422038c825003a33fa023c01d008e457467f404782ea01c4008804701170044024806f011e19bc58b8be50522085c4128037011631bc1748b88815f105448c863e8117486447a885b262a0db49ef40718cc20434023c0ab17cd00de01b807101160d5c0578c71008e04361978892808f02bc01b8b191a12022c1ab8c7117ce011c6858117009a341c00883590c0a2e2a057c08b06ae0d640238071003a2e4463b8011015e474c92980010c0a1d6a057c01d008e022c1ab832f18ed022e0238037021a2a32023c807008e04e4547835718e5011e09c808b00e2)))) (q (q (ReplayFast.packedGroup 6 0x45746b2800720d60a8c06e80430e1a1aec22586f30d3a00ac0c681050aee227c4898bfa80af00d40c982b700e901168ae807d050609fc02282b3056202141a4936f013a003c00381690052474c8eb80ed019e1dec0a0807700be029c0018057075e16e204ec5a908f60ef41e7886c80af01dc3408116808b457401a809d014e0a0c014834905b609ac042936f001e05a4003836702ce06bc03b80d50be21b04391814d0286045c080835701c61a0439a91ab0c7620fc48682eb140601141648056813b02141a4936f22ba0a0c1a2826b0139035639892ac810f19bc3488087033d0276116800f02d200d40148077013a19bc37986c90c7603260a683570285027600780290ece021c0cf86910dee1bcc3bb86c90dbe231c3c08e0b075206343938e3508e5021e41b86cb0e62085c705826b0325021601a81c11b42021401a8360810b00d404281c106120d9c9d38195010d021604281c1006a07dc06482bd06920d149d340858f1202749f0403580220be43c580350052021406a81c1201d03569c18262810b00d4014887927060be43c586f50166035201ac38f00ee1e2c17c86f70cde18140cf86f50d92259c45e8035093a02142f3819f0e6202842e04085806a030c17c878b0dea03141c780770dee19bc36483750466085c3b9826b01ca10aa01ac60505f21e2c37a869f270d00a601a8029024e0492014c029000e433c092400b91c646ac8e492e905ca074404b800a80530494042802900920602014c035025e02140818355025a165439288ad10ae4e640144085810a457407f4085810a0c8409c41a186061cd41a788ad11c64b7441f92e90b6e16d419381ff230502160aa92750ff50016002808480ef001403b418f800a063a020c00500810176002805c81af001406b40a1800a02820cfc005054106760028622833700141d84199800a30f20cbc0050be9064600282f4831b001478f418b800a0e120c4c0050801060600290d882fb001422b417b800a11d20bbc00503950416002810482eb00147f74169800a3fa20b2c0051265058e002897082bf00145f14159800a30aa0abc00519e505460028c0e829b001463f4149800a28820a1c005153504fe0028a3882730014552412f800a322a096c00519c504960028d18823700145e04119800a2f6208bc005164d044e0028b7e822300145cc410d800a2d92081c005174504060028bf481ff001462140fd800a2d4a07cc005176103c60028c2681df00145a040df800a29b2066c00514b5032e0028adc817f00145c340b5800a2c52057c005157102ae0028aee810700145664073800a291a034c0051611016e0028a82806b001447d8d188053001459840138972001a002c005104a001401a8321002600a402d81691a22018c7308bee800b020c0398013006a00143b1805b02d202ac5d7806911ea216c493845b177902ae0398035005200143b181690156087c68840ab810601cc009803500b605a47ef8e6111ea216c9cc815d1811020e03980130052016c0b487c1173501ce05a80048027001405a8013006a00140d385690069004e01a8005002604ba034c02900b605a47ef8bf68073003c4494035819605a401a802900d22fbc03980aa806b09e40024029817e05a401c80050e8a2544014803503124144475889b0106229479d40838182112c23080071fb215ba01ac0bf02d200e43dc8004805300142998034800b020c0028825006a00a4057406da3161122002c03512a205a406f80ef000a03340788035121e0a72002c0cd000a03bc06f80f1022e05a46b9806d020503c60608169022e2df46b940cd800a03bc0b480cd156101b62a48034800b001408b8169010608943a388e9231a03c42f08fd900d903c60b48111007103be08b84bd0105037e0ae8082819700d44128046817f38fc01a40bd923e001a057c0470069016e0b48035015e02f45748b21158e3f0402d40bd815e020c05ac5fd14e600d2057c035013602bc148822f044e532c20940af806a05a44878b20802f16a485f8016814b34c43fd408981120c5c82f86eb231d027e2c4800681170f7c0034077811601dc6428011165a027c1978bf9010a0fec68a80110a9e0cbc3c681f50ba24a2204fcbf9013e13940038077190a022c61f8ebd19be15c40ae8aa0810b0214150408b9a2a01dc8898c8480ef345403b8aa106d645740458c3e80ef34540bd809f06d601dc8ae8c3e813f1d943fd8d14813b17542ee8df08127433c003408b8b4e1b3464283211a3a2cb45cf82e91b322fe203bc0770e6a2fe203bc0071542165c0938cdf0956055403b85af221901de19b80071542165c089854d1be101d629c82bc80e3396c22080a680df2edc0378071100e057a038cae3047618c403a806f98da020c3b187fb18c901b69188bee8097167c0034035809601b407b803480db1f4c025866f00dd00d601a806d0022029c394815b0a7a1d1c47588870096532c41287d3052208bc09280a70a7a1d14056808f00de0dcc0d2927d000d01b690c88e9107a463447888bf102e23ac443804b104a0a44a6587d30ec608bc11383130e52085c2fe8011014e01c4003803502b614f407a83a90c5201b4047804918f62eec11d80af04d101b63a28ae70236032c82e8ae2806b012c3e994cb243223a48c68071000e23d442d88eb1136221c4128745014e) (q (ReplayFast.packedGroup 6 0x3ad2021c0c1006e011c0178725115a238c42b8899008651dc22580cf01b2044408b8175124e005403140438222067c060802f008e00e403b8121022d00e66548661008500de01b80770092053201bc0ab02b60434023802f043600dc0a8804d005217c401c826f0102015400780950242014431d8009033e1ddc46e4055808e013401480390102043401b815104de02ac10d815b005e16b402880538b2a024c06040518052374402c844b21e5013601b815b005e1d8c026821f029901360a8810d0156011c00780df009a04840cf404da8ee112c067815500fd011e0c8802502f900e62f8810d0156086c0ad802f006e054413782ad1056209c45988c3100a272c3578fbb033e0ea4004844b0d92047c7ab4037a2ba0532018c11301e2056c10d80b100a603043668028800f0c0c079931b0e5a053c0038028805f00bc03b86c1005201443b180310b5a469c04b813727aa041c0d64031808e000c0268047007200bc03b86c100521dac3b68009006e24fc77381430e6a01544508915246216bc05e84ab02aa015c0184037805204043b5876d00aa223448a80f509a600dc918405586061ea442891ef28fa3e6c0504051808e0142026c02f00ee1b0401487630ff600bc03b86c5009a044201cc02f00ee1b0401482790072014601780770d8a044201cc02f00ee1b04014876300721fec026c01700c500e601780770d8200a4023803902861d8c2d691a7012e04dc4e8816b27aa02240d64039807200bc03b81570d8200a43b488f7019e0104a3b819f030a045a023c02f00ee1b0401ec279005100e601780770d8200a43b180390ff6005c299819f0e62018c018c19f005e01dc2f786c10052045c0188100807300bc03b86c1005214cc0cf87310bde1b1400a80fd01de02bc018c3030ed21db411d919b106620fc2d7856b017900be0248031007200f40088167002a011c047819f005e0534088810105d201d40314031806200e465494cd00ca19c402a8f311bfe01b488440398072011e01486c30092059c088403d878a011c34b933e8073012433085651dce00e433080490022019c047819f053e00f405090c8807b198402480e502ad00e63308060805b053c02880e3010e00ca00dc01b0206029c74a401b80363a6a00ec3fb2151005601283091aca1d9c01680150e8244bc02686d90a66180c835871f03d210b4a578289050e118c7d180190ef64bdc073851f063a051c0948172802b00b401c88cf007a00b401c915d002a085c023819f01ae00740a680d3020100562fe801506121fb48eb91d3014603ec0998141096a14c40e79457212100f68ae8110807300b401c805f00ee067c007803d0292048409f403da2ba044403b819f001e00f408b405f865e0642016d15d00520c246b2800f0ece53640548191005a44bc02680771b9206042f8805f23ae019c056877b0c0e085413590250d92449c33790410012000a056c0a900be019c8eb87671aca0c24016912f0e820fec26486070ef5017e01487671aca0c24016804d00ee17c40c094d9015206440078217012a3bbc1d4866f00be0fec2a7844480bf03b402f404da25e3c2c2fd842d235100b6054819106123594a6c819f015a00b434b886723d2034407080db0612133c8d88fe0805b06440cf80ad01ae00740c880ad00521b2c026802c815b00a40078dc903024d9a054c3090ece004402390450096194c8f4835d0cae515a02cc0590051027e921814a813b1e2c9444095801e13c2048c6ff214d01fe392807e810b05341a7806280ff16547254025a2ba15a428d80250a3632a40d34051812202b4071401f810a027a00ec19f083a03fc06b401b821e453200ac015003e006c32380510f35005600e8697002a004483d402d80f20644077817f02350056184802d2966365c00a402d8db6032485040158bfa0054a59802d012a01fc05b818680ff01fc1a68205050e00cc06380ad039e035204ac07f2966028c41880a902c20a1c06380b7013a0352016d4b3005900be03c80d6805b0254017802d02e21dec075401d809600749f040078096033c00340a78832029a087c41b014d041621880a68207108405340ff8cf6029a076c681014d03961f180a6800f163400340e38b1e001a06ac591000d033e23080068193119400340b782da001a056c467000d02762e28006812b05bc0034091898a001a043c4c7000d02162ce800680ff12fc003407d8eca001a03ac34f1041005600a86a080cb01e4056405f801e066a02bd33d0ae901160bd826f067d003e007804500ae143c1b04057a2ba003a022c18b219e003e022816901820f340d28029097245143b5800f1a8a3e9c0cf844b1f7901160b4800f00ee03044a880a702d21dbc0cc81170d0204041c1941d005222bc08788448087004408b814d0286059c1ab81112732215c7a880f7000500ae33783a90a15005e00b802900563b2c03b804522ba00d40078951014e063c0c981790d02085c0b480c91ddd005e0158045006a02dc02181350a3601d409d807f012a11b4019801701b60192021c2fb20e100ae8ae80c1008a021401a800f000e3594184818f032637e41a6822b00ee146c7a08e3d00ae0af4048802b0052000c2558acf018e0b8c02180a70d024cc445b4043810e1bca015c04500ae0af404883091bf20d3400781930456146c6e68e3d029e) (ReplayFast.packedGroup 5 0x640cf80e5100a02d200cc0770d8a1c8c00094d928ee006422580cf02ea35b404891a4804322cc0018191001e01dc3918fd1003f00044a894d9017e03940cf811100331e2400085a90006536436c94770c060064959928f019e4a1c90288df1c4500761d48108802b000400985a90e46022c07185af019e4b7436080288017000c004c01706c100160678013003d000e75e80018016002400081170006004401a94cb06322bac03b8301002a245c002801d0a8d0016017819f000a19d408c815f01de067413e401d8d220fd2000c009022e002c0048003006a044492980010142000c3c5925300220fe43488001006a200437e906b00520234876825d1ced00560018035002a004404d854f003a1a5c9cb803e803b000c008854f006a00549cb801d233e4c4c2a383f31e4204ac098809c803b000c01a801502ba05dc03b80110a9e03040178217004200742c2819f0bde18942244021800600442a7802103c204ac0a540218006004401a815d0f160c6c1018b5f241a082408584df002a4e5c0bb854f01ba00841fd83f7270e47f41c9402180ee03040018011005e008422380710056067a00ec6910039002e1978002801323ec001c023002e059c6e4800302a200240078197019a00bc456890d10ae03e4a0592310a0e018a004c0230006005c19080628007008c00b8167000600240cb8dc9005e01dc14a800b005a0464396805a805b003c255802d023601cc8e48507199100b600783030e5a1cd406f8165234217c40d0400b82021cb40a140098046059c6e48321029a030401785ad069e002a001c02302ce01dc04980030e4a008c04980c1005e002401888e325d205348d582e529a21a7c0258041019e139c9a98223045200b2018c03700450026392802301260304017802900620ea40048039002e27540cb4039812605348d582e5009611cc2258eeb1f7a1b24395819e806300a43928023012603040178037115a0164820883f10ae00c201bc017010900c608b825704c24ccc08d87351381008e01c80230092372403b915d0f12169401b8047005e001c931821f00fa00f42ca803100d100f6014804900ee16946b688e311c2215c461882d007a032c99981451f7500f610d93d11ece0162003d15d009201dc0078d6d11c62434974800f1d6a032c0a480832722001a01cc023006e011c077803d009201dc2f8915d01fa02bc0b181131b9200bc39a83030072003c09f80e9291e525c96e91a103a61cb417386cf0952054a01cc21f00a64bfc03e40238222045c01b8039018200bc75a87251b920464011805d031100e60608037005e010c089804d00723722026c069005e))) (q (ReplayFast.packedGroup 4 0x268d8814a800f0c2418c8011017500169c386f48007138408e4001800203dc00180090016001c001807703220444362800129b2245c003800502ea002c00780770e464b72002c0030016003c00089510b5201dca6c807d0026001400b81911aca4bc403382172016195c01d8fc500661c343a184df027621ac0148acf05c63bbc337903a800b01dc391800b001e000c0cb8007000a00a436088e1116a17c400089510b52536408b8917003e03b400a93ab00f6007408840058002001c00194d924520012003c0a500022544a6c8557097637c41f285a90f12512c13c8007027a48f41578d330746514423b400b804a000c1b040078016001c0008019247e044200cc00706ee0002005c007004a01dc001800129b200640cf800b00de056427e80b4803300040038115052a0f049d085ab07ae2f7c78d865700321c3c38a8719084a3d243368fe51ae1006610b8077052a000491f80250b56000c759942d1d8a40e426f83db075211b47fb86bd029e00a44e588af25d201140cc400b8002254407240078006002c0c8800f00ee1c8c00094d900320604003810d017e46ac39982e51212060c0884007801600640c0802900ee17c40018191000225440078723003e045c00380aa803f03b405c4019800606440008951001e01dca6c8021003e) (q (ReplayFast.packedGroup 3 0x6c89d400780020ccc00180070036000419980051d21001e0008333000a040c0829134800b0004199800100061844000830906324ee402780030022019c6b280050e7a102487580b3004e048a002c7670fce1e44409900701861684332400380020c243b38011000a1d5c3a883192772013c2a880fb0006204c2c080c5040a26ca001c001000a1d5c9dc83090ece0c643a880030019001600080050666002a002c00100f24574000830906660c64911922f00d600446b28767001226cc1028ed90ef600143ae811d1e7a1ddc23c400580020c241998011245e00244d994af000e1cf43a7809f0009002e9c681fd2771) (ReplayFast.packedGroup 0 0x833300020264008836100020ccc0028003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40119 : (runProg 6 (evenMask 217) (s40119,get4 s40119 0) p40119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h8 h28 h31 h48 h63 h64 h68 h76 h84 h90 h91 h94 h95 h102 h104 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3473,Z7370,(R u1 Z3 1)⟩,⟨(R u1 Z830 1),Z4687,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1808,Z5511,Z1808,Z1808⟩,⟨(R u121 Z2542 121),(R Z6733 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z247,Z3692,(R Z7530 u28 28),Z247⟩,⟨Z1056,Z5015,Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z5638,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2682,(R (R Z6829 u28 28) u68 68),Z2682,Z2682⟩⟩,⟨⟨Z473,Z3876,(R Z7690 u28 28),Z473⟩,⟨Z1235,(R (R Z5150 u48 48) u84 84),Z1235,Z1235⟩,⟨Z2207,(R Z5818 u48 48),Z2207,Z2207⟩,⟨(R u57 Z2941 57),Z6955,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z656,(R Z4345 u91 91),Z656,Z656⟩,⟨Z1650,Z5277,Z1650,Z1650⟩,⟨Z2330,(R Z6312 u28 28),Z2330,Z2330⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7154,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3522,(R Z7413 u28 28),(R u65 Z25 65)⟩,⟨(R Z888 u26 26),(R Z4919 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1828,(R Z5544 u48 48),Z1828,Z1828⟩,⟨Z2586,(R (R Z6754 u28 28) u68 68),Z2586,Z2586⟩⟩,⟨⟨(R u7 Z312 7),Z3741,Z7572,(R u7 Z312 7)⟩,⟨Z1083,Z5045,Z1083,Z1083⟩,⟨(R (R (R Z2053 u8 8) u38 38) u56 56),Z5678,(R (R (R Z2053 u8 8) u38 38) u56 56),(R (R (R Z2053 u8 8) u38 38) u56 56)⟩,⟨Z2722,(R Z6857 u68 68),Z2722,Z2722⟩⟩,⟨⟨(R Z514 u12 12),Z3955,Z7721,(R Z514 u12 12)⟩,⟨Z1355,(R (R Z5172 u48 48) u84 84),Z1355,Z1355⟩,⟨Z2232,(R Z5960 u68 68),Z2232,Z2232⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6990,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z693,Z4447,Z693,Z693⟩,⟨(R u65 Z1701 65),Z5305,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2384 126),Z6424,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3327,Z7196,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,Z7461,(R u1 Z41 1)⟩,⟨Z935,(R Z4958 u91 91),Z935,Z935⟩,⟨(R (R Z1866 u68 68) u104 104),Z5579,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2638,(R Z6782 u68 68),Z2638,Z2638⟩⟩,⟨⟨(R u71 Z330 71),Z3799,Z7606,(R u71 Z330 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5093 u84 84) u91 91),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),(R Z5754 u48 48),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z2777 62),(R Z6879 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4150 u84 84),(R Z7755 u28 28),(R u76 Z588 76)⟩,⟨(R Z1472 u61 61),(R Z5220 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6064 u28 28),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u121 Z3058 121),Z7046,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4562 u48 48),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1746,(R Z5441 u91 91),Z1746,Z1746⟩,⟨Z2432,Z6524,Z2432,Z2432⟩,⟨Z3378,(R Z7250 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3633,Z7497,(R u71 (R u65 Z126 65) 71)⟩,⟨Z983,Z4982,Z983,Z983⟩,⟨(R u102 Z1905 102),Z5615,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2659,(R Z6804 u68 68),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z424 65),Z3839,Z7636,(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5117 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,Z5781,Z2177,Z2177⟩,⟨(R u120 Z2858 120),Z6899,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z626,Z4215,(R Z7808 u104 104),Z626⟩,⟨(R (R u95 (R Z1601 u91 91) 95) u127 127),Z5242,(R (R u95 (R Z1601 u91 91) 95) u127 127),(R (R u95 (R Z1601 u91 91) 95) u127 127)⟩,⟨(R u76 Z2287 76),Z6224,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3123 u122 122),(R Z7102 u104 104),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z790 76),Z4627,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1771,(R Z5476 u91 91),Z1771,Z1771⟩,⟨(R Z2501 u104 104),(R Z6714 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3428,Z7300,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R Z7378 u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4715,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1816,Z5515,Z1816,Z1816⟩,⟨(R u121 Z2550 121),(R Z6740 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3710,Z7548,(R (R Z271 u8 8) u38 38)⟩,⟨Z1067,Z5024,Z1067,Z1067⟩,⟨(R u7 Z1992 7),Z5645,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2693 120),(R (R Z6834 u68 68) u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u76 Z479 76),Z3880,(R Z7695 u28 28),(R u76 Z479 76)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5155 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2213,Z5824,Z2213,Z2213⟩,⟨(R (R u57 Z2948 57) u61 61),Z6965,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z674,Z4383,Z674,Z674⟩,⟨(R u1 Z1663 1),(R Z5285 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2342,Z6348,Z2342,Z2342⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7159,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,Z7421,(R u65 Z29 65)⟩,⟨(R u90 Z907 90),Z4925,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1833,Z5554,Z1833,Z1833⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z6759 u68 68) u104 104),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3756,(R Z7583 u104 104),(R (R u7 Z317 7) u8 8)⟩,⟨Z1097,(R Z5059 u84 84),Z1097,Z1097⟩,⟨(R u57 Z2086 57),Z5683,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2740 u61 61),(R Z6863 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u76 Z523 76),Z4090,(R Z7741 u28 28),(R u76 Z523 76)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5178 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2236,(R Z5980 u68 68),Z2236,Z2236⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7010,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z702 u94 94),Z4474,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,(R Z5421 u91 91),Z1712,Z1712⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6440,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3339,(R Z7210 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,Z7470,(R u65 Z66 65)⟩,⟨Z943,Z4966,Z943,Z943⟩,⟨(R (R Z1870 u68 68) u104 104),Z5590,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2644,(R Z6787 u68 68),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z362 71),Z3806,Z7614,(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R (R Z5097 u84 84) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2131,Z5759,Z2131,Z2131⟩,⟨Z2825,Z6886,Z2825,Z2825⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z4162 u48 48) u84 84),(R (R Z7759 u28 28) u104 104),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u95 Z1487 95),Z5227,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2273,Z6148,Z2273,Z2273⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7063 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4583,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,(R (R Z5447 u48 48) u91 91),Z1752,Z1752⟩,⟨Z2449,(R Z6560 u28 28),Z2449,Z2449⟩,⟨Z3385,(R Z7254 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3645,Z7506,(R Z164 u8 8)⟩,⟨(R Z994 u28 28),Z4986,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1923,Z5620,Z1923,Z1923⟩,⟨Z2663,(R Z6810 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z431 65),Z3858,(R (R Z7647 u28 28) u104 104),(R u65 Z431 65)⟩,⟨Z1193,(R Z5121 u84 84),Z1193,Z1193⟩,⟨(R Z2187 u122 122),Z5791,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u120 Z2911 120),Z6911,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z637,(R Z4227 u48 48),(R Z7823 u104 104),Z637⟩,⟨(R (R u95 (R Z1605 u91 91) 95) u127 127),Z5249,(R (R u95 (R Z1605 u91 91) 95) u127 127),(R (R u95 (R Z1605 u91 91) 95) u127 127)⟩,⟨Z2297,Z6240,Z2297,Z2297⟩,⟨(R u62 Z3188 62),Z7122,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u76 Z796 76),(R Z4649 u48 48),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1782,(R Z5483 u91 91),Z1782,Z1782⟩,⟨(R Z2505 u104 104),(R Z6718 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3445,Z7313,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,Z7385,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4908 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z5522,Z1820,Z1820⟩,⟨Z2563,(R Z6744 u68 68),Z2563,Z2563⟩⟩,⟨⟨(R u102 Z289 102),Z3719,Z7553,(R u102 Z289 102)⟩,⟨Z1074,Z5032,Z1074,Z1074⟩,⟨(R u7 Z1997 7),Z5666,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2698 120),(R (R Z6841 u28 28) u68 68),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u90 Z483 90),Z3884,(R Z7707 u104 104),(R u90 Z483 90)⟩,⟨(R u121 Z1280 121),(R Z5160 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R Z5838 u48 48),Z2220,Z2220⟩,⟨(R u121 Z2957 121),Z6975,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z678,Z4399,Z678,Z678⟩,⟨(R u1 Z1675 1),Z5290,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2347,Z6372,Z2347,Z2347⟩,⟨Z3318,(R Z7163 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,Z7438,(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R Z4930 u48 48),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,Z5561,Z1837,Z1837⟩,⟨Z2613,(R Z6766 u68 68),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),Z3776,(R Z7590 u28 28),(R u71 Z321 71)⟩,⟨Z1103,(R Z5064 u84 84),Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z5689 u48 48),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2745 u61 61),(R Z6867 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u76 Z573 76),Z4103,(R Z7746 u28 28),(R u76 Z573 76)⟩,⟨(R u90 Z1433 90),(R Z5188 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2240,(R (R Z5992 u28 28) u68 68),Z2240,Z2240⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7018,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4486 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1732,(R Z5429 u91 91),Z1732,Z1732⟩,⟨Z2412,Z6464,Z2412,Z2412⟩,⟨Z3353,(R Z7222 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,Z7477,(R u65 Z70 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z4971,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1894 u38 38),Z5594,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2648,(R Z6792 u68 68),Z2648,Z2648⟩⟩,⟨⟨Z387,Z3821,Z7620,Z387⟩,⟨(R u71 Z1158 71),(R Z5103 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z5764,Z2151,Z2151⟩,⟨(R u63 Z2840 63),Z6890,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z605,(R Z4171 u84 84),(R Z7763 u28 28),Z605⟩,⟨(R u62 Z1509 62),Z5231,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u76 Z2278 76),Z6184,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3105,Z7078,Z3105,Z3105⟩⟩,⟨⟨Z758,(R Z4596 u48 48),Z758,Z758⟩,⟨(R u102 Z1757 102),(R Z5452 u91 91),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2453 u127 127),Z6652,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3412,Z7272,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3658,Z7516,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z4993,Z1044,Z1044⟩,⟨(R u102 Z1968 102),Z5626,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2668,(R Z6814 u68 68),Z2668,Z2668⟩⟩,⟨⟨Z458,Z3862,(R Z7668 u104 104),Z458⟩,⟨(R (R Z1207 u8 8) u56 56),(R Z5128 u84 84),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨Z2193,(R Z5798 u48 48),Z2193,Z2193⟩,⟨(R u120 (R Z2926 u118 118) 120),Z6928,(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩⟩,⟨⟨Z646,Z4245,Z7830,Z646⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5254,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R Z2318 u61 61),(R Z6256 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7131 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z801 76),(R Z4654 u48 48),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1791,(R (R Z5489 u48 48) u91 91),Z1791,Z1791⟩,⟨(R u57 Z2512 57),(R Z6724 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3452,Z7326,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3515,Z7404,(R u65 Z19 65)⟩,⟨Z868,(R Z4913 u84 84),Z868,Z868⟩,⟨Z1824,Z5526,Z1824,Z1824⟩,⟨Z2581,(R Z6749 u68 68),Z2581,Z2581⟩⟩,⟨⟨Z294,Z3733,(R Z7559 u104 104),Z294⟩,⟨Z1078,(R Z5038 u48 48),Z1078,Z1078⟩,⟨(R u71 Z2021 71),(R Z5673 u48 48),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2706,(R (R Z6845 u28 28) u68 68),Z2706,Z2706⟩⟩,⟨⟨Z493,(R Z3903 u84 84),Z7716,Z493⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5166 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2224,(R Z5848 u48 48),Z2224,Z2224⟩,⟨(R u121 Z2961 121),Z6985,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z683,Z4432,Z683,Z683⟩,⟨(R u65 Z1694 65),(R Z5296 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2367 62),Z6396,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3323,Z7181,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3548,(R Z7447 u28 28),(R u1 Z37 1)⟩,⟨Z924,Z4935,Z924,Z924⟩,⟨Z1847,(R Z5567 u48 48),Z1847,Z1847⟩,⟨Z2623,(R Z6773 u68 68),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z326 71),Z3783,(R Z7594 u28 28),(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),(R Z5071 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),Z5696,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2767 u118 118),(R (R Z6874 u68 68) u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4123 u84 84),(R Z7751 u28 28),(R u76 Z579 76)⟩,⟨Z1464,(R Z5212 u91 91),Z1464,Z1464⟩,⟨Z2245,(R Z6020 u68 68),Z2245,Z2245⟩,⟨(R u57 Z3033 57),Z7025,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4495,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,(R Z5435 u91 91),Z1740,Z1740⟩,⟨(R u63 Z2420 63),Z6488,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3372,(R Z7233 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3616,(R Z7491 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z4975,Z976,Z976⟩,⟨(R u102 Z1899 102),(R Z5610 u48 48),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2655,(R Z6799 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z415 65),Z3830,(R Z7624 u104 104),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R Z5109 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,(R Z5770 u48 48),Z2161,Z2161⟩,⟨(R u120 Z2852 120),Z6895,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z618,Z4204,(R Z7798 u104 104),Z618⟩,⟨(R u62 Z1520 62),Z5238,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u76 Z2283 76),Z6204,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3118 u122 122),Z7096,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R Z782 u8 8) u48 48),Z4615,(R (R Z782 u8 8) u48 48),(R (R Z782 u8 8) u48 48)⟩,⟨Z1766,(R Z5471 u91 91),Z1766,Z1766⟩,⟨Z2487,(R Z6684 u104 104),Z2487,Z2487⟩,⟨Z3422,(R Z7278 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3670,(R Z7524 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z4997,Z1049,Z1049⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5632 u48 48),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2675,(R Z6821 u68 68),Z2675,Z2675⟩⟩,⟨⟨(R u76 Z467 76),Z3868,Z7674,(R u76 Z467 76)⟩,⟨(R u120 Z1223 120),(R Z5133 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2198,Z5805,Z2198,Z2198⟩,⟨(R u57 Z2935 57),Z6942,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z651,(R Z4334 u91 91),Z651,Z651⟩,⟨(R u95 Z1640 95),Z5271,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2323,Z6292,Z2323,Z2323⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),Z7146,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩⟩,⟨⟨Z811,(R Z4660 u48 48),Z811,Z811⟩,⟨Z1797,(R Z5497 u91 91),Z1797,Z1797⟩,⟨(R u57 Z2524 57),(R Z6729 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3469,(R Z7355 u28 28),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3475,Z7371,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4695,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z5512,Z1813,Z1813⟩,⟨(R u121 Z2544 121),(R Z6735 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z268 u8 8),Z3696,Z7540,(R Z268 u8 8)⟩,⟨Z1058,Z5019,Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z5639,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2686,(R Z6831 u68 68),Z2686,Z2686⟩⟩,⟨⟨(R u90 Z476 90),Z3877,(R Z7691 u28 28),(R u90 Z476 90)⟩,⟨(R u57 Z1248 57),(R Z5151 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2208,(R Z5819 u48 48),Z2208,Z2208⟩,⟨(R u57 Z2945 57),Z6960,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z657,(R Z4347 u91 91),Z657,Z657⟩,⟨Z1651,(R Z5278 u48 48),Z1651,Z1651⟩,⟨Z2332,Z6324,Z2332,Z2332⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7156,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3524,Z7416,(R u65 Z26 65)⟩,⟨(R u90 Z895 90),(R Z4922 u91 91),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1829,Z5546,Z1829,Z1829⟩,⟨Z2589,(R Z6756 u68 68),Z2589,Z2589⟩⟩,⟨⟨(R u7 Z314 7),Z3750,(R Z7578 u28 28),(R u7 Z314 7)⟩,⟨Z1086,Z5049,Z1086,Z1086⟩,⟨(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),(R Z5680 u48 48),(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z2723,(R (R Z6858 u68 68) u104 104),Z2723,Z2723⟩⟩,⟨⟨(R Z515 u12 12),Z4071,Z7722,(R Z515 u12 12)⟩,⟨Z1361,(R (R Z5173 u48 48) u84 84),Z1361,Z1361⟩,⟨Z2233,(R Z5964 u68 68),Z2233,Z2233⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z696,Z4448,Z696,Z696⟩,⟨(R u65 Z1703 65),Z5308,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2386 126),Z6425,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3328,(R Z7197 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3577,(R Z7463 u104 104),(R u1 Z42 1)⟩,⟨Z938,(R (R Z4959 u48 48) u91 91),Z938,Z938⟩,⟨(R (R Z1867 u68 68) u104 104),Z5582,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2640,(R (R Z6783 u28 28) u68 68),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z331 71),Z3801,(R Z7607 u104 104),(R u71 Z331 71)⟩,⟨Z1129,(R (R Z5094 u84 84) u91 91),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z5755,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z2781 62),(R Z6881 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4151 u84 84),(R Z7756 u28 28),(R u76 Z591 76)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5222,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2269,Z6073,Z2269,Z2269⟩,⟨(R (R Z3069 u91 91) u127 127),Z7047,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4564 u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1749 102),(R Z5444 u91 91),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2438,Z6532,Z2438,Z2438⟩,⟨Z3380,(R Z7251 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3635,Z7499,(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,Z4983,Z986,Z986⟩,⟨Z1909,Z5617,Z1909,Z1909⟩,⟨Z2660,(R Z6806 u68 68),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z427 65),Z3840,Z7637,(R u65 Z427 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5118 u84 84),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2180,Z5784,Z2180,Z2180⟩,⟨Z2863,Z6900,Z2863,Z2863⟩⟩,⟨⟨Z631,Z4223,(R Z7810 u104 104),Z631⟩,⟨(R (R u95 (R Z1602 u91 91) 95) u127 127),Z5243,(R (R u95 (R Z1602 u91 91) 95) u127 127),(R (R u95 (R Z1602 u91 91) 95) u127 127)⟩,⟨(R u76 Z2288 76),Z6228,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7105,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z791 76),Z4631,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1773,(R Z5479 u91 91),Z1773,Z1773⟩,⟨(R Z2502 u104 104),(R Z6715 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3430,Z7301,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7381,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z4904 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z5516,Z1817,Z1817⟩,⟨(R u121 Z2551 121),(R Z6741 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u102 Z286 102),Z3713,Z7550,(R u102 Z286 102)⟩,⟨Z1070,(R Z5029 u48 48),Z1070,Z1070⟩,⟨(R u7 Z1993 7),Z5648,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2694,(R Z6835 u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z3881,(R Z7696 u28 28),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5157 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2216,Z5826,Z2216,Z2216⟩,⟨(R u121 Z2954 121),(R Z6966 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z675,(R Z4393 u48 48),Z675,Z675⟩,⟨(R u1 Z1666 1),Z5286,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2344,Z6356,Z2344,Z2344⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7160,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,Z7427,(R u65 Z30 65)⟩,⟨(R u90 Z908 90),Z4927,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1834,Z5557,Z1834,Z1834⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6760 u68 68),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3757,Z7584,(R u71 Z318 71)⟩,⟨Z1098,(R Z5060 u84 84),Z1098,Z1098⟩,⟨(R u57 Z2089 57),Z5685,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2741 u61 61),(R (R Z6864 u68 68) u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4094 u48 48),(R Z7742 u28 28),(R u76 Z526 76)⟩,⟨(R Z1365 u28 28),(R Z5179 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2237,(R Z5984 u68 68),Z2237,Z2237⟩,⟨(R u57 Z3020 57),(R Z7011 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4478,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1714,(R Z5423 u91 91),Z1714,Z1714⟩,⟨(R u126 Z2393 126),Z6441,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3341,(R Z7217 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,Z7472,(R u65 Z67 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4967,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1871,(R Z5591 u48 48),Z1871,Z1871⟩,⟨Z2645,(R (R Z6788 u68 68) u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z363 71),Z3808,Z7616,(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R (R Z5098 u84 84) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z5761 u48 48),Z2136,Z2136⟩,⟨(R u63 Z2836 63),Z6887,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z4163 u48 48) u84 84),(R (R Z7760 u28 28) u104 104),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1490,(R Z5228 u48 48),Z1490,Z1490⟩,⟨Z2274,Z6160,Z2274,Z2274⟩,⟨(R (R Z3094 u28 28) u64 64),Z7064,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4590,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1754,(R Z5448 u91 91),Z1754,Z1754⟩,⟨(R Z2450 u127 127),(R Z6568 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3386,(R Z7255 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3647,Z7508,(R Z165 u12 12)⟩,⟨Z1023,Z4987,Z1023,Z1023⟩,⟨(R u102 Z1955 102),Z5621,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2664,(R Z6811 u68 68),Z2664,Z2664⟩⟩,⟨⟨Z436,Z3859,(R Z7649 u28 28),Z436⟩,⟨(R Z1203 u8 8),(R Z5122 u84 84),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R Z2188 u122 122),Z5792,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u120 Z2913 120),(R Z6912 u104 104),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z638,Z4231,(R Z7825 u104 104),Z638⟩,⟨Z1606,(R Z5251 u48 48),Z1606,Z1606⟩,⟨Z2308,Z6244,Z2308,Z2308⟩,⟨(R u62 Z3191 62),(R Z7123 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z797 76),(R Z4650 u48 48),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1787,(R Z5484 u91 91),Z1787,Z1787⟩,⟨(R Z2506 u104 104),(R Z6720 u68 68),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3446,Z7314,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,Z7386,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4909 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,Z5523,Z1821,Z1821⟩,⟨Z2566,(R Z6745 u68 68),Z2566,Z2566⟩⟩,⟨⟨(R u102 Z291 102),Z3722,Z7555,(R u102 Z291 102)⟩,⟨Z1075,Z5034,Z1075,Z1075⟩,⟨(R u71 Z2016 71),Z5667,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2700,(R (R Z6842 u28 28) u68 68),Z2700,Z2700⟩⟩,⟨⟨Z484,Z3885,Z7712,Z484⟩,⟨(R u90 Z1316 90),(R Z5161 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2221,(R Z5839 u48 48),Z2221,Z2221⟩,⟨(R u121 Z2958 121),Z6976,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z679,Z4403,Z679,Z679⟩,⟨Z1680,(R Z5292 u48 48),Z1680,Z1680⟩,⟨Z2348,Z6376,Z2348,Z2348⟩,⟨Z3319,(R Z7164 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R Z7439 u104 104),(R u65 Z34 65)⟩,⟨Z917,Z4931,Z917,Z917⟩,⟨Z1838,Z5562,Z1838,Z1838⟩,⟨Z2616,(R (R Z6769 u28 28) u68 68),Z2616,Z2616⟩⟩,⟨⟨(R u71 Z322 71),Z3778,(R Z7591 u28 28),(R u71 Z322 71)⟩,⟨Z1105,(R Z5065 u84 84),Z1105,Z1105⟩,⟨(R u57 Z2097 57),(R Z5691 u48 48),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2758,(R (R Z6869 u68 68) u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u76 Z575 76),Z4113,(R Z7748 u28 28),(R u76 Z575 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5208 u91 91),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2241,(R Z6004 u68 68),Z2241,Z2241⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7020,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4487 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u38 38),(R Z5431 u91 91),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u63 Z2413 63),Z6468,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3355,Z7225,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z7478,(R u65 Z71 65)⟩,⟨Z971,(R Z4972 u48 48),Z971,Z971⟩,⟨(R Z1895 u38 38),Z5596,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2649,(R Z6793 u68 68),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z389 1),Z3823,Z7621,(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),(R Z5105 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,Z5766,Z2157,Z2157⟩,⟨(R u63 Z2842 63),(R Z6891 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z606,(R Z4183 u84 84),(R Z7764 u28 28),Z606⟩,⟨(R u62 Z1510 62),Z5233,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2279,Z6188,Z2279,Z2279⟩,⟨Z3107,Z7088,Z3107,Z3107⟩⟩,⟨⟨Z761,Z4602,Z761,Z761⟩,⟨Z1758,(R Z5465 u91 91),Z1758,Z1758⟩,⟨Z2481,Z6664,Z2481,Z2481⟩,⟨Z3413,(R Z7273 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3661,(R Z7517 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z4994,Z1046,Z1046⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5627,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z2669,(R Z6815 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3863,Z7671,(R (R Z461 u12 12) u26 26)⟩,⟨(R u120 Z1212 120),(R Z5129 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2194,(R Z5800 u48 48),Z2194,Z2194⟩,⟨(R u120 (R (R Z2927 u104 104) u118 118) 120),Z6939,(R u120 (R (R Z2927 u104 104) u118 118) 120),(R u120 (R (R Z2927 u104 104) u118 118) 120)⟩⟩,⟨⟨Z647,Z4247,(R Z7834 u104 104),Z647⟩,⟨(R u95 Z1637 95),Z5256,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R Z2319 u61 61),Z6268,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3195 126),(R (R Z7132 u28 28) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z802 76),(R Z4655 u48 48),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1793,(R (R Z5490 u48 48) u91 91),Z1793,Z1793⟩,⟨(R u57 Z2518 57),(R Z6725 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3454,Z7337,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,Z7405,(R u65 Z21 65)⟩,⟨Z877,(R (R Z4914 u48 48) u84 84),Z877,Z877⟩,⟨Z1825,Z5528,Z1825,Z1825⟩,⟨Z2582,(R Z6750 u68 68),Z2582,Z2582⟩⟩,⟨⟨(R u7 Z308 7),Z3735,(R Z7560 u104 104),(R u7 Z308 7)⟩,⟨Z1079,(R Z5040 u48 48),Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z5674,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 Z2709 120),(R (R Z6846 u28 28) u68 68),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z505,Z3927,(R Z7718 u104 104),Z505⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5167 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2226,Z5855,Z2226,Z2226⟩,⟨(R u121 Z2962 121),Z6986,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z685,Z4440,Z685,Z685⟩,⟨(R u65 Z1695 65),Z5298,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2377 126),Z6400,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3324,Z7182,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3550,(R (R Z7448 u28 28) u104 104),(R u1 Z38 1)⟩,⟨Z926,(R Z4952 u91 91),Z926,Z926⟩,⟨Z1852,(R Z5568 u48 48),Z1852,Z1852⟩,⟨Z2632,(R (R Z6774 u68 68) u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z327 71),Z3784,(R Z7595 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5088 u84 84) u91 91),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),Z5698,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2769 u118 118),(R (R Z6875 u68 68) u104 104),(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4131 u84 84) u91 91),(R Z7752 u28 28),(R u76 Z582 76)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5214 u91 91),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2250,Z6032,Z2250,Z2250⟩,⟨(R u57 Z3034 57),Z7026,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4506,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R (R Z5436 u48 48) u91 91),Z1741,Z1741⟩,⟨(R Z2423 u48 48),Z6492,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3373,Z7241,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3619,Z7494,(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z4977,Z977,Z977⟩,⟨(R u102 Z1900 102),Z5611,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2656,(R Z6800 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z418 65),Z3833,(R Z7625 u104 104),(R u65 Z418 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5111 u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2162,(R Z5772 u48 48),Z2162,Z2162⟩,⟨(R u120 Z2854 120),(R Z6896 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z620,Z4206,Z7799,Z620⟩,⟨(R u95 Z1581 95),Z5239,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u76 Z2284 76),Z6208,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3119 u122 122),(R Z7097 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u48 48),(R Z4621 u48 48),(R (R (R Z783 u8 8) u12 12) u48 48),(R (R (R Z783 u8 8) u12 12) u48 48)⟩,⟨Z1767,(R Z5473 u91 91),Z1767,Z1767⟩,⟨Z2490,Z6704,Z2490,Z2490⟩,⟨Z3424,(R Z7283 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3689,(R Z7525 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,Z4998,Z1051,Z1051⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z5633 u48 48),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z2676,(R Z6822 u68 68),Z2676,Z2676⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z3873,Z7675,(R u90 (R u76 Z469 76) 90)⟩,⟨(R u120 Z1224 120),(R Z5134 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2200,Z5807,Z2200,Z2200⟩,⟨(R u57 Z2937 57),(R Z6949 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z652,(R (R Z4342 u48 48) u91 91),Z652,Z652⟩,⟨(R u95 Z1641 95),Z5272,(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨Z2325,Z6300,Z2325,Z2325⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7147 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4666 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,(R Z5501 u91 91),Z1799,Z1799⟩,⟨(R u121 Z2535 121),(R Z6730 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3470,(R Z7356 u28 28),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7372 u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4703,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z5513,Z1814,Z1814⟩,⟨(R u121 Z2547 121),(R Z6737 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3707,Z7546,(R (R Z269 u8 8) u38 38)⟩,⟨Z1060,(R Z5022 u48 48),Z1060,Z1060⟩,⟨(R u7 Z1987 7),Z5641,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2689 u56 56),(R Z6832 u68 68),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u76 Z477 76),Z3878,(R (R Z7692 u28 28) u104 104),(R u76 Z477 76)⟩,⟨(R u57 Z1250 57),(R Z5152 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2209,(R Z5821 u48 48),Z2209,Z2209⟩,⟨(R u57 Z2946 57),(R Z6961 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z663,(R Z4351 u91 91),Z663,Z663⟩,⟨(R Z1658 u94 94),Z5280,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2334,Z6328,Z2334,Z2334⟩,⟨(R u126 Z3302 126),Z7157,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3525,Z7417,(R u65 Z27 65)⟩,⟨Z897,Z4923,Z897,Z897⟩,⟨Z1830,Z5547,Z1830,Z1830⟩,⟨Z2590,(R Z6757 u68 68),Z2590,Z2590⟩⟩,⟨⟨(R u7 Z315 7),Z3753,Z7581,(R u7 Z315 7)⟩,⟨Z1088,Z5052,Z1088,Z1088⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),Z5681,(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨Z2726,(R Z6859 u68 68),Z2726,Z2726⟩⟩,⟨⟨(R Z518 u12 12),Z4082,(R Z7723 u104 104),(R Z518 u12 12)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5174 u48 48) u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2234,(R Z5968 u68 68),Z2234,Z2234⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6996 u28 28) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z699 u94 94),Z4451,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5418 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6428,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3333,(R Z7205 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,Z7468,(R u1 Z43 1)⟩,⟨Z940,(R Z4960 u91 91),Z940,Z940⟩,⟨(R Z1868 u68 68),Z5588,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2642,(R Z6785 u68 68),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z332 71),Z3803,Z7612,(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5095 u48 48) u84 84) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z5756,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z2790 62),Z6884,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4154 u84 84),(R Z7757 u28 28),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u95 Z1484 95),Z5223,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2271,Z6080,Z2271,Z2271⟩,⟨Z3071,(R Z7048 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z742 71),Z4567,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1750 102),(R Z5445 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2440,(R Z6544 u28 28),Z2440,Z2440⟩,⟨Z3382,(R (R Z7252 u28 28) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3642,(R Z7502 u28 28),(R (R Z162 u8 8) u12 12)⟩,⟨Z989,(R Z4984 u48 48),Z989,Z989⟩,⟨Z1911,(R Z5618 u48 48),Z1911,Z1911⟩,⟨Z2661,(R Z6807 u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z428 65),Z3841,Z7639,(R u65 Z428 65)⟩,⟨Z1182,(R Z5119 u84 84),Z1182,Z1182⟩,⟨(R Z2183 u122 122),(R Z5789 u48 48),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2877 u127 127),(R Z6907 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z632,(R Z4225 u48 48),Z7821,Z632⟩,⟨(R (R u95 Z1603 95) u127 127),Z5245,(R (R u95 Z1603 95) u127 127),(R (R u95 Z1603 95) u127 127)⟩,⟨Z2289,Z6232,Z2289,Z2289⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7112,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z794,Z4643,Z794,Z794⟩,⟨Z1776,(R (R Z5481 u48 48) u91 91),Z1776,Z1776⟩,⟨Z2503,(R Z6716 u68 68),Z2503,Z2503⟩,⟨Z3441,Z7303,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R Z7383 u104 104),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z4906 u84 84) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5517,Z1818,Z1818⟩,⟨Z2560,(R Z6742 u68 68),Z2560,Z2560⟩⟩,⟨⟨Z287,Z3715,Z7551,Z287⟩,⟨Z1072,Z5030,Z1072,Z1072⟩,⟨(R u7 Z1995 7),Z5664,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2695,(R Z6837 u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u76 Z481 76),Z3882,Z7705,(R u76 Z481 76)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5158 u48 48) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2217,Z5830,Z2217,Z2217⟩,⟨(R u121 Z2955 121),Z6967,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z676,(R Z4395 u48 48),Z676,Z676⟩,⟨(R u1 Z1672 1),Z5287,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2345,Z6360,Z2345,Z2345⟩,⟨(R u126 Z3306 126),Z7161,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7428,(R u65 Z31 65)⟩,⟨Z909,Z4928,Z909,Z909⟩,⟨Z1835,(R Z5559 u48 48),Z1835,Z1835⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6762 u68 68),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z3763,Z7586,(R u71 Z319 71)⟩,⟨Z1101,(R Z5061 u84 84),Z1101,Z1101⟩,⟨(R u57 Z2091 57),(R Z5687 u48 48),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2743 u61 61),(R Z6865 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z532,(R Z4095 u48 48),(R (R Z7743 u28 28) u104 104),Z532⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5181 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2238,(R Z5988 u68 68),Z2238,Z2238⟩,⟨(R u57 Z3021 57),Z7016,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4480,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1720,(R (R Z5424 u48 48) u91 91),Z1720,Z1720⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6452,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3351,Z7220,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,(R Z7474 u104 104),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),Z4969,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1883,Z5592,Z1883,Z1883⟩,⟨Z2646,(R Z6790 u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z368 71),Z3809,(R Z7618 u104 104),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R (R Z5100 u84 84) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2141,Z5762,Z2141,Z2141⟩,⟨Z2837,Z6888,Z2837,Z2837⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4165 u84 84),(R (R Z7761 u28 28) u104 104),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1498 u94 94),Z5229,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u76 Z2275 76),Z6172,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7076,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4594 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1755 102),(R Z5449 u91 91),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2451 u127 127),(R Z6636 u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3388,Z7265,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3649,(R Z7512 u28 28),(R (R Z166 u8 8) u12 12)⟩,⟨Z1028,Z4989,Z1028,Z1028⟩,⟨(R u102 Z1957 102),Z5623,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2665,(R Z6812 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z440,Z3860,(R Z7650 u28 28),Z440⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z5123 u84 84),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨Z2189,(R Z5796 u48 48),Z2189,Z2189⟩,⟨(R u120 Z2922 120),Z6925,(R u120 Z2922 120),(R u120 Z2922 120)⟩⟩,⟨⟨Z641,Z4232,Z7827,Z641⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5252,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2310,Z6248,Z2310,Z2310⟩,⟨(R u62 Z3192 62),Z7126,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z798,(R Z4651 u48 48),Z798,Z798⟩,⟨Z1788,(R Z5486 u91 91),Z1788,Z1788⟩,⟨Z2507,(R (R Z6721 u28 28) u68 68),Z2507,Z2507⟩,⟨Z3449,(R Z7322 u28 28),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3510,Z7387,(R u1 Z17 1)⟩,⟨Z859,(R Z4911 u84 84),Z859,Z859⟩,⟨Z1822,Z5524,Z1822,Z1822⟩,⟨Z2572,(R Z6746 u68 68),Z2572,Z2572⟩⟩,⟨⟨(R u102 Z292 102),Z3725,Z7556,(R u102 Z292 102)⟩,⟨Z1076,(R Z5036 u48 48),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z5668,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2703 120),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u90 Z485 90),Z3886,(R Z7713 u104 104),(R u90 Z485 90)⟩,⟨(R u90 Z1322 90),(R Z5163 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2222,(R Z5841 u48 48),Z2222,Z2222⟩,⟨(R u121 Z2959 121),Z6978,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z680,Z4415,Z680,Z680⟩,⟨(R u65 Z1689 65),(R Z5293 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2354 62),Z6380,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3321,(R Z7165 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3546,Z7442,Z35⟩,⟨Z919,Z4932,Z919,Z919⟩,⟨Z1842,Z5564,Z1842,Z1842⟩,⟨Z2619,(R Z6771 u68 68),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z324 71),Z3780,(R (R Z7592 u28 28) u104 104),(R u71 Z324 71)⟩,⟨Z1108,(R (R Z5066 u48 48) u84 84),Z1108,Z1108⟩,⟨(R u57 Z2099 57),Z5693,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2761,(R Z6871 u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u76 Z576 76),Z4114,(R (R Z7749 u28 28) u104 104),(R u76 Z576 76)⟩,⟨(R u76 Z1439 76),(R Z5209 u91 91),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2242,(R Z6008 u68 68),Z2242,Z2242⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7022 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4488 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u38 38),(R Z5433 u91 91),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u63 Z2415 63),Z6472,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3357,(R Z7228 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7481 u104 104),Z88⟩,⟨Z973,Z4973,Z973,Z973⟩,⟨Z1897,Z5608,Z1897,Z1897⟩,⟨Z2651,(R Z6795 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z392 1),Z3824,Z7622,(R u1 Z392 1)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5107 u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2159,(R Z5768 u48 48),Z2159,Z2159⟩,⟨(R u63 Z2843 63),Z6893,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z609,(R Z4195 u91 91),(R Z7766 u28 28),Z609⟩,⟨(R u62 Z1515 62),Z5235,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2280,Z6192,Z2280,Z2280⟩,⟨Z3114,Z7089,Z3114,Z3114⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z4603,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1762,(R (R Z5466 u48 48) u91 91),Z1762,Z1762⟩,⟨Z2484,Z6672,Z2484,Z2484⟩,⟨Z3415,Z7274,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3663,Z7518,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R Z4995 u48 48),Z1047,Z1047⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5628,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z2670,(R Z6816 u68 68),Z2670,Z2670⟩⟩,⟨⟨(R Z462 u12 12),Z3864,Z7672,(R Z462 u12 12)⟩,⟨(R u120 Z1217 120),(R (R Z5131 u48 48) u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2196,Z5802,Z2196,Z2196⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6940,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨Z649,(R Z4315 u91 91),(R Z7835 u104 104),Z649⟩,⟨(R u95 Z1638 95),Z5269,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R Z2320 u61 61),Z6269,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3198 126),(R Z7133 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z803 76),(R Z4657 u48 48),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1794,(R (R Z5492 u48 48) u91 91),Z1794,Z1794⟩,⟨(R u57 Z2521 57),(R (R Z6726 u68 68) u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3456,Z7346,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R Z7406 u104 104),(R u65 Z22 65)⟩,⟨(R Z885 u26 26),(R Z4915 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1826,Z5530,Z1826,Z1826⟩,⟨Z2584,(R Z6751 u68 68),Z2584,Z2584⟩⟩,⟨⟨(R u7 Z309 7),Z3737,(R Z7568 u28 28),(R u7 Z309 7)⟩,⟨Z1080,Z5042,Z1080,Z1080⟩,⟨(R u71 Z2023 71),Z5675,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2716 u84 84),(R (R Z6847 u28 28) u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z506,Z3939,Z7719,Z506⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5168 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2228,Z5858,Z2228,Z2228⟩,⟨(R u121 Z2963 121),(R Z6987 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z687,(R Z4442 u48 48),Z687,Z687⟩,⟨(R u65 Z1698 65),Z5299,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2380 126),(R Z6409 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3325,(R Z7183 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R Z7449 u28 28),(R u1 Z39 1)⟩,⟨Z928,(R Z4953 u91 91),Z928,Z928⟩,⟨Z1858,(R Z5570 u48 48),Z1858,Z1858⟩,⟨Z2635,(R Z6779 u68 68),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z328 71),Z3786,(R Z7596 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5090 u84 84) u91 91),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),Z5700,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2770 u118 118),(R (R Z6876 u68 68) u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4135 u84 84),(R Z7753 u28 28),(R u76 Z584 76)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5215 u48 48) u91 91),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2256,Z6056,Z2256,Z2256⟩,⟨(R u121 Z3046 121),(R Z7028 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4554,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1743 102),(R Z5437 u91 91),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2428,Z6508,Z2428,Z2428⟩,⟨Z3375,Z7242,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3620,Z7495,(R u7 (R u1 Z101 1) 7)⟩,⟨Z980,Z4979,Z980,Z980⟩,⟨(R u102 Z1902 102),Z5612,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2657,(R (R Z6801 u68 68) u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z421 65),Z3835,Z7628,(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R Z5113 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,Z5775,Z2164,Z2164⟩,⟨(R u120 Z2855 120),Z6897,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z621,Z4207,Z7800,Z621⟩,⟨(R u95 Z1582 95),(R Z5240 u48 48),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2285,Z6212,Z2285,Z2285⟩,⟨(R Z3120 u122 122),Z7100,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z785 76),(R Z4622 u48 48),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1768,(R (R Z5474 u48 48) u91 91),Z1768,Z1768⟩,⟨Z2493,Z6708,Z2493,Z2493⟩,⟨Z3425,(R Z7284 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3690,(R (R Z7526 u28 28) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,Z5000,Z1053,Z1053⟩,⟨Z1977,(R Z5634 u48 48),Z1977,Z1977⟩,⟨Z2680,(R Z6823 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u76 Z470 76),Z3874,Z7677,(R u76 Z470 76)⟩,⟨(R u120 Z1228 120),(R Z5136 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2202,Z5809,Z2202,Z2202⟩,⟨(R u57 Z2939 57),Z6953,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z653,(R (R Z4343 u48 48) u91 91),Z653,Z653⟩,⟨(R u95 Z1642 95),Z5273,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨Z2326,Z6304,Z2326,Z2326⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7152,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4667 u48 48),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,(R Z5504 u91 91),Z1803,Z1803⟩,⟨(R u121 Z2538 121),(R Z6731 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3471,(R (R Z7357 u28 28) u104 104),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,Z7377,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4704,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R Z5514 u48 48),Z1815,Z1815⟩,⟨(R u121 Z2548 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3708,(R Z7547 u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨Z1064,Z5023,Z1064,Z1064⟩,⟨(R u7 Z1990 7),Z5643,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2691 u56 56),(R Z6833 u68 68),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z3879,(R Z7693 u28 28),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u57 Z1251 57),(R Z5153 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2210,Z5823,Z2210,Z2210⟩,⟨(R u57 Z2947 57),Z6964,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z665,Z4375,Z665,Z665⟩,⟨Z1659,Z5283,Z1659,Z1659⟩,⟨Z2336,Z6340,Z2336,Z2336⟩,⟨(R u126 Z3303 126),(R Z7158 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R Z7418 u104 104),(R u65 Z28 65)⟩,⟨(R u90 Z899 90),Z4924,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1831,Z5549,Z1831,Z1831⟩,⟨Z2602,(R Z6758 u68 68),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z316 7),Z3754,Z7582,(R u7 Z316 7)⟩,⟨Z1092,(R (R Z5058 u84 84) u91 91),Z1092,Z1092⟩,⟨Z2083,Z5682,Z2083,Z2083⟩,⟨Z2735,(R Z6861 u68 68),Z2735,Z2735⟩⟩,⟨⟨Z519,Z4086,(R Z7725 u104 104),Z519⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5176 u48 48) u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2235,(R Z5976 u68 68),Z2235,Z2235⟩,⟨Z3018,(R Z6997 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z701 u94 94),Z4463,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1706,(R Z5419 u91 91),Z1706,Z1706⟩,⟨(R u126 Z2390 126),(R Z6432 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3337,Z7209,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z7469 u104 104),(R u1 Z44 1)⟩,⟨Z941,(R Z4964 u91 91),Z941,Z941⟩,⟨(R (R Z1869 u68 68) u104 104),Z5589,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2643,(R Z6786 u68 68),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z333 71),Z3805,(R Z7613 u104 104),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R (R Z5096 u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z5757,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6885,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4159 u84 84),(R Z7758 u28 28),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u95 Z1485 95),Z5225,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u76 Z2272 76),Z6092,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3092 u64 64),Z7062,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4571,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u102 Z1751 102),(R Z5446 u91 91),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2448 u127 127),(R Z6548 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3384,(R Z7253 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3644,Z7505,(R (R Z163 u8 8) u12 12)⟩,⟨(R Z992 u28 28),Z4985,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1914,Z5619,Z1914,Z1914⟩,⟨Z2662,(R (R Z6808 u28 28) u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z430 65),Z3854,(R Z7646 u28 28),(R u65 Z430 65)⟩,⟨Z1187,(R (R Z5120 u48 48) u84 84),Z1187,Z1187⟩,⟨(R Z2185 u122 122),Z5790,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u120 Z2909 120),Z6910,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z635,(R Z4226 u48 48),Z7822,Z635⟩,⟨(R (R u95 (R Z1604 u91 91) 95) u127 127),Z5248,(R (R u95 (R Z1604 u91 91) 95) u127 127),(R (R u95 (R Z1604 u91 91) 95) u127 127)⟩,⟨Z2295,Z6236,Z2295,Z2295⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7121,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z795 76),Z4644,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1779,(R Z5482 u91 91),Z1779,Z1779⟩,⟨(R Z2504 u104 104),(R Z6717 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3443,(R Z7310 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,Z7384,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z4907 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,Z5519,Z1819,Z1819⟩,⟨Z2561,(R (R Z6743 u68 68) u104 104),Z2561,Z2561⟩⟩,⟨⟨(R u102 Z288 102),Z3716,(R Z7552 u104 104),(R u102 Z288 102)⟩,⟨Z1073,Z5031,Z1073,Z1073⟩,⟨(R u7 Z1996 7),(R Z5665 u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2697 120),(R (R Z6840 u28 28) u68 68),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z3883,Z7706,(R u90 (R u76 Z482 76) 90)⟩,⟨(R u121 Z1279 121),(R Z5159 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z5833,Z2219,Z2219⟩,⟨(R u121 Z2956 121),Z6969,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z677,(R Z4396 u48 48),Z677,Z677⟩,⟨(R u1 Z1674 1),Z5288,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2346,(R Z6364 u28 28),Z2346,Z2346⟩,⟨Z3317,Z7162,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,Z7437,(R u65 Z32 65)⟩,⟨(R u90 Z910 90),Z4929,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1836,Z5560,Z1836,Z1836⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6764 u68 68),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z3775,(R Z7589 u28 28),(R u71 Z320 71)⟩,⟨Z1102,(R Z5063 u84 84),Z1102,Z1102⟩,⟨(R u57 Z2093 57),(R Z5688 u48 48),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2744 u61 61),(R Z6866 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R Z545 u91 91),Z4100,(R Z7744 u28 28),(R Z545 u91 91)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5185 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2239,(R (R Z5989 u28 28) u68 68),Z2239,Z2239⟩,⟨(R u57 Z3022 57),(R Z7017 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z705,Z4482,Z705,Z705⟩,⟨Z1726,(R Z5425 u91 91),Z1726,Z1726⟩,⟨Z2401,(R Z6456 u28 28),Z2401,Z2401⟩,⟨Z3352,Z7221,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,Z7476,(R u65 Z69 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4970,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1893 u38 38),Z5593,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2647,(R Z6791 u68 68),Z2647,Z2647⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z3811,Z7619,(R (R Z386 u68 68) u104 104)⟩,⟨(R u7 Z1148 7),(R Z5102 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2147,Z5763,Z2147,Z2147⟩,⟨(R u63 Z2839 63),Z6889,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z599,(R Z4167 u84 84),(R (R Z7762 u28 28) u104 104),Z599⟩,⟨(R u62 Z1504 62),Z5230,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u76 Z2277 76),Z6180,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3102,(R Z7077 u104 104),Z3102,Z3102⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4595 u48 48),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u102 Z1756 102),(R Z5450 u91 91),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2452 u127 127),Z6644,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3390,(R Z7267 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z194,Z3651,Z7515,Z194⟩,⟨Z1032,Z4992,Z1032,Z1032⟩,⟨(R u102 Z1959 102),(R Z5625 u48 48),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2666,(R (R Z6813 u68 68) u104 104),Z2666,Z2666⟩⟩,⟨⟨Z447,Z3861,Z7667,Z447⟩,⟨(R (R Z1206 u8 8) u56 56),(R Z5125 u84 84),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨Z2191,(R Z5797 u48 48),Z2191,Z2191⟩,⟨(R u120 (R (R Z2925 u104 104) u118 118) 120),Z6926,(R u120 (R (R Z2925 u104 104) u118 118) 120),(R u120 (R (R Z2925 u104 104) u118 118) 120)⟩⟩,⟨⟨Z644,Z4235,Z7828,Z644⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5253,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2316 u61 61),Z6252,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u62 Z3193 62),(R Z7130 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z800,(R Z4652 u48 48),Z800,Z800⟩,⟨Z1790,(R (R Z5488 u48 48) u91 91),Z1790,Z1790⟩,⟨(R u57 Z2509 57),(R Z6723 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,Z7325,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,(R Z7401 u28 28),(R u1 Z18 1)⟩,⟨Z864,(R Z4912 u84 84),Z864,Z864⟩,⟨Z1823,(R Z5525 u48 48),Z1823,Z1823⟩,⟨Z2576,(R Z6747 u68 68),Z2576,Z2576⟩⟩,⟨⟨(R u102 Z293 102),Z3729,(R Z7557 u104 104),(R u102 Z293 102)⟩,⟨Z1077,(R Z5037 u48 48),Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z5670,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2704 120),(R (R Z6844 u28 28) u68 68),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u90 Z486 90),Z3899,Z7714,(R u90 Z486 90)⟩,⟨(R u90 Z1328 90),(R (R Z5165 u48 48) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2223,(R Z5845 u48 48),Z2223,Z2223⟩,⟨(R u121 Z2960 121),Z6980,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z682,Z4422,Z682,Z682⟩,⟨(R u65 Z1692 65),(R Z5294 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2358 62),Z6392,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3322,(R Z7166 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,(R Z7446 u28 28),(R u1 Z36 1)⟩,⟨Z922,Z4933,Z922,Z922⟩,⟨Z1846,(R Z5566 u48 48),Z1846,Z1846⟩,⟨Z2620,(R Z6772 u68 68),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z325 71),Z3782,(R Z7593 u28 28),(R u71 Z325 71)⟩,⟨Z1114,(R Z5067 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2112 121),Z5694,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2766 u118 118),(R Z6873 u68 68),(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u76 Z578 76),Z4115,(R Z7750 u28 28),(R u76 Z578 76)⟩,⟨Z1447,(R Z5210 u91 91),Z1447,Z1447⟩,⟨Z2244,(R (R Z6012 u68 68) u104 104),Z2244,Z2244⟩,⟨(R u57 Z3032 57),Z7023,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4494,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1739 102),(R Z5434 u91 91),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u63 Z2417 63),Z6484,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3359,Z7232,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3615,Z7490,(R u7 (R u1 Z89 1) 7)⟩,⟨Z974,Z4974,Z974,Z974⟩,⟨(R u102 Z1898 102),Z5609,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2652,(R (R Z6796 u28 28) u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z398 1),Z3825,(R Z7623 u104 104),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R (R Z5108 u48 48) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2160,(R Z5769 u48 48),Z2160,Z2160⟩,⟨(R Z2848 u56 56),Z6894,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z615,Z4199,(R Z7767 u28 28),Z615⟩,⟨(R u62 Z1516 62),Z5237,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u76 Z2281 76),(R Z6196 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3117,(R Z7090 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u48 48),Z4614,(R (R (R Z780 u8 8) u12 12) u48 48),(R (R (R Z780 u8 8) u12 12) u48 48)⟩,⟨Z1765,(R Z5467 u91 91),Z1765,Z1765⟩,⟨Z2486,(R Z6680 u104 104),Z2486,Z2486⟩,⟨Z3417,Z7276,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3665,Z7520,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1048,Z4996,Z1048,Z1048⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5630,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z2674,(R (R Z6819 u28 28) u68 68),Z2674,Z2674⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z3866,(R Z7673 u104 104),(R (R Z464 u12 12) u26 26)⟩,⟨Z1222,(R Z5132 u84 84),Z1222,Z1222⟩,⟨Z2197,Z5803,Z2197,Z2197⟩,⟨(R u120 (R (R Z2930 u104 104) u118 118) 120),(R Z6941 u104 104),(R u120 (R (R Z2930 u104 104) u118 118) 120),(R u120 (R (R Z2930 u104 104) u118 118) 120)⟩⟩,⟨⟨Z650,(R Z4322 u91 91),(R Z7844 u104 104),Z650⟩,⟨(R u95 Z1639 95),(R Z5270 u48 48),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R Z2321 u61 61),Z6272,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3202 126),Z7145,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z808,(R Z4659 u48 48),Z808,Z808⟩,⟨Z1796,(R Z5494 u91 91),Z1796,Z1796⟩,⟨(R u57 Z2522 57),(R Z6728 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3458,Z7347,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,Z7412,(R u65 Z23 65)⟩,⟨Z887,(R Z4916 u84 84),Z887,Z887⟩,⟨Z1827,Z5542,Z1827,Z1827⟩,⟨Z2585,(R Z6753 u68 68),Z2585,Z2585⟩⟩,⟨⟨(R u7 Z310 7),Z3739,Z7571,(R u7 Z310 7)⟩,⟨Z1082,Z5043,Z1082,Z1082⟩,⟨(R (R (R Z2052 u8 8) u38 38) u48 48),Z5676,(R (R (R Z2052 u8 8) u38 38) u48 48),(R (R (R Z2052 u8 8) u38 38) u48 48)⟩,⟨Z2719,(R Z6856 u68 68),Z2719,Z2719⟩⟩,⟨⟨Z512,(R Z3947 u48 48),Z7720,Z512⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5170 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2230,Z5864,Z2230,Z2230⟩,⟨(R (R u121 Z2964 121) u122 122),Z6988,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z689,(R Z4443 u48 48),Z689,Z689⟩,⟨(R u65 Z1700 65),Z5301,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6412 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3326,Z7195,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R Z7451 u28 28),(R u1 Z40 1)⟩,⟨Z932,(R Z4954 u91 91),Z932,Z932⟩,⟨(R Z1865 u104 104),Z5575,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2637,(R Z6780 u68 68),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z329 71),Z3789,Z7605,(R u71 Z329 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5092 u84 84) u91 91),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),Z5703,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2771,(R Z6878 u68 68),Z2771,Z2771⟩⟩,⟨⟨(R u76 Z585 76),(R Z4142 u84 84),(R (R Z7754 u28 28) u104 104),(R u76 Z585 76)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5216 u91 91),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6060,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u121 Z3047 121),(R Z7029 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4561 u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1744 102),(R Z5438 u91 91),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2429,Z6512,Z2429,Z2429⟩,⟨Z3376,(R Z7243 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3627,(R Z7496 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z4981,Z982,Z982⟩,⟨(R u102 Z1903 102),Z5613,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2658,(R Z6802 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),Z3837,(R Z7633 u28 28),(R u65 Z422 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5115 u84 84),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2173,Z5777,Z2173,Z2173⟩,⟨(R u120 Z2857 120),Z6898,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z625,Z4208,Z7801,Z625⟩,⟨(R u95 (R Z1600 u91 91) 95),Z5241,(R u95 (R Z1600 u91 91) 95),(R u95 (R Z1600 u91 91) 95)⟩,⟨(R u76 Z2286 76),(R Z6216 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3121 u122 122),Z7101,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z788,(R Z4623 u48 48),Z788,Z788⟩,⟨Z1770,(R Z5475 u91 91),Z1770,Z1770⟩,⟨Z2499,(R Z6713 u68 68),Z2499,Z2499⟩,⟨Z3427,(R Z7285 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3691,(R Z7529 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z5014 u48 48),Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R Z5636 u48 48),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2681,(R (R Z6824 u68 68) u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u90 Z472 90),Z3875,(R Z7689 u28 28),(R u90 Z472 90)⟩,⟨(R Z1229 u84 84),(R Z5149 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2204,(R Z5817 u48 48),Z2204,Z2204⟩,⟨(R u57 Z2940 57),(R Z6954 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z654,(R (R Z4344 u48 48) u91 91),Z654,Z654⟩,⟨Z1649,Z5275,Z1649,Z1649⟩,⟨Z2328,Z6308,Z2328,Z2328⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7153 u104 104),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4675,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z5509,Z1805,Z1805⟩,⟨(R u121 Z2541 121),(R Z6732 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3472,(R Z7358 u28 28),Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40119 ok40119)
