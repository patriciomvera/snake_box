import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s11555 : Store4 := (node (node (node (node (node (lf 90117) (lf 4362575931) (lf 9060532235) (lf 6125057697579801018376)) (node (lf 1433759) (lf 1495239061920104460) (lf 112155958018059) (lf 8781559983183671934988)) (node (lf 2080595991) (lf 131407546245291) (lf 105564391079976) (lf 2080595991)) (node (lf 8633913991695816810634) (lf 3244321) (lf 12483067962) (lf 8633913991695816810634))) (node (node (lf 2483134469) (lf 864796144299262110) (lf 11543085067) (lf 7674737322161552801800)) (node (lf 1543675923) (lf 131955422757008) (lf 6711672843) (lf 8191102050933888303130)) (node (lf 12953329821) (lf 7584211051) (lf 6862999537914772619308) (lf 12953329821)) (node (lf 3288719399) (lf 3506491) (lf 835680) (lf 3288719399))) (node (node (lf 1368199) (lf 13624713411) (lf 98962892029963) (lf 7674539165976971395084)) (node (lf 10805747849) (lf 14899822746) (lf 7084324429206577840156) (lf 6272631663363885400096)) (node (lf 810742502202319010) (lf 132507124760752) (lf 12080283700) (lf 810742502202319010)) (node (lf 132503030849705) (lf 3375457) (lf 918839883811356736) (lf 132503030849705))) (node (node (lf 95118293082253) (lf 5436399685) (lf 15704342539) (lf 7231889365801174908940)) (node (lf 10478020865789331144716) (lf 6778560549) (lf 837755299040804892) (lf 7674701312056231444522)) (node (lf 3288670247) (lf 3416479) (lf 98962758074420) (lf 3288670247)) (node (lf 3557072917) (lf 3449251) (lf 131948912345184) (lf 3557072917)))) (node (node (node (lf 1335429) (lf 4362575925) (lf 864776894657298443) (lf 7453232278088559411208)) (node (lf 2214731785) (lf 130305886871693) (lf 1053954470104891403) (lf 7453223277486374420500)) (node (lf 12819095707) (lf 130857723322538) (lf 11275108392) (lf 12819095707)) (node (lf 11068316686594672508940) (lf 3375405) (lf 12885721152) (lf 11068316686594672508940))) (node (node (lf 10000343173) (lf 4362592317) (lf 918828887084204043) (lf 8191291192222633558024)) (node (lf 1220629) (lf 1531287650685304900) (lf 128649974808587) (lf 7453250302382673575962)) (node (lf 11208532131) (lf 16108085482) (lf 810742497637990444) (lf 11208532131)) (node (lf 11879702695) (lf 3440973) (lf 16107044966) (lf 11879702695))) (node (node (lf 1138699) (lf 5704884293) (lf 12483387450) (lf 7305631306099873546252)) (node (lf 87970997764232) (lf 1826911) (lf 774704904525938716) (lf 7453250305681208459296)) (node (lf 10846892702916925472774) (lf 958565) (lf 12080431156) (lf 10846892702916925472774)) (node (lf 106114751766673) (lf 3490145) (lf 112156897607756) (lf 106114751766673))) (node (node (lf 7526974222789667537028) (lf 5436399625) (lf 102260353220619) (lf 7453277316283856453644)) (node (lf 121506572230797) (lf 7584145509) (lf 1080949679992766492) (lf 7305793463174249873470)) (node (lf 335881) (lf 3195149) (lf 1080962874132316212) (lf 335881)) (node (lf 12148048020) (lf 3391869) (lf 855777395541000234) (lf 12148048020)))) (node (node (node (lf 1335435) (lf 4094074909) (lf 85768349646859) (lf 7674611221371986198536)) (node (lf 10805715085) (lf 1712209) (lf 6711574539) (lf 8191237156723686408214)) (node (lf 1318945) (lf 16175177963) (lf 837761895439482920) (lf 1318945)) (node (lf 130303739125901) (lf 3522861) (lf 786516) (lf 130303739125901))) (node (node (lf 13221601413) (lf 4362575905) (lf 94564845453323) (lf 8781325796003048243212)) (node (lf 12147925139) (lf 1540282755446358086) (lf 1080992560946429963) (lf 7674638252865355120666)) (node (lf 29140078370853) (lf 7584210993) (lf 7084387488397454164012) (lf 29140078370853)) (node (lf 12819226795) (lf 3375445) (lf 918836584336949306) (lf 12819226795))) (node (node (lf 614411) (lf 13691822274) (lf 1138772) (lf 7231862344203410636812)) (node (lf 12550660251) (lf 193520556818512) (lf 810733700471226396) (lf 7453250307880231714852)) (node (lf 95668787273862) (lf 1941725) (lf 837768493448773684) (lf 95668787273862)) (node (lf 132503030800529) (lf 3506533) (lf 131948912345172) (lf 132503030800529))) (node (node (lf 139275) (lf 565257) (lf 1080966172666970123) (lf 7453367388276404027404)) (node (lf 720662262378037388) (lf 7584145449) (lf 1080949679992864796) (lf 720662262378037388)) (node (lf 96768366002312) (lf 3277079) (lf 98962892423220) (lf 96768366002312)) (node (lf 20938489896) (lf 3506557) (lf 7231754255613330292744) (lf 20938489896)))) (node (node (node (lf 7158066364012550996100) (lf 106115691405487) (lf 1080949679992307723) (lf 7674701293364533772296)) (node (lf 11879456905) (lf 7584096337) (lf 9060515926) (lf 6272631660065350516762)) (node (lf 10625756967207516225552) (lf 16175177901) (lf 918826689671823400) (lf 10625756967207516225552)) (node (lf 130303739076749) (lf 3309881) (lf 819286) (lf 130303739076749))) (node (node (lf 188423) (lf 106115624206496) (lf 918833285130780683) (lf 6493947545257412608012)) (node (lf 1237015) (lf 14899970250) (lf 756690505076899868) (lf 8781505947684724785178)) (node (lf 99517145063587) (lf 132507191877809) (lf 864785692898099244) (lf 99517145063587)) (node (lf 35737416605737) (lf 3359063) (lf 1080966172667199546) (lf 35737416605737))) (node (node (lf 1663115) (lf 1630279) (lf 786443) (lf 7453232280287582666764)) (node (lf 18143888236557) (lf 6913040483) (lf 10469818396) (lf 7453340379872779288612)) (node (lf 22542605918217) (lf 25636487230) (lf 918833285667848244) (lf 22542605918217)) (node (lf 8855301943827497320592) (lf 3539307) (lf 6845923414) (lf 8855301943827497320592))) (node (node (lf 1433745) (lf 15772262603) (lf 105559559241739) (lf 8191246158425383026700)) (node (lf 990879889489035404) (lf 61030076604459) (lf 6862999535715749363752) (lf 990879889489035404)) (node (lf 129205167038635) (lf 3473693) (lf 1080962874132447284) (lf 129205167038635)) (node (lf 105015911211163) (lf 3408255) (lf 7674539163777948139528) (lf 105015911211163))))) (node (node (node (node (lf 286731) (lf 4094124085) (lf 774704900767711243) (lf 7231862342004387381256)) (node (lf 783713206245867654) (lf 1495237412451287052) (lf 112156629106699) (lf 8781650055176219508748)) (node (lf 10805829787) (lf 130307900137643) (lf 11274977320) (lf 10805829787)) (node (lf 8633913990596238000266) (lf 3277089) (lf 12483084346) (lf 8633913990596238000266))) (node (node (lf 4630618117) (lf 105565935485086) (lf 11543863340) (lf 8191246156226359771144)) (node (lf 1812127763) (lf 16107839632) (lf 6845890571) (lf 6494019610548032061466)) (node (lf 106113677893777) (lf 7584211047) (lf 810742496564248620) (lf 106113677893777)) (node (lf 3154468903) (lf 3522875) (lf 16107044960) (lf 3154468903))) (node (node (lf 1630343) (lf 13624729795) (lf 1053941275965161483) (lf 8191048000041778364428)) (node (lf 1319061) (lf 1810637) (lf 774704903452196892) (lf 7453223284083444187168)) (node (lf 774711505958748292) (lf 132506990543024) (lf 12080300084) (lf 774711505958748292)) (node (lf 132504104607919) (lf 3408225) (lf 105559827841088) (lf 132504104607919))) (node (node (lf 95118293049477) (lf 581701) (lf 16107044875) (lf 7305676342096147333132)) (node (lf 88521223397517) (lf 13134604253569890156580) (lf 864776897073512476) (lf 7453367404769078444074)) (node (lf 335911) (lf 3383707) (lf 98962892292148) (lf 335911)) (node (lf 33538661720085) (lf 3187075) (lf 1080992560946430048) (lf 33538661720085)))) (node (node (node (lf 1597573) (lf 4362575917) (lf 918820090991050763) (lf 7674593206973476683784)) (node (lf 5435957257) (lf 130306155323533) (lf 1080976068271767563) (lf 7453232284685629177876)) (node (lf 14966579355) (lf 1071986469458493610) (lf 11275124776) (lf 14966579355)) (node (lf 11068316684945203691532) (lf 3391789) (lf 12885737536) (lf 11068316684945203691532))) (node (node (lf 11074084997) (lf 4362592305) (lf 94563637493771) (lf 8781587002582412951560)) (node (lf 46731190509587) (lf 1531287650685304852) (lf 131948912345099) (lf 7674611231267590848538)) (node (lf 11476967587) (lf 16108085422) (lf 810742497772208172) (lf 11476967587)) (node (lf 12819243183) (lf 3457357) (lf 864793388674187322) (lf 12819243183))) (node (node (lf 106507) (lf 6778626117) (lf 12885426187) (lf 7453205258689818394636)) (node (lf 102814874558611) (lf 6510338135) (lf 774704904660156444) (lf 7305793446681575456800)) (node (lf 88859811084653856798556166) (lf 958549) (lf 837768492375031860) (lf 88859811084653856798556166)) (node (lf 132504104607917) (lf 3514795) (lf 1080976068271833164) (lf 132504104607917))) (node (node (lf 7527046280383705464964) (lf 581641) (lf 102261292744715) (lf 7305766414088694906892)) (node (lf 88521223348365) (lf 843877) (lf 1080949679992782876) (lf 7674728344649111994430)) (node (lf 97318121824421) (lf 3244301) (lf 98962758172724) (lf 97318121824421)) (node (lf 12148048020) (lf 3416479) (lf 909831586185822270) (lf 12148048020)))) (node (node (node (lf 1335443) (lf 4094009373) (lf 85768618082315) (lf 7453277314084833198088)) (node (lf 11879456909) (lf 6510223437) (lf 6845792267) (lf 8191291199919214952470)) (node (lf 53330676293661) (lf 15906726093) (lf 837761896110571560) (lf 53330676293661)) (node (lf 97318390243469) (lf 3178801) (lf 819284) (lf 97318390243469))) (node (node (lf 11074183301) (lf 4362477601) (lf 1053936877918584843) (lf 5903651734897633214476)) (node (lf 10537312389) (lf 1540282755446358038) (lf 6641584557038233780252) (lf 8191147086930162090010)) (node (lf 55528357437477) (lf 62129856716849) (lf 837764094328520748) (lf 55528357437477)) (node (lf 16040452267) (lf 3391829) (lf 102261292957754) (lf 16040452267))) (node (node (lf 1155211) (lf 13222035588) (lf 1106006) (lf 7453223273088327909388)) (node (lf 6862900449933387776138) (lf 193520556818464) (lf 810733701544968220) (lf 7674611236765148987428)) (node (lf 95668720124038) (lf 1933532) (lf 8855274923874838855732) (lf 95668720124038)) (node (lf 132504104607889) (lf 3359083) (lf 131948912361556) (lf 132504104607889))) (node (node (lf 253963) (lf 663561) (lf 918839882200645643) (lf 7674728317161321299980)) (node (lf 990879889489084564) (lf 843817) (lf 1080949679992897564) (lf 990879889489084564)) (node (lf 96768365985928) (lf 3375389) (lf 1053941275965554740) (lf 96768365985928)) (node (lf 171528109326376) (lf 3539325) (lf 7453115184498247565320) (lf 171528109326376)))) (node (node (node (lf 872488965) (lf 106115691405471) (lf 774711497837576203) (lf 7305793433487435923464)) (node (lf 14026940553) (lf 16107839692) (lf 9060532310) (lf 7453223280784909303834)) (node (lf 10805829789) (lf 15906480301) (lf 92365688307752) (lf 10805829789)) (node (lf 792728653582860428) (lf 3359035) (lf 835670) (lf 792728653582860428))) (node (node (lf 319495) (lf 12953452704) (lf 98961684070411) (lf 7010456379322219577356)) (node (lf 1252017190627065862) (lf 14899970202) (lf 756690505747988508) (lf 8191246166121964421146)) (node (lf 99517413499043) (lf 132507057660081) (lf 864785693300752428) (lf 99517413499043)) (node (lf 62126769446957) (lf 3424599) (lf 102261293056058) (lf 62126769446957))) (node (node (lf 80999653353768227677749252) (lf 6912925767) (lf 1138784) (lf 7674593209172499939340)) (node (lf 15944730714125) (lf 7181475939) (lf 7084387479601361141788) (lf 7674728330355460833316)) (node (lf 2751782949) (lf 25636356158) (lf 918833286741590068) (lf 2751782949)) (node (lf 8855301943827363070096) (lf 3285391) (lf 131948912345174) (lf 8855301943827363070096))) (node (node (lf 1302667) (lf 15772246211) (lf 105559827677195) (lf 8781541968785162420236)) (node (lf 2214846487) (lf 1630363545428901930) (lf 7084360464600666636328) (lf 2214846487)) (node (lf 129205167022243) (lf 3490077) (lf 105565599039546) (lf 129205167022243)) (node (lf 12752216234) (lf 3441023) (lf 7231844327605877866504) (lf 12752216234))))) (node (node (node (node (lf 77978150488493595035746308) (lf 4094124077) (lf 810733698323546123) (lf 7453223270889304653832)) (node (lf 1140957193) (lf 121510062301387) (lf 112156897542155) (lf 6272586620770541846548)) (node (lf 12819112095) (lf 131407411765419) (lf 11274993704) (lf 12819112095)) (node (lf 1417261) (lf 3162407) (lf 12885606464) (lf 1417261))) (node (node (lf 4630683653) (lf 105015844126878) (lf 837764092583575563) (lf 8781541966586139164680)) (node (lf 10403094675) (lf 5839167571) (lf 128649974775819) (lf 7231889373497756303386)) (node (lf 12953329809) (lf 7449960551) (lf 810742496698466348) (lf 12953329809)) (node (lf 7449600047) (lf 3547567) (lf 835684) (lf 7449600047))) (node (node (lf 9740061023700435124228) (lf 111063963566275) (lf 1080962874132037643) (lf 8781343810401557757964)) (node (lf 1220745) (lf 1810589) (lf 774704903586414620) (lf 7453232291282698944544)) (node (lf 810742502000967812) (lf 958563) (lf 12080382004) (lf 810742502000967812)) (node (lf 106114751766697) (lf 3440993) (lf 105559962058816) (lf 106114751766697))) (node (node (lf 112711552966797) (lf 4765294601) (lf 864793387331960843) (lf 7453250294686092181516)) (node (lf 86322065875085) (lf 7449927719) (lf 85767679016988) (lf 7674755355251759988778)) (node (lf 26940786647049) (lf 3227913) (lf 1080962874132299828) (lf 26940786647049)) (node (lf 1482916) (lf 3219847) (lf 128649974825060) (lf 1482916)))) (node (node (node (lf 1335431) (lf 4362575901) (lf 85767544340491) (lf 8781397851398063046664)) (node (lf 5436088337) (lf 8707854109071898132676) (lf 5772050443) (lf 7453250299084138692628)) (node (lf 12819095703) (lf 129758144315562) (lf 131952670539816) (lf 12819095703)) (node (lf 97318390292645) (lf 3457325) (lf 13690896460) (lf 97318390292645))) (node (node (lf 10000375941) (lf 4362592289) (lf 94564442800139) (lf 6272559594774731063308)) (node (lf 46732801187861) (lf 1531287650685190164) (lf 128649974824971) (lf 8191120065332397817882)) (node (lf 11476983971) (lf 16040935598) (lf 11543429164) (lf 11476983971)) (node (lf 16040468655) (lf 3490125) (lf 864793388808405050) (lf 16040468655))) (node (node (lf 221195) (lf 6778691653) (lf 13690830859) (lf 7674566187574735667212)) (node (lf 10537361555) (lf 1826974) (lf 98966515908636) (lf 7674728328156437577760)) (node (lf 783718705347707014) (lf 958517) (lf 837768492509249588) (lf 783718705347707014)) (node (lf 106114751733905) (lf 3424613) (lf 112157031841868) (lf 106114751733905))) (node (node (lf 7527046286980976582794) (lf 663621) (lf 102261426962443) (lf 7453340366678639755276)) (node (lf 121506840682637) (lf 6913040425) (lf 85768618639388) (lf 7674737351848366751806)) (node (lf 97318121808009) (lf 3244303) (lf 98962892390452) (lf 97318121808009)) (node (lf 4362510377) (lf 3441021) (lf 936853183950094398) (lf 4362510377)))) (node (node (node (lf 1597587) (lf 1564735) (lf 85768752300043) (lf 7231979435594699227144)) (node (lf 14026940557) (lf 7583965261) (lf 128649974677515) (lf 6272613645666841002010)) (node (lf 10625612834976808796176) (lf 15906726061) (lf 918826688598081576) (lf 10625612834976808796176)) (node (lf 130304007577765) (lf 3227961) (lf 835668) (lf 130304007577765))) (node (node (lf 13221798021) (lf 12953567408) (lf 1080958476085461003) (lf 6125012663782550487052)) (node (lf 12147990677) (lf 14832722075) (lf 92369446043676) (lf 7305766421785276301338)) (node (lf 55528894308389) (lf 132507192107217) (lf 837764094462738476) (lf 55528894308389)) (node (lf 12819226791) (lf 3424597) (lf 1080966172667183162) (lf 12819226791))) (node (node (lf 1269899) (lf 112163408068740) (lf 1138774) (lf 6272640659568023879692)) (node (lf 1286173) (lf 1585320401457250336) (lf 102265050841116) (lf 8191120070829955956772)) (node (lf 1384489) (lf 7449862207) (lf 864790091213045812) (lf 1384489)) (node (lf 8855301943827497320616) (lf 3457387) (lf 1080992560946430036) (lf 8855301943827497320616))) (node (node (lf 81605370723245044590002182) (lf 13758980291) (lf 105558753935371) (lf 7453376395475658784780)) (node (lf 990879889489084556) (lf 925797) (lf 1080949679992913948) (lf 990879889489084556)) (node (lf 32438613270563) (lf 3391773) (lf 1080962874132430900) (lf 32438613270563)) (node (lf 11584834534455803985946) (lf 3359103) (lf 7674476113383164837896) (lf 11584834534455803985946)))) (node (node (node (lf 1409359877) (lf 105565935583406) (lf 11274616843) (lf 7674728314962298044424)) (node (lf 14027071633) (lf 14027423888) (lf 6845808651) (lf 7010510430214329516058)) (node (lf 12953329823) (lf 1080994218401956012) (lf 1080956277062680616) (lf 12953329823)) (node (lf 1062946280693907620) (lf 3391803) (lf 16107044950) (lf 1062946280693907620))) (node (node (lf 1122439) (lf 5033730115) (lf 98961818288139) (lf 7305604284502109274124)) (node (lf 86871553228934) (lf 122060556288154) (lf 6641602571436743295004) (lf 8191291202118238208026)) (node (lf 99517413531813) (lf 132507124990160) (lf 102266661453876) (lf 99517413531813)) (node (lf 91882494582086001678942224) (lf 3490135) (lf 1080966172667281466) (lf 91882494582086001678942224))) (node (node (lf 81000833945388945089052676) (lf 13356253318) (lf 819211) (lf 8191102043237306908684)) (node (lf 18143888187405) (lf 7181492323) (lf 837755298235498524) (lf 7453277330577507614758)) (node (lf 3288670247) (lf 3252619) (lf 918833286875807796) (lf 3288670247)) (node (lf 3959857203) (lf 3482023) (lf 1080992560946430038) (lf 3959857203))) (node (node (lf 1433739) (lf 1053954476615417994) (lf 1053947873035026443) (lf 7674755338759085572108)) (node (lf 4228128799) (lf 1630361895557480490) (lf 810740298346299432) (lf 4228128799)) (node (lf 6862972516324592599178) (lf 3522845) (lf 12482953274) (lf 6862972516324592599178)) (node (lf 12752216218) (lf 3506559) (lf 7305631303900850290696) (lf 12752216218))))) (node (node (node (node (lf 1204357) (lf 4094124061) (lf 10470121500) (lf 6272640657369000624136)) (node (lf 2214731789) (lf 114912724082829) (lf 112157031759883) (lf 6272613642368306118676)) (node (lf 10671579287) (lf 130857723322570) (lf 11275075624) (lf 10671579287)) (node (lf 90671650296583557193433100) (lf 3260711) (lf 12885688384) (lf 90671650296583557193433100))) (node (node (lf 9463472261) (lf 1581121) (lf 864785690750451723) (lf 7674755336560062316552)) (node (lf 10403111059) (lf 46734814781461) (lf 6845923339) (lf 7305676349792728727578)) (node (lf 2886000675) (lf 132507192090799) (lf 810742497369554988) (lf 2886000675)) (node (lf 11879702699) (lf 3375437) (lf 16107044964) (lf 11879702699))) (node (node (lf 756683911430455428) (lf 1613893) (lf 12482723851) (lf 6272613637970259607564)) (node (lf 1319049) (lf 14832738461) (lf 774704904257503260) (lf 7010528447911373914144)) (node (lf 810742502202318980) (lf 811091) (lf 12080414772) (lf 810742502202318980)) (node (lf 132503030833321) (lf 3473761) (lf 105559827857472) (lf 132503030833321))) (node (node (lf 6346382602072256233604) (lf 663623) (lf 918836583665713163) (lf 7674611223571009454092)) (node (lf 121506572230805) (lf 61029808136231) (lf 85768752758812) (lf 8191264189316566958122)) (node (lf 335909) (lf 3260681) (lf 98962758090804) (lf 335909)) (node (lf 1482900) (lf 3375485) (lf 765696606900404250) (lf 1482900)))) (node (node (node (lf 1204363) (lf 4094074925) (lf 85767678558219) (lf 7453250292487068925960)) (node (lf 9731940489) (lf 7449747535) (lf 6443139083) (lf 7674728322658879438870)) (node (lf 14966841503) (lf 130857655943338) (lf 837761895305265192) (lf 14966841503)) (node (lf 97318390292621) (lf 3506477) (lf 704596) (lf 97318390292621))) (node (node (lf 11074117765) (lf 35738356162593) (lf 94564711235595) (lf 7674521151578461880332)) (node (lf 10537312403) (lf 52232641372183) (lf 131948912361483) (lf 8781415875692177211418)) (node (lf 1351717) (lf 7584211025) (lf 11543511084) (lf 1351717)) (node (lf 11745452199) (lf 3539277) (lf 864793389479493690) (lf 11745452199))) (node (node (lf 352267) (lf 55531042086981) (lf 1106004) (lf 6272631652368769122316)) (node (lf 12550643867) (lf 53332689952801) (lf 6862999529118679597084) (lf 7453232293481722200100)) (node (lf 92370185240710) (lf 25502318652) (lf 837768493180338228) (lf 92370185240710)) (node (lf 132504104607913) (lf 3457381) (lf 6711672916) (lf 132504104607913))) (node (node (lf 7527046286980775231620) (lf 5436383241) (lf 1053944574500093963) (lf 8781505939988143390732)) (node (lf 121506572181645) (lf 925799) (lf 85768752857116) (lf 7674737355146901635140)) (node (lf 792726454291169416) (lf 3227927) (lf 1080962874132398132) (lf 792726454291169416)) (node (lf 20938489908) (lf 3473789) (lf 5682227753418909384712) (lf 20938489908)))) (node (node (node (lf 1597603) (lf 4362592315) (lf 1053928081825431563) (lf 7305766411889671651336)) (node (lf 10805715081) (lf 62128917192781) (lf 6443155467) (lf 7674566195271317061658)) (node (lf 10625756950164884652048) (lf 16175177933) (lf 918826689403387944) (lf 10625756950164884652048)) (node (lf 130304007577741) (lf 3277113) (lf 16107044948) (lf 130304007577741))) (node (node (lf 73735) (lf 12953567392) (lf 864790088797028363) (lf 6272586616372495335436)) (node (lf 12147925125) (lf 14966939803) (lf 7084306414808068325404) (lf 7674701303260138422298)) (node (lf 55528894341157) (lf 132507192107185) (lf 837764095133827116) (lf 55528894341157)) (node (lf 16040583343) (lf 3490133) (lf 102261292974138) (lf 16040583343))) (node (node (lf 1400971) (lf 13691822212) (lf 1106016) (lf 7010510422517748121612)) (node (lf 18143888236565) (lf 193520556703776) (lf 10469670940) (lf 7453277329477995986980)) (node (lf 26940786663461) (lf 25636487262) (lf 864790091347263540) (lf 26940786663461)) (node (lf 8855234388183685070992) (lf 3506539) (lf 6711672918) (lf 8855234388183685070992))) (node (node (lf 1302673) (lf 129206375243971) (lf 105558888153099) (lf 7674737324360576057356)) (node (lf 990878240020267148) (lf 827433) (lf 98967321215016) (lf 990878240020267148)) (node (lf 102816082665643) (lf 3440925) (lf 1053941275965571124) (lf 102816082665643)) (node (lf 11584825526706189451290) (lf 3383707) (lf 7674521149379438624776) (lf 11584825526706189451290)))) (node (node (node (lf 2483101701) (lf 105565935583390) (lf 92365687947275) (lf 8191237149027105013768)) (node (lf 14027202705) (lf 131955422757008) (lf 131948912230411) (lf 7453232287984164061210)) (node (lf 10805813393) (lf 1957999) (lf 8855491090059883266088) (lf 10805813393)) (node (lf 1062944631225090188) (lf 3473723) (lf 819296) (lf 1062944631225090188))) (node (node (lf 1237127) (lf 13356277955) (lf 98962757812235) (lf 7453178237092054122508)) (node (lf 1237141) (lf 14765605018) (lf 6862963500321660567580) (lf 8781650062872800903194)) (node (lf 99517145063557) (lf 132507124990128) (lf 105565196386356) (lf 99517145063557)) (node (lf 106114751783081) (lf 3318163) (lf 102261427306554) (lf 106114751783081))) (node (node (lf 86321394720901) (lf 1630342) (lf 1106022) (lf 7010528436916257636364)) (node (lf 10478020867438799962124) (lf 6778806341) (lf 837755298369716252) (lf 7453340380972290916390)) (node (lf 26940786663433) (lf 3293443) (lf 8855355988668131672116) (lf 26940786663433)) (node (lf 1482805) (lf 3252619) (lf 6845923424) (lf 1482805))) (node (node (lf 1302663) (lf 1679437) (lf 1080969471201902603) (lf 8191264172823892541452)) (node (lf 6375612447) (lf 131407546245323) (lf 102265856147496) (lf 6375612447)) (node (lf 8633859947400709554314) (lf 3211553) (lf 12483035194) (lf 8633859947400709554314)) (node (lf 12550750362) (lf 1138695) (lf 7674566185375712411656) (lf 12550750362))))))
set_option maxRecDepth 524288 in
private def p11555 : Prog := (q (q (ReplayFast.packedGroup 6 0x8c6118841487630c642a982e90aa10bb617683b10a7a0ec41ef82090af50f7e1d882ed07f602a42208121047611b40e5848709460f7c253c54f041e14da251c535041e1532243c54b041e14ca236c2ef0b7216d41ef85bc88830ec405484410422137c27083df09b911061d882ed015215342a583df0a9d06a610a81a887630bb41018207099a0fec17683b1040a080c0548121046e08ec10a846d03960714220854107de150a236c5270a4a0fbc29144418ade0bc427e43b18406080429f42ed87f602a405a81e508820ec41008207040a130409e84b705da138a1d8c3b109aa08342d743b188da135410685ad054a124c1d883b905961c42236c4dd041a16aa220c1e507f602a42208213040e11b424384a30a6a0f7e1f782cb092608541d983de89470fec0f284410426081c2368487027a02a425183ef0a220bb42db44a3842a1276061823689270a9415544878a6604f428782ed0b6511b61fd81e50882081c1098537027a144c17685ba8883079405a83fb0152030c11b823b042a1104102846d090e131c09e81cb09760bc42784487842a0fbc26b446d898a04f40e584b905e213aa220c4df09ba13841f7c2a507dd10c615282cb0e1a0aaa1fdc583040e0fec05a84d8882b0b2c1fa82d308030f241fe43fb840615221f7c3f505560ed41fd43dd824208dc11d81ab039207141128109021a03c40648063008d02d605a81e6814b0294069413b82760f741eb413b82760f761e483bd076e128c249849d05960a941f1848705a104ee256813b07ba0d7a09dc13b07dd0f761a484a682770f7420a84010092084c108820708621104236817903ce07940ff80330276029400c827b061912b61ee8415094e0d241ed84ad06be0c541098430890f098415843dd858a0d4c25383dd095e014402786f5062a0c6c256848706421cb61eb83ad07ed1bd616284310dea083c102844108da033c0f281ff07260c0c15f46f586921bd4218804b009e062c097813703ca11021eec2c507b91cae100872a87bb0144025835307ba0c5c25383d7090e0eb4396425786961cc4156425184a2002c12b4735850e0a6a399c09500d51cc61db835e8e5f0eac140472d8926093c141472b842e07d2394c127079e0bf2393c39907111c960bc81fe86430c8417d4723858a1c72390c399074d1c7e1d982cb07860b4238ec0cf05751c6e0e7823a8e3306c4110471786fa0d3a0ddc39907cd06260dd81888e0302b407046f78722062a1fbc05100960a5414043f3839608ea0fbc17903f507760ee81f687e304ac0bf43ef895a0f6c25343eb80a2012c08943db80a2013c1ed43e1838a08d2089c2970501037e026804b041a044c06f43df878606a416943dd80a2013c18884a7095a0f6e16d82fc87ab0eac1bc43d385860afa0d0c1150342016a1e6c68105ce19d21e5c22f01fa04021bfc10501050da6076835286770c4c186403982c600e2198c33b06a506f610d808280bb045c02e81a186d20dfa0a4c02b008d028e188830c807706841728331037a00ea01cc0a3029200e21b7c08f008d06660cc835285c70dbc1ab4045875a0d7a01bc0370089052e1a482e280b7012c02d403b8076052a02ec04b00b90ab61a582ac85570d2c15542a986960aa21ddc3e107750e961f083cc87170fac1c5437587d60dd21cac3df07290e8e1d283a287230e941c8437d874a0df21e4c3cb07910ef61e583bc876f0f2c1db43ad87960eb21bdc3cb06f50f3e1ee83d487570f741d543bf87ba0f3a1ccc3f707a50e5e1df839887070f6c1cb436b87b60e0a1a7c3f3069d0d7e1f8834e824f0fbc1a7400586be0012080c089006e0daa051c03b024d00e60518039020109f602b870080df014c037406b80a601aa0a9c05904f901060208152829f01040a74151808205420bec05702f905fe02b817e8303015c0c0430180ae1bda0c1c057030502f602b8300807f00fc05e406980a601a2033c05300cd01b6029806c81a70154069425f8086097a37cc24304b91bc602086f086d70dac022451f86260d4a1c6c3dd0719011e01e804682db00ac0b64255802e09520d1c0570df1049e0d181268a3b015c0d3808289ff1474192851e87db085c27f439b83560e6a1b5c3ed02290d961b2836a829b01040a6439d87f20fac1ce4715821206d4110435d80a6024c0c9835c8353044411b414d8352053237dc3bd07960ff21d9c3eb07650fd6165835a87370424112436386c60e6a1f6c38106cb0f7c1b243e587ee0e6a1b4c3e506d10e1e1ad836f869e1bec1fa436d87da0d3a1aec02f00cd01d601c807481770164041407580ea0db41ae836f01750dc6090823a8203040405d414986e20f6c1c3414780ae06c40c04141828200240a34127824e052210fc07700f208920a6c1290299087610f808104390d8e1b183e787ce0d3a389c3e905a11c4612d82b08e1f0b4c1f4c3c306c30d841f4834e8e1b0b4c385c3b307d60f0a384c29106791c1e1bb83b587c20ed2382c2b107620ee61fb83b88e07074c0e180828e0306bc0bf428d858609e414643e386960a94154439383fa07fc1c2c057025606c40bf41bd837a0e141f1839284bb010c12e416d807a02640b680468dff06b419546fd858e0d4a37dc3f707cd0c0618086f98366060237bc12d02f91bd61a7838d07ba0fba379c3f707e91bc609681af02a5) (q (ReplayFast.packedGroup 6 0x1b0a09ac0cf057901860a78045001a03641dc827f03ba02540a9801700160904030815b029e0ee413f806f08a210940a2813480c30d3418c8061083208440dd41dd877209fc0ac818b80d605be0058152826b0ee4026804f02de04d434c86d50da6038c36082cf0942093c2474135826a09242484135826e116a098c135026210ba0b7c04d00a2012c02782830d4a0e9c1d780cf07ca0e440b5818a82b3078c06cc3b900a2012c02780d9041e05620b5c04d009e07720adc07902fe005c0a9400d808a053c1dc80510096013c16a800d01b205660b584a8801b053c02282d5069a012c02782b7001a0564097834f0dee080a0acc04f00a21b440258665069a0ee40dd827f02b601bc016815882b70144027804d0d52012c33280e502b30784346400d856e053c02282e9069a0b540dd8051009604b4006807902fe0604004812b02ae0744049830f0ca6056c18e4157809a01440258159061e18fc329866903f2055c117831d02cb025c0b74159877209fc0268051011e01bc0ac80e503f20592006c14f069a0ee402282d5037604b415b82e904fe014402583c7001a08e40958145005600d42f982710ce10036026804b00a218fc08581a702fe003428e423980960144329804d0c7e042c18780490cd2055c18e816f007a08e414e8340847306cc041422f80a2012c33686690c9608e41178453084d0f1e09683b904fe0134028806d00d60024013802f005a05fc0d881a702ca056634f869b02b20f060b7831c82cb0354028804b009e038c0b2815902de107c20d83c1063b107c09b841a82b30564302815f0dad05660ab81590c25059636786df0d161b74362860902ca007215bc14f008a0d341dc82d5037609fc026804b009e054c00b800b0482090c15b831d0c6e1a94353873304c21aaa18ec18302fe06c40fe42e9869a0ee416a81bb04fe0c720ddc319095606ec1ed42d5841e0364101c3b900a2012c0f182e9085d078e1dc805100960c64083c2e9095503662588319086501160a783b906a2013402783cb08920b24022844f07560f1c06c820f0806080c21980cf08460a5c16a811101ea06440308063020e1aaa06cc3eb089d01160a78045062a083c21583cb01b2078a22dc24f085501160a7834d008a053c227c3f70771080e1d5820287d70eac22743d587d60f5406f44558412083c2134453826e11ea224c14f07960ee421183eb07561124101845186a21c72101c20308a20c542374203869a080c0934451889e1096101820f0849113e1a6812688930f2c1a68403024d062e025804f08d6062c21244038422083c20b83150805110e1a68127087f084410784028753083c0c5c1370315078e21f842e81b30ee41a680510096093c14183a907560e941da82ad055203640f18126887f0c54254442387720144025804f094a0c5421684a1080f083c0b5c137031605ac1c743cb87961cb41dc43ff869a06ea1f4c72f024d0ee61dc834d090a0c6c18b8313085e12ac254820f03760f2e028804f06410ee6025804f05ea0ee41e58317062612c421a83d187b604dc10786f707b10f2e1dc804b009e122c2148311026e083c24483c183161c9c1ed43b986320c6c245414f80a2012c0a7844506220c5c2218439087e0ba61ed83d702d70eb41258282829f10fc174813a825304a40a7401d803a0f2a0a6c16b0299016e00d805a84fb04ac0a1422583fe0892096c12d04f9016e042805b006d02260448036872f0c4c13b8306865b04a4020419d82f2067207cc2c701f10b5e1f482d68343021c0d0430f8096014432c42ab84e209cc37741ef83de186c136862083df099c0f742a786320d4a0f7c2630c39066e13c830680ff066c03f81ee847b0b0c1a941ef808600f413382730c4501fe03f82cc8337117c22b8453089e0a9438882d107720f020bac2c501f1037603c832c81b30d1c153814a81af0eb41e84031806201ba029c05300ae071409e819a8157030411d4005800a112203ec07d00b2015c187402580f6016402a82cd05810016113805900aa108c22d845108aa001416482c0800b08141a5835f076e0ffc02c805300920154152870f02220aa41558025015203c420380ad0156037406b80d90c7e07bc0ba823d072e00121fec73109250c3e186830f06220caa070c31f06b1036e1a7837d01c1036602b83fd08da036406d868688db0ff402980570c5a035c3234441803600da1cfc3cf073d0ff6029805700aa18dc34a80dd0d090fee0b6823a87bf048411b43dd858a0d4a1d8c73105510e6e28d824b0a290d9603b82a085e302dc0f5428b834e0634095817c80b70d9402d4107851601ac18c82a0814f041c053803e83b7024c03541d583b601e40ea42ed85da079c1788201040614fc1028203040e0e6c1d884bc8737081c10183dd09990bc61ef82f107350f7e17681e705e2153a1e4c1ab04490e6e1ef82ed03ce084425383dd09c10bc61ef82ed05e20844107839b097e0ec60908237047606ac11280770212043407980f101920b1c013806a87370bc410883df05da0f7426a42f187be0bb42c181e70a9a0e6c16284cf042614841d882f104690ec626782130a420b2c10a83f507fa0f24178823b02220b4a178c1cb038a154c17884f887370bb40f383df0b060d4c1d885210426133c090823704760e6c07943df85da079c2bd82090a79) (ReplayFast.packedGroup 6 0x6fe1a8833e836f07340df808280ff01fc0db412d80fe04b2155c07f064502ee03f80ba83b301fc16a407180fe01c2079c07f01e504c603f8130810701fc041401980fe006209ec21507c102ae09e81c503d602ac0b941a7834e024c0ec40b18162077603f81dc81970b0c28f40af819602ba03fc07f05550e9600f80fa873b0f2411b439b86960ff21ccc15b0a52084c26943918dfe0c221bfc1cd024a08ea1b7c5610492156a04bc16d012e08ea057c0af01e10526027804b0cc5025e04b8148810b0214220401584ea0052151c09f05450c6e18d823c84ab012c12a435b84221c020a8c1b502a1055e0ab857286b3093416d435784b60b2c16d434384260db21a0c0410de207ea0dbc09d036d0c36186830703660caa020c1b50081088e0848222866f085c1fa4335849a092c2e540fb81f60402193c3270982080425f43278416081426d4023864e0cd428c4021803600840118602866b09241cd4327849a0e6a07bc033005e03da0fec1fd0b09059e0b1816683370c4c0cd419f862a05e40cf40d986320362191c32701050c760e2823a814f029c064427f862a05e418641b7836e0dfa0bfc10904fd05be143816f0e6504ae095818d02fd0a8e19c82a2861f01dc15140b9822202e40644301821a00fa08cc08b02310ba62c482170b0102862c582170b0501d6050807485c30904129416782ce05a430042dd8a8a14bc09b859e8557126c175849880f701ec02c80550359014e18d86fc800b08fc029800483c3048411d81c5038e00120bdc26b0555034e06281e680d3181c17c860c802b00541e980d3057100ae0bc802b033e024c034416183ca079c019816082330b3c07f811882c305e40bd81428217042c0b0408f854a0fd416581e0804f009c04742db87c60b5e1528704853f027c14f40d38216034a12ac04f009a18da0a2c099047500d601a825502890b5600c80b103cd0ade27682eb09dd01fe03f845685630a94158407f859601fa154c0ad0559072e18c81cb067d0a0e09e81e4811f023c035416582ca03c2110c10f0441041638c8105021203d213fc10501e10966149824385961c4a11fc05500ae07fa0d6c2cd0579069e0d381ad061108e60d3817c845f01dc14e420387da14020fac21704020d6c1ce81f4807b085c100803d03e907f610b857c823f0c541ee4071823e01c20dec217008903ce10c81bc814f029c07941f9847e09720eec1dd03c9074615281d083c7005c0a141e18df60aca0eec139027e00620afc2c702bd07461268134838f033c39181610599045e1e183f9022d06ee1168386835f1c7c1f141178596045a0cec24907c50646090871a830703cc07b809100d505ae152813482cb029c0644161821e07f20afc31706a5056e108820f09910566107835e82af0bac2bb411786ae045c1684153864a0d5a09ac34b0761048e126812282631c0c11d412d83a2070404140d78506035c0a5412386960d7c1b683b7074a052c1a382a882370d2c127835f075a0a0a08bc31f0e11041e0e383428207093c1f140db85961c3a06cc1cb068502f60d8807982120882038c11b010501be14c82d680db0c8c1ab40618ada0bac2b5405f815a124a022c32306b100ee1a4803a8087072c11a403d873a0d6201dc2db0e5100c61a58211015a036a015c31503390076013836e801b06bc180400b86060a240c8815b0315000e0018311008a12ac0a783b9009601440278315080e10d2001c045029e0364001804b00a2041c1dc4003801a0074005804b009e01443328319025a0c3c33f814f008a03641dc835100e2000c018803d00560a4419a833105021a0433483a702c20f941cc803b07b604d41078116807b012c02780510cca0c64096804d0c7e01e40bf8181001204ac0fc865300be0744117812308aa055a018c01d0016012c0288319001a053c1dc803d00620a4414083ab088500f6025801d009e01440058665063204b4026863f029e01e40bf8181025607e4329805f03a20594117403180a2012c33f802b8096014433e802b0cea0c640278665029e00c4329812b00c100c6021804b009e0144332804d0c7e00c434083410a3a04241aa866c8057012c02780510cca0c64096814f007a194c0958145005609a42f9403d84b20c3c028804b04d217cc01e8031079a04ea018c319009a012c028863f009e19940248337017a06cc0fc8083020608ba005c01d009e012c1a8814f077209fc006804502b200c4036805102a6114400b800b0482090c21281450cc2198c327806f05220a041d382e107ca045e0b5846a80df012c02782610ccd01b60a980170e3a060a018c14f008a056421f814f008a0364028804f02760ffc018406182fe06cc0d3834080bf04c418e403185ba0bf200ec14f008a0034030801d012a0244047809300f203640f183b904fe0144025804f0062017c03686e70dca1b24167842d07a21282036c07901b204b40bf818102560b540ab403180a2013c018806f001205fc371860f04de1b9200ec0d903c60ee413f806d06a2007409a8424803b09fc035802f004e01b406a834d00e20004039804d00a2012c027801d0dce1aa4368860f01c604c4364803706ce0dac08b82cf07d1007613f806b005a00bc013800900da04b40bf81b1034e007409883c0803b035402680510d361b5c30286890d9e1b64071815f003a))) (q (q (ReplayFast.packedGroup 6 0x392079c21708e10396026804f0afe1644100872b06960d8a051c2c5054e047c079406588ee085c234401180220c641ee401181ca0194162845901ee118c1628065009a013c051844b01fa0a6435586b70362004207ec06501fa0a5c083c21708cd03f6026804f0d56063c11586b081ef1cd41b281ac8147028c22680d108c103ce06780f305260134028804b009e03dc23f84710e560a041d683a081ef0134028804b009e044c1d383e501a211bc395847c81e70134028804f08e6122c244832107b20e8c067872b08cd039607280e906a606640f5800281bb197434182e70cf1034e175813a80d30134025800500d2018424b859100060d4c1ee82c30822120c1ad8707033901a6002806901a60d4c1ee82c301b6102c02b840e81b70b14206406980060d4c16180db069a084406e806909190376026804b015a0d6c1bb83b5055a124c124848081b710ec21c80570879034e002800281a30144025804f02261c8419040c381be1012060c319020d02ee1058188816f141c2c381ed0a8902d61a6815881630c5c11e408d8a86003c282407585960a941a580db0736090c1af82e3070e03f404683bd051e069403a82b2815708ec11b81ab03ad029618281a28147033c392407b869201ea050c2f5013f0bbc2b8409787be078408781b680ef0d2c03b40898e36031c0b94085838e0602041c08304c609c42fe40838d9609ac2fd40578492015a021c3f30086044410a841480db0b2c14c806c80ff0b2c036c2d1080201b203ec2950bc101ee1a5834d0ac101e61f7822d086101de02c8229046101a616580db03520e1a033c24d0ab101761e183f905960c8c1fa4059859606ec06d4057852606ba022c3e70de6054a019c08700b900be13c827e805717340de85b0804b0094108820f09850096291821309a1005600a81e8803303dc0c14017805e064a00ac02b005a067a008c07904420aea007c0b5002a004400780170216034200bc2c3059a0ae200ac011001e08fc13a80b080270bac2e24011801e08fc058801703ce0a0c0028011018a09441a08171038200540bd401183ce097c14d80c50065003e141801103ca04e409f800e802300640f380c503ca00440028059027e04e4128821d004a0764009822f04be02941228057010604b406e81be8027097c009401983ca04bc00281cd043a0a6c03380190b4e167c034836d07ce0ed437981dd008a07ea00cc1cd003101a61a581db0bd9019e174801980ce0d1c17a82df026a165a008c0190022079200cc01903ca04e409f807d03b10066128801584be09ec122400f8032005400781d8802304fc09c801106260cec034830680cf0d2417a8127066a0efc0a5405981420bac1744019802a0b0c03d801880af0b3415d4041873a08ea019c2510261004e019801304ca09bc37640338dd6185413486e880530a5428b4005816a0012009c61704c21862002c0d30009004602c8277002500160f28011027200140e78040800b004409c8041005200440da8005002600cc04f825105c20c4c186403385360a8c1cb40118112079401981e7016e00a41888057024a047403f8067055600440a140578066079c05b802906220fcc11d823700ce0ce412f805700ee028a02bc05701e60a2a03bc2e10261019e13e83088067079401980c303cd00ce033802903ce00cc11b821902c2021418a8143002e097403b8028810b0cac18440778196094414d813080d306cc0be40678052079c061823b00ee0a2c18a83908053019c03480290436079a034c1e500ce079c03480c30e3501a6061806881070a1414e406980ce08ec0e181d3046e01a4084805580aa020a034c0670476070c11b83f3070a00cc112825f00d20214098406986620b0c117402983d600a4060871b00d102160f1825280cf019c0f380a9093a0854111820480d305140234067844e019c04481e503ce00cc09483290186127411d835d0356025c042809f03f20b84095806905aa099c312832f09fd01a60b18068813f097c098408583be027c0fc82c102d2006c042409f82d202ac178409783560a6c04f831b03ad022604b82be80d301a4304404182e2010411a408583e60e0c1b38089010a0a82055c367070607ca033c24102aa089c0ef81b506fe07cc1c1836701560014033801303ce030c062849d047606ac0f7830f04be02ec12241ef85e20be437c81ee85f3097c12242f1810a09cc1388672857f03140f5424184a206d41298241057d0b56315862705f2184215fc1e7093a0b0c15f42c184e609ac33b42bf857e0ae408482cc854319341348648813b0274150422385ea0bbc2f2421b81820fea102c5e30bba0fbc2ea4077847608dc1e481ab00ed07ee2ec83370b7d072e0e5820105a9072e0e5853883bb170c2e3819d0b81076e2e482970b9d0056161801480570c5401540af824202ba053c0a7058e076a053c121014d076e090816506fe01aa009c1d9002607720c9c19303b502c605881e6836b04fc17840d181a20b020b9c1cf02e605c419681b50469029605281e6839708142d7417b83ca05ec111839282f707941f881fa826305ec0f740f3843603cc092813081b3020403bc07703ad02e61f9807f804a072c06c807f0085023e1f7808f082a02a405c4323845a0b4a0e6c327039a081c109853085ab082c29b41cd841a0c9a031c06302e9) (ReplayFast.packedGroup 6 0x314078817f00a9001e02282370476010c003801f053e06ac0eb825101aa089c10f80af06020024010c50d0046003c028401f805a0114021829b046e08ec0038251002a055406a8227014e02fc00f826d04e20082019c10101f603fc34940218c5217d42ff80ff010e04541c083950075007e005822700a2007c2f886030c3e17ec01080ff059e0684019813700f9007e01b801f0036194201bc08b04d200dc1b3836b00a6097c365405381f6046434840518c3a1b3434783a50db500b602182370476001c006c0b302e9001e049806b000e00b40064043858e08dc02880150086042407a82c707ba0a2415e405180a608ec02280d900850116022819100970024282404587be02e40e3808902a200140a0804502ce0bb4018404582420f7c044801d018a05fc021c1c70081002e00280570112002c2cd82ef0ad1002e002804300ae0224005855f05de1572005c00500c2002c022856506ae15e2022c00500c20a4c002806100160b2c03f82d10096158a005c043000a002c1b74043800a0284021800502be01442ba404380860174002809e8087011402e80050ace15d4002804300c1011602e80050ac201740028065048e01a418b8567073215c412d80610696001416582b1008a0eec0ab83c500cd01a602e800500c2159c2ba806d0ae1019e168829105190196002806100ba00142b383570ae10176028808900af001400484f680a3001417582f50af1013e1318620809b09cc13682670c3500a6308860b0bee00e42fc400f853200a2002c1e701520024002800f03be1404046850700f2140a025c70b07c5012611d83530126065c055403f8b360bac2ed403d8b360bac2cc403b801207c2018c5030002141a017c09b01620a72015c5c700330bac2cd4015812e0dc2009c0130b8500461b081168003000403a400d86020322005c24b00cd002617b82f30b49000e2d182f50b3d0006000806908950006001842100160134025804f001a003c00080bb071e0dec06f800900c10006006800f000200440a78061088a030c1ba81170879004622c800b01be0de41c6804f00960ea422e400d883a0034099845c801b002c0dc820d0096013c0c3838f06f6037c22c400380d2000400684090006032c23a847300221194103847b00a2012c08d4011801a01a400180cb08e611d40008409009a0144025847b0276093c16c803101ae10dc0978014801b1164001804d009e002c10680df06e60df437983e50e56004400684ab08d60a9c0bc83150e4a07dc15a821501c20c2a008c04d009e116400580df06e60f94395837907560df4106800300a2012c089800d090a00bc235400d86920d3a005c00101a6104a004c35b0b21000e000831b0012002c00184a500a2013c19083d7075a0fdc2414003801a0344001840a801b105c1ea84888017002418d80010016105c10684a5092a037c1a587168017002c0008051009e1044106803b0941002e0008003081e106420582a70632036c08b83b30206104a001c051009e083406f837906fa0f3c0014009863601a4239847508f2015c23b400180d2071c22380010896087402882170bd60134027872b074608041a7400188960004164804d009e07d42234001888e0004027804d03ea112a000c0010275000e17e8345069d00060008091009a013c1658469007a11da000c6f90006000400480e3043a0d5402786c70bd2025437082cf00550026025804f02920b9c32a83550e2a197a001c0010022012c00680a5017a000c0428081019a00fc37c813b0012037400583550cae0b9c335400b8cde19ec31882af03f90026162800b06a5000e18183dc8003004400180a50022000c006804d000204ec37c80090032051c02686b900920b2c0324019828e0034026801905ce0d5434e4019828e01341aa86b480131afc35082e70d7500060018011009a012c02783030002190c35f80950d7a0cf40d386b3066611fc0fa84708003000c1818011001a01340258019000208e4004813b00ba18d4172864480bb0a1c399400181aa0134025805d012a18d431c863301e20004039804d009603142f7823302ba040202ec04d00960da409d86f90c6a1914173863c8033000c1818011009a012c00c8641067a069c358805d06d21a5a02ec233089500ae008809c8033000c1818011003212841a4809c8033006419e82cb093d006614b802b0032066c239402b833610a200cc04b009e02ec1c4838b0de6066c02e802a8007013402782550d5a01c400c80cf0d560064027804d0bce004404e80a30005033e39a83110611000e12a804d009e0b3c34a800306d1028e027804d0d5e0954008800f01461cd40ea86ab0d460ccc21a847f03721432051c31107b90276026804f08f2072c2bf83630e550066027804d0d5e0064252832502750066026804f04aa00440b786ab059e1a5407680eb06d2000c144801903c901c6026804f0d5a0c7c12a8011009a013c03882ff06d21a5404882cf0d560256143809505390246026804f08f200f42bf4071863e0954026804f02de1aac02482cf0d2a02441b48289031501260268051009e11e42bf84a50e560e7c17d401180220124026804b009e0b1404e80cf01ea18dc0bb8070813b014c16282a700220134025804f0896039405180f50c6e041431d80f3020e01340258297013a1902051c44b0146)) (q (ReplayFast.packedGroup 5 0x3c005824d004a0c5c08b83b300be1bf4010400b859606bc0b582db0522083c12d80c1002900160028061003e005c165825b06b100060038009000a0004126800b00c2006400282cb035e05ac16d82910416096c060852a801708240048001049a05ac00c4001801200142cc859f0a8e082400040098b220024009800500f6163c2a082090022096418b858c801316442c7859500da165a003c00b00360014025800d000e00240e38029011d002e00d80c5018e0074017800a803b007407c829b0015006e0028009001a008c00d81d10095008e00485088037008c00d820d0965008e104821100450096009824d04920092003c007016d00a60038202804f001c0154013800e004a012c0070b81008e00384b68043001c271401f800e155a00dc00709f5005e0038554802b001c29d400f800e161a005c00b0b2a002c175859280170014005854705d61522005c015001e002c104834b05de01642d04015803e003e01e800b04120d2c007801500b2168a00ac00b0412001406080150b3e0b74091401580ee002a007c0090061003600485028017001c2c482eb0b16001e005834d002a044400385910036084403780170b2e001e00b800d007e003400a8111002e001c00585a305960b4c1e183b307c6017c12684f2801b007c17a80150222003c00685df004204f420a400d80da003200ac017002a008c12685a7002a008c126800d001e0c7400f8021800e002c0ad82990041008e006800f063a0094011801e804b005c2cb4015802e005401285d305d61742012c01f001a0054007831d00470a640028007004a002c010c34d0485006e00b800709d2139c03684e4802b0034007831d002e001c00a801b09ea0d5c275401b8036007e177859a8037001c00583e305de0edc05a84ca802b0034007831d002e002c1a682a907660ed41e1801505320d0c16882cb0a5900562d483570b3900360058007056e08442c8800d0029005e044800e802b0e6c12b824d0bad003e004850700960024003800b0a06142c25a82cb04b60b5c02f400d800e002c2c880ad056d001e090804500860a6c003823b0086005c0b6804500120034286800f02ca001405f8141029a002406a8185032a06341a980e70052016c320865b0c5e00e4333400d8476001c0b68043002e0034002800901aa089c0e28015014e02fc12f80350106013400d804f0c39006e1358677003600ca003c01f008a001c11d81c5046e00840c7804901d203bc064810d03fe0102010c007003e05d405f8045008608ec0e280d50012094414d82270041007e11d8007039207140628063008d001e0218237047606ac00380270132) (ReplayFast.packedGroup 1 0x1e80010012000c165800500da096c16d824d0b4d00162d2824d035e0a642d440018012001c0008027000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11555 : (runProg 5 (evenMask 217) (s11555,get4 s11555 0) p11555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h52 h54 h63 h64 h76 h94 h100 h103 h109 h114 h124 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u123 := (R (R u124 (R (R (R Z3119 u92 92) u116 116) u122 122) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3123 u92 92) u116 116) u122 122) 124) u128 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u115 := (R u124 (R u123 (R u121 Z3046 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3048 121) 123) 124)
  have good : Claims4 f s11555 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u62 Z1504 62),(R Z3955 u115 115),Z6793⟩,⟨(R u71 Z330 71),(R (R Z1948 u46 46) u54 54),(R Z4519 u107 107),Z7026⟩,⟨(R u7 Z716 7),Z2749,(R (R Z5089 u27 27) u91 91),(R u7 Z716 7)⟩,⟨Z1073,Z3471,(R (R (R Z5425 u27 27) u91 91) u114 114),Z1073⟩⟩,⟨⟨(R u1 Z41 1),(R Z1603 u127 127),(R (R Z4195 u27 27) u91 91),Z6864⟩,⟨(R u1 Z389 1),(R (R Z2080 u103 103) u112 112),(R (R Z4651 u112 112) u114 114),Z7329⟩,⟨(R u76 Z796 76),(R u63 Z2827 63),Z5194,(R u76 Z796 76)⟩,⟨(R u7 Z1135 7),Z3595,(R (R (R (R Z5489 u27 27) u91 91) u112 112) u115 115),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u65 Z1692 65),(R Z4295 u115 115),Z6927⟩,⟨(R u76 Z583 76),(R (R u109 (R Z2347 u105 105) 109) u125 125),Z4924,Z7399⟩,⟨(R Z912 u114 114),(R (R Z2929 u116 116) u128 128),(R (R (R Z5317 u27 27) u91 91) u106 106),(R Z912 u114 114)⟩,⟨Z1215,Z3758,(R Z5602 u114 114),Z1215⟩⟩,⟨⟨Z287,(R u36 Z1819 36),(R (R Z4355 u27 27) u91 91),Z6974⟩,⟨(R Z677 u46 46),(R u52 Z2576 52),(R Z4972 u112 112),Z7655⟩,⟨(R u52 Z977 52),Z3331,(R (R Z5376 u106 106) u114 114),(R u52 Z977 52)⟩,⟨(R u28 Z1302 28),Z3861,(R (R Z5840 u112 112) u114 114),(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u62 Z1513 62),Z4071,Z6812⟩,⟨(R u7 Z339 7),Z1960,Z4539,Z7089⟩,⟨(R u71 Z745 71),(R (R Z2767 u113 113) u125 125),(R (R (R Z5096 u27 27) u91 91) u114 114),(R u71 Z745 71)⟩,⟨(R Z1100 u54 54),Z3527,(R (R (R Z5437 u27 27) u91 91) u114 114),(R Z1100 u54 54)⟩⟩,⟨⟨(R u65 Z63 65),(R u28 Z1607 28),Z4211,Z6875⟩,⟨Z440,(R (R Z2157 u44 44) u46 46),(R Z4679 u114 114),Z7337⟩,⟨(R u65 Z840 65),(R (R (R Z2872 u103 103) u115 115) u127 127),(R Z5202 u114 114),(R u65 Z840 65)⟩,⟨(R u71 Z1161 71),Z3674,(R (R (R Z5500 u27 27) u91 91) u115 115),(R u71 Z1161 71)⟩⟩,⟨⟨Z194,(R u36 Z1723 36),(R (R Z4316 u27 27) u91 91),Z6939⟩,⟨(R (R u76 Z593 76) u92 92),Z2401,(R Z4931 u114 114),Z7428⟩,⟨(R Z938 u27 27),(R u62 (R u57 Z2970 57) 62),(R (R (R Z5322 u27 27) u91 91) u115 115),(R Z938 u27 27)⟩,⟨Z1222,Z3762,(R (R Z5711 u106 106) u114 114),Z1222⟩⟩,⟨⟨Z295,(R u36 Z1825 36),(R Z4387 u107 107),Z6986⟩,⟨Z687,(R u52 Z2667 52),(R Z5018 u106 106),Z7769⟩,⟨(R u52 (R u28 Z990 28) 52),Z3373,(R Z5387 u107 107),(R u52 (R u28 Z990 28) 52)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z3874,Z6457,(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u62 Z1519 62),(R Z4095 u112 112),Z6824⟩,⟨(R u71 Z362 71),Z2030,(R (R Z4567 u106 106) u114 114),Z7269⟩,⟨Z758,(R u126 Z2800 126),(R Z5106 u107 107),Z758⟩,⟨Z1112,Z3534,(R (R (R (R Z5466 u27 27) u91 91) u106 106) u112 112),Z1112⟩⟩,⟨⟨(R u65 Z68 65),(R u28 Z1618 28),(R Z4235 u115 115),Z6916⟩,⟨(R u76 Z469 76),(R (R Z2210 u44 44) u59 59),Z4711,Z7348⟩,⟨Z875,(R u52 Z2885 52),Z5222,Z875⟩,⟨(R u71 Z1169 71),Z3707,(R Z5533 u107 107),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z4332 u27 27) u91 91) u106 106),Z6951⟩,⟨(R u109 Z641 109),(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4942 u106 106),Z7506⟩,⟨(R (R Z968 u91 91) u115 115),(R u126 Z3207 126),(R Z5334 u114 114),(R (R Z968 u91 91) u115 115)⟩,⟨Z1227,Z3782,(R (R Z5776 u106 106) u114 114),Z1227⟩⟩,⟨⟨(R u7 Z302 7),(R u52 (R u36 Z1834 36) 52),Z4411,Z7010⟩,⟨(R Z699 u94 94),(R u52 Z2673 52),(R Z5039 u112 112),(R Z699 u94 94)⟩,⟨(R (R Z1021 u92 92) u116 116),Z3427,(R (R Z5403 u114 114) u115 115),(R (R Z1021 u92 92) u116 116)⟩,⟨(R (R u28 (R (R Z1419 u12 12) u27 27) 28) u60 60),Z3878,Z6723,(R (R u28 (R (R Z1419 u12 12) u27 27) 28) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1581,Z4111,Z6851⟩,⟨(R u71 Z366 71),(R u36 Z2047 36),(R (R Z4598 u107 107) u114 114),Z7308⟩,⟨(R Z783 u12 12),(R u126 Z2813 126),(R Z5142 u114 114),(R Z783 u12 12)⟩,⟨Z1121,Z3586,(R (R (R (R Z5475 u27 27) u91 91) u107 107) u114 114),Z1121⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1656 u94 94) u128 128),Z4271,Z6921⟩,⟨Z493,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R Z4912 u107 107),Z7369⟩,⟨Z892,Z2914,(R Z5240 u112 112),Z892⟩,⟨Z1193,Z3716,(R Z5556 u107 107),Z1193⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1765,(R (R (R Z4343 u27 27) u91 91) u112 112),Z6965⟩,⟨Z654,(R u57 Z2509 57),(R (R (R Z4961 u27 27) u91 91) u115 115),Z7533⟩,⟨Z973,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z5363 u106 106),Z973⟩,⟨Z1232,Z3809,(R (R (R Z5802 u107 107) u114 114) u115 115),Z1232⟩⟩,⟨⟨(R u71 Z321 71),(R u109 Z1905 109),(R Z4443 u112 112),Z7019⟩,⟨(R Z704 u94 94),Z2735,Z5074,(R Z704 u94 94)⟩,⟨Z1058,Z3455,(R Z5409 u115 115),Z1058⟩,⟨Z1487,Z3882,Z6774,Z1487⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u62 Z1507 62),Z4055,Z6798⟩,⟨(R (R u71 Z333 71) u103 103),(R (R Z1949 u46 46) u54 54),(R Z4527 u112 112),Z7035⟩,⟨(R u71 Z733 71),Z2755,(R (R (R Z5092 u27 27) u91 91) u106 106),(R u71 Z733 71)⟩,⟨Z1074,Z3472,(R (R (R Z5426 u27 27) u91 91) u115 115),Z1074⟩⟩,⟨⟨(R u1 Z42 1),(R (R Z1604 u91 91) u127 127),(R (R Z4196 u27 27) u91 91),Z6866⟩,⟨(R u1 Z398 1),(R (R (R Z2081 u100 100) u103 103) u112 112),(R (R Z4655 u112 112) u115 115),Z7332⟩,⟨Z798,(R u63 Z2830 63),(R Z5198 u106 106),Z798⟩,⟨(R u7 Z1141 7),Z3596,(R (R (R Z5491 u27 27) u91 91) u112 112),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u65 Z1698 65),Z4299,Z6929⟩,⟨(R u108 (R u76 Z585 76) 108),(R u126 (R u109 Z2382 109) 126),(R Z4927 u106 106),Z7405⟩,⟨(R Z913 u114 114),(R (R Z2930 u116 116) u128 128),(R (R (R Z5318 u27 27) u91 91) u107 107),(R Z913 u114 114)⟩,⟨Z1217,Z3759,(R (R Z5611 u106 106) u114 114),Z1217⟩⟩,⟨⟨Z290,(R u52 (R u36 Z1821 36) 52),(R (R Z4359 u27 27) u91 91),Z6975⟩,⟨Z680,(R Z2585 u54 54),(R Z4985 u114 114),Z7661⟩,⟨(R u52 (R u28 Z979 28) 52),Z3341,(R (R Z5377 u106 106) u115 115),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1305,Z3866,(R Z5847 u112 112),Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u62 Z1515 62),Z4079,Z6813⟩,⟨(R u7 Z341 7),Z1966,Z4543,Z7101⟩,⟨(R u71 Z746 71),(R Z2769 u125 125),(R (R (R Z5097 u27 27) u91 91) u115 115),(R u71 Z746 71)⟩,⟨(R Z1101 u54 54),Z3528,(R (R (R Z5438 u27 27) u91 91) u115 115),(R Z1101 u54 54)⟩⟩,⟨⟨(R u65 Z64 65),(R u28 Z1611 28),(R Z4215 u106 106),Z6877⟩,⟨Z447,(R (R Z2159 u44 44) u46 46),(R Z4683 u114 114),Z7338⟩,⟨(R u65 Z843 65),(R (R (R Z2876 u103 103) u115 115) u127 127),(R Z5203 u115 115),(R u65 Z843 65)⟩,⟨(R u71 Z1163 71),Z3675,(R Z5511 u106 106),(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u36 Z1724 36),(R (R Z4319 u27 27) u91 91),Z6940⟩,⟨Z631,(R u63 Z2407 63),(R Z4932 u115 115),Z7461⟩,⟨Z940,(R u62 (R u57 Z2971 57) 62),(R Z5330 u106 106),Z940⟩,⟨Z1223,Z3763,(R Z5714 u106 106),Z1223⟩⟩,⟨⟨Z296,(R u52 (R u36 Z1828 36) 52),(R Z4399 u114 114),Z7002⟩,⟨Z689,(R u52 (R u36 Z2669 36) 52),(R Z5026 u107 107),Z7771⟩,⟨Z997,Z3375,(R (R Z5397 u112 112) u114 114),Z997⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3875,Z6577,(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 Z1520 62),(R Z4099 u114 114),Z6833⟩,⟨(R u71 Z363 71),(R u36 Z2041 36),(R (R Z4571 u106 106) u115 115),Z7284⟩,⟨Z774,(R u126 Z2806 126),(R Z5108 u112 112),Z774⟩,⟨Z1114,Z3545,(R (R (R (R Z5467 u27 27) u91 91) u106 106) u114 114),Z1114⟩⟩,⟨⟨(R u65 Z69 65),(R u28 Z1623 28),Z4239,Z6917⟩,⟨(R u76 Z477 76),(R (R Z2212 u44 44) u59 59),Z4905,Z7350⟩,⟨Z877,Z2888,(R Z5225 u106 106),Z877⟩,⟨(R u71 Z1171 71),Z3708,(R (R Z5545 u106 106) u114 114),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z4334 u27 27) u91 91) u107 107),Z6953⟩,⟨Z646,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4946 u114 114),Z7507⟩,⟨(R (R Z969 u91 91) u115 115),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z5337,(R (R Z969 u91 91) u115 115)⟩,⟨Z1228,Z3801,(R (R Z5780 u106 106) u115 115),Z1228⟩⟩,⟨⟨(R u7 Z308 7),(R u52 (R u36 Z1837 36) 52),Z4427,Z7011⟩,⟨(R Z701 u94 94),(R u52 (R u36 Z2676 36) 52),(R Z5044 u114 114),(R Z701 u94 94)⟩,⟨(R (R Z1022 u92 92) u116 116),Z3451,(R Z5404 u114 114),(R (R Z1022 u92 92) u116 116)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u60 60),Z3879,Z6725,(R (R u28 (R Z1420 u12 12) 28) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1582,Z4123,Z6856⟩,⟨(R u71 Z367 71),(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R Z4602 u107 107) u115 115),Z7314⟩,⟨(R u76 Z785 76),(R u126 Z2818 126),(R (R Z5151 u106 106) u114 114),(R u76 Z785 76)⟩,⟨(R Z1123 u94 94),Z3589,(R (R (R (R Z5476 u27 27) u91 91) u107 107) u115 115),(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z4275 u106 106),Z6923⟩,⟨(R (R Z514 u12 12) u27 27),(R (R u109 (R Z2344 u105 105) 109) u125 125),(R Z4914 u112 112),Z7380⟩,⟨Z895,Z2920,(R Z5242 u115 115),Z895⟩,⟨Z1197,Z3719,(R (R Z5566 u112 112) u114 114),Z1197⟩⟩,⟨⟨Z268,(R u36 Z1773 36),(R (R (R Z4344 u27 27) u91 91) u112 112),Z6966⟩,⟨Z657,(R u57 Z2512 57),Z4966,Z7541⟩,⟨(R u52 Z974 52),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z5367 u114 114),(R u52 Z974 52)⟩,⟨Z1234,Z3823,(R (R Z5804 u107 107) u114 114),Z1234⟩⟩,⟨⟨(R u71 Z324 71),(R u109 Z1914 109),(R Z4447 u114 114),Z7021⟩,⟨(R u7 Z710 7),(R (R Z2743 u54 54) u61 61),Z5075,(R u7 Z710 7)⟩,⟨Z1067,Z3456,(R (R Z5418 u27 27) u91 91),Z1067⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3883,Z6785,(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u62 Z1509 62),Z4059,Z6800⟩,⟨(R u7 Z335 7),Z1952,(R Z4531 u114 114),Z7056⟩,⟨(R u71 Z739 71),Z2761,(R (R (R Z5093 u27 27) u91 91) u107 107),(R u71 Z739 71)⟩,⟨Z1076,Z3498,(R (R (R Z5434 u27 27) u91 91) u107 107),Z1076⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1605 u91 91) u127 127),Z4199,Z6868⟩,⟨(R u65 Z418 65),(R u57 Z2086 57),(R Z4659 u112 112),Z7335⟩,⟨(R u76 Z801 76),(R u63 Z2836 63),(R Z5199 u107 107),(R u76 Z801 76)⟩,⟨(R u7 Z1149 7),Z3620,(R (R (R (R Z5494 u27 27) u91 91) u114 114) u115 115),(R u7 Z1149 7)⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z1706 u105 105) u113 113),Z4303,Z6931⟩,⟨(R u108 (R u76 Z587 76) 108),(R u126 (R u109 Z2384 109) 126),(R Z4928 u107 107),Z7417⟩,⟨(R Z915 u114 114),(R u57 Z2935 57),(R (R (R Z5320 u27 27) u91 91) u112 112),(R Z915 u114 114)⟩,⟨Z1219,Z3760,(R (R Z5612 u106 106) u115 115),Z1219⟩⟩,⟨⟨Z293,(R u36 Z1822 36),Z4371,Z6976⟩,⟨Z683,(R u52 Z2620 52),(R (R Z5012 u106 106) u107 107),Z7673⟩,⟨Z982,Z3353,(R Z5379 u106 106),Z982⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z3868,(R (R Z5853 u114 114) u115 115),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u62 Z1516 62),(R Z4083 u106 106),Z6817⟩,⟨(R u7 Z343 7),Z1971,(R (R Z4555 u106 106) u107 107),Z7112⟩,⟨(R u71 Z748 71),(R (R Z2770 u113 113) u125 125),(R (R Z5099 u27 27) u91 91),(R u71 Z748 71)⟩,⟨Z1103,Z3531,(R (R (R Z5454 u27 27) u91 91) u106 106),Z1103⟩⟩,⟨⟨(R u65 Z66 65),(R u28 Z1612 28),(R Z4227 u112 112),Z6889⟩,⟨Z459,(R (R Z2162 u44 44) u46 46),(R Z4695 u115 115),Z7340⟩,⟨(R u65 Z849 65),(R (R (R Z2877 u103 103) u115 115) u127 127),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u65 Z849 65)⟩,⟨(R u71 Z1165 71),Z3677,(R Z5512 u107 107),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u36 Z1726 36),(R (R Z4327 u27 27) u91 91),Z6941⟩,⟨(R u109 Z632 109),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R Z4937 u27 27) u91 91),Z7463⟩,⟨(R Z964 u91 91),(R u62 (R u57 Z2972 57) 62),(R Z5331 u107 107),(R Z964 u91 91)⟩,⟨Z1225,Z3778,(R (R Z5720 u107 107) u115 115),Z1225⟩⟩,⟨⟨Z297,(R u52 (R u36 Z1830 36) 52),(R Z4403 u115 115),Z7003⟩,⟨Z693,(R u52 Z2670 52),(R (R Z5036 u112 112) u114 114),Z7777⟩,⟨Z1008,Z3385,(R (R Z5398 u112 112) u115 115),Z1008⟩,⟨(R u28 Z1405 28),Z3876,Z6581,(R u28 Z1405 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1553,(R Z4103 u115 115),Z6848⟩,⟨(R u71 Z364 71),(R u36 Z2042 36),(R Z4575 u106 106),Z7295⟩,⟨(R Z779 u12 12),(R u126 Z2807 126),(R Z5138 u106 106),(R Z779 u12 12)⟩,⟨Z1115,Z3583,(R (R (R (R Z5468 u27 27) u91 91) u106 106) u115 115),Z1115⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1654 u92 92) u94 94) u128 128),Z4243,Z6919⟩,⟨(R u76 Z478 76),(R u109 Z2330 109),(R (R Z4906 u27 27) u91 91),Z7363⟩,⟨Z879,Z2907,(R Z5226 u107 107),Z879⟩,⟨(R u71 Z1172 71),Z3710,(R Z5548 u106 106),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z1763 u106 106) u114 114),(R (R (R Z4336 u27 27) u91 91) u107 107),Z6959⟩,⟨Z652,(R (R Z2478 u46 46) u64 64),(R (R Z4952 u27 27) u91 91),Z7509⟩,⟨Z970,(R u63 Z3231 63),(R Z5346 u114 114),Z970⟩,⟨Z1230,Z3806,(R Z5783 u106 106),Z1230⟩⟩,⟨⟨(R u7 Z317 7),(R u109 Z1902 109),(R Z4431 u106 106),Z7016⟩,⟨(R Z702 u94 94),(R u52 (R u36 Z2678 36) 52),(R Z5048 u115 115),(R Z702 u94 94)⟩,⟨Z1028,Z3452,(R Z5405 u114 114),Z1028⟩,⟨(R Z1471 u61 61),Z3880,Z6726,(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1601 u91 91) u127 127),(R (R Z4131 u27 27) u91 91),Z6858⟩,⟨(R u71 Z369 71),(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R Z4603 u107 107) u115 115),Z7323⟩,⟨(R u76 Z790 76),(R Z2821 u114 114),(R Z5184 u115 115),(R u76 Z790 76)⟩,⟨(R Z1124 u94 94),Z3591,(R (R (R Z5478 u27 27) u91 91) u107 107),(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u1 Z1666 1),(R Z4279 u107 107),Z6925⟩,⟨(R (R Z545 u91 91) u107 107),(R (R u109 Z2345 109) u125 125),Z4921,Z7389⟩,⟨Z901,(R (R Z2925 u116 116) u128 128),(R (R Z5313 u27 27) u91 91),Z901⟩,⟨Z1205,Z3722,(R Z5569 u112 112),Z1205⟩⟩,⟨⟨Z269,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z4347 u27 27) u91 91) u114 114),Z6968⟩,⟨Z663,(R u57 Z2518 57),(R Z4969 u106 106),Z7582⟩,⟨(R u28 Z975 28),Z3322,(R Z5368 u115 115),(R u28 Z975 28)⟩,⟨(R u57 Z1242 57),Z3830,(R Z5811 u107 107),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z1920 u103 103),Z4455,Z7022⟩,⟨(R u7 Z713 7),(R (R Z2744 u54 54) u61 61),(R Z5081 u112 112),(R u7 Z713 7)⟩,⟨Z1070,Z3458,(R (R (R Z5422 u27 27) u91 91) u107 107),Z1070⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3885,Z6786,(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 Z1510 62),(R (R Z4064 u27 27) u91 91),Z6806⟩,⟨(R u7 Z336 7),Z1954,(R Z4535 u115 115),Z7070⟩,⟨(R u71 Z742 71),(R (R Z2766 u113 113) u125 125),(R (R (R Z5095 u27 27) u91 91) u112 112),(R u71 Z742 71)⟩,⟨Z1097,Z3503,(R (R (R Z5436 u27 27) u91 91) u112 112),Z1097⟩⟩,⟨⟨(R u65 Z62 65),Z1606,Z4203,Z6869⟩,⟨(R u65 Z424 65),Z2145,(R (R Z4675 u114 114) u115 115),Z7336⟩,⟨(R u1 Z823 1),Z2855,(R Z5201 u112 112),(R u1 Z823 1)⟩,⟨(R u71 Z1158 71),Z3671,(R (R (R Z5496 u27 27) u91 91) u114 114),(R u71 Z1158 71)⟩⟩,⟨⟨(R Z190 u100 100),Z1712,(R (R Z4315 u27 27) u91 91),Z6934⟩,⟨(R u108 (R u76 Z590 76) 108),(R u126 Z2394 126),(R Z4930 u112 112),Z7425⟩,⟨(R Z916 u114 114),(R u57 Z2945 57),(R (R (R Z5321 u27 27) u91 91) u114 114),(R Z916 u114 114)⟩,⟨Z1221,Z3761,(R (R Z5619 u107 107) u114 114),Z1221⟩⟩,⟨⟨Z294,(R u52 (R u36 Z1824 36) 52),Z4379,Z6977⟩,⟨Z685,Z2632,(R (R Z5016 u106 106) u115 115),Z7675⟩,⟨(R u52 (R u28 Z985 28) 52),Z3355,(R (R Z5384 u107 107) u114 114),(R u52 (R u28 Z985 28) 52)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z3873,Z6245,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u62 Z1518 62),(R Z4087 u107 107),Z6823⟩,⟨(R u71 Z361 71),(R u7 Z1987 7),(R (R Z4563 u106 106) u112 112),Z7267⟩,⟨(R u71 Z751 71),(R (R Z2771 u113 113) u125 125),(R Z5105 u106 106),(R u71 Z751 71)⟩,⟨Z1105,Z3533,(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),Z1105⟩⟩,⟨⟨(R u65 Z67 65),Z1614,(R Z4231 u114 114),Z6912⟩,⟨(R u76 Z467 76),Z2207,(R Z4699 u115 115),Z7342⟩,⟨Z864,(R u52 Z2884 52),(R (R (R Z5215 u27 27) u91 91) u112 112),Z864⟩,⟨(R u71 Z1167 71),Z3679,(R Z5514 u112 112),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1729,(R (R (R Z4330 u27 27) u91 91) u106 106),Z6947⟩,⟨(R u109 Z635 109),Z2463,Z4938,Z7495⟩,⟨(R (R Z967 u91 91) u115 115),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z5333 u112 112),(R (R Z967 u91 91) u115 115)⟩,⟨Z1226,Z3780,(R (R (R Z5768 u106 106) u112 112) u114 114),Z1226⟩⟩,⟨⟨Z298,(R u36 Z1831 36),Z4407,Z7008⟩,⟨Z696,(R u52 (R u36 Z2672 36) 52),(R (R Z5037 u112 112) u115 115),Z7798⟩,⟨(R Z1019 u116 116),Z3425,(R Z5400 u112 112),(R Z1019 u116 116)⟩,⟨(R (R u28 (R (R Z1417 u12 12) u27 27) 28) u60 60),Z3877,Z6715,(R (R u28 (R (R Z1417 u12 12) u27 27) 28) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u63 Z1557 63),Z4107,Z6849⟩,⟨(R u71 Z365 71),Z2044,(R (R Z4595 u107 107) u112 112),Z7302⟩,⟨(R Z780 u12 12),(R u126 Z2812 126),(R Z5141 u112 112),(R Z780 u12 12)⟩,⟨Z1118,Z3585,(R (R (R Z5470 u27 27) u91 91) u106 106),Z1118⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1655 u92 92) u94 94) u128 128),Z4263,Z6920⟩,⟨(R u76 Z480 76),(R u109 Z2336 109),Z4908,Z7365⟩,⟨Z882,Z2908,(R Z5228 u112 112),Z882⟩,⟨(R u71 Z1175 71),Z3713,(R (R Z5553 u107 107) u114 114),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z4342 u27 27) u91 91) u112 112),Z6962⟩,⟨Z653,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z4956 u27 27) u91 91) u106 106),Z7516⟩,⟨Z971,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z5347 u115 115),Z971⟩,⟨Z1231,Z3808,(R (R (R Z5796 u107 107) u112 112) u114 114),Z1231⟩⟩,⟨⟨(R u71 Z320 71),Z1903,(R Z4435 u107 107),Z7017⟩,⟨(R Z703 u94 94),(R u52 (R u36 Z2682 36) 52),(R (R Z5073 u27 27) u91 91),(R Z703 u94 94)⟩,⟨Z1051,Z3454,(R Z5408 u115 115),Z1051⟩,⟨(R Z1472 u61 61),Z3881,Z6759,(R Z1472 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1602 u91 91) u127 127),(R Z4167 u114 114),Z6860⟩,⟨(R u71 Z370 71),(R (R Z2079 u100 100) u103 103),(R Z4611 u107 107),Z7326⟩,⟨(R u76 Z795 76),Z2825,Z5187,(R u76 Z795 76)⟩,⟨(R Z1127 u94 94),Z3594,(R (R (R (R Z5488 u27 27) u91 91) u112 112) u114 114),(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u65 Z1689 65),(R Z4291 u114 114),Z6926⟩,⟨(R u108 (R u76 Z576 76) 108),(R (R u109 (R Z2346 u105 105) 109) u125 125),Z4923,Z7396⟩,⟨Z904,(R (R Z2926 u116 116) u128 128),(R (R Z5314 u27 27) u91 91),Z904⟩,⟨Z1213,Z3756,(R (R Z5572 u114 114) u115 115),Z1213⟩⟩,⟨⟨Z284,(R (R (R (R Z1816 u100 100) u103 103) u107 107) u115 115),(R (R (R Z4350 u27 27) u91 91) u115 115),Z6973⟩,⟨(R Z676 u46 46),(R u52 Z2563 52),(R Z4970 u107 107),Z7599⟩,⟨Z976,Z3325,Z5370,Z976⟩,⟨Z1288,Z3854,(R (R (R Z5838 u112 112) u114 114) u115 115),Z1288⟩⟩,⟨⟨(R u71 Z327 71),Z1924,Z4459,Z7024⟩,⟨(R u7 Z714 7),Z2748,(R (R Z5088 u27 27) u91 91),(R u7 Z714 7)⟩,⟨Z1072,Z3470,(R (R (R Z5424 u27 27) u91 91) u112 112),Z1072⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z3914 u27 27) u91 91),Z6788,(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11555 ok11555)
